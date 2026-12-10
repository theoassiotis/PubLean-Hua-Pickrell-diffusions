module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularProjectionFormula
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedBlock

/-! Literal compact terminal-gap projection for a two-regular absorbed
primal and reflected dual, including reflecting physical lower starts. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions

/-- The compact-gap primitive identity in the closed interval convention
used by the source determinant. -/
theorem integrableOn_Icc_integral_eq_sub_of_continuous_hasDerivAt
    {f g : ℝ → ℝ} {v w : ℝ} (hvw : v ≤ w)
    (hf : ContinuousOn f (Icc v w))
    (hd : ∀ r ∈ Icc v w, HasDerivAt g (f r) r) :
    IntegrableOn f (Icc v w) ∧ (∫ r in Icc v w, f r)=g w-g v := by
  have hi : IntegrableOn f (Icc v w) := hf.integrableOn_compact isCompact_Icc
  have hg : ContinuousOn g (Icc v w) := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hvw hg
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hvw).mpr hi)
  rw [intervalIntegral.integral_of_le hvw,← integral_Icc_eq_integral_Ioc] at h
  exact ⟨hi,h⟩

/-- Compact terminal-gap integration for arbitrary genuine C and D rows.
The actual scalar primitive identities are the only analytic inputs. -/
theorem integral_greaterY_closedBlock_terminal_of_primitives {n : ℕ}
    (p cdf C D H : ℝ → ℝ → ℝ) (m : ℝ → ℝ)
    (x : Fin n → ℝ) (y z : Fin (n+1) → ℝ)
    (hp : ∀ (i j : Fin n), IntegrableOn (p (x i)) (Icc (z j.castSucc) (z j.succ)))
    (hC : ∀ (i : Fin (n+1)) (j : Fin n), IntegrableOn (C (y i)) (Icc (z j.castSucc) (z j.succ)))
    (hPInt : ∀ (i j : Fin n), (∫ r in Icc (z j.castSucc) (z j.succ), p (x i) r) =
      cdf (x i) (z j.succ)-cdf (x i) (z j.castSucc))
    (hCInt : ∀ (i : Fin (n+1)) (j : Fin n), (∫ r in Icc (z j.castSucc) (z j.succ), C (y i) r) =
      H (y i) (z j.succ)-H (y i) (z j.castSucc))
    (hD : ∀ (i j : Fin (n+1)), m (z j)*H (y i) (z j)=D (y i) (z j)) :
    let q := fun xp : Fin n → ℝ =>
      (Matrix.fromBlocks (BlockFormula.A p x xp)
        (fun i j => m (z j)*(cdf (x i) (z j)-greaterYRankStep n i j))
        (fun i j => C (y i) (xp j)) (BlockFormula.D D y z)).det
    IntegrableOn q (fibre z) ∧ (∫ xp in fibre z, q xp) = determinantKernel D y z := by
  intro q
  let μ (j : Fin n) := volume.restrict (Icc (z j.castSucc) (z j.succ))
  let V (i : Fin n ⊕ Fin (n+1)) (_j : Fin n) (r : ℝ) := Sum.elim (fun i => p (x i) r) (fun i => C (y i) r) i
  let W : Matrix (Fin n ⊕ Fin (n+1)) (Fin (n+1)) ℝ := Matrix.fromRows
    (fun i j => m (z j)*(cdf (x i) (z j)-greaterYRankStep n i j)) (BlockFormula.D D y z)
  have hμ : Measure.pi μ = (volume : Measure (Fin n → ℝ)).restrict (fibre z) := by
    symm
    rw [fibre,← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
    rfl
  have hQ (xp : Fin n → ℝ) : q xp = (Matrix.fromCols (Matrix.of (fun i j => V i j (xp j))) W).det := by
    apply congrArg Matrix.det
    ext i j
    cases i <;> cases j <;> rfl
  have hInt (i : Fin n ⊕ Fin (n+1)) (j : Fin n) : Integrable (V i j) (μ j) := by
    cases i with
    | inl i => exact hp i j
    | inr i => exact hC i j
  constructor
  · rw [IntegrableOn,← hμ]
    exact (integrable_det_fromCols_pi μ V W hInt).congr (ae_of_all _ fun xp => (hQ xp).symm)
  · rw [← hμ]
    simp_rw [hQ]
    rw [integral_det_fromCols_pi μ V W hInt]
    let U : Matrix (Fin n) (Fin (n+1)) ℝ := fun i j => cdf (x i) (z j)
    let G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => H (y i) (z j)
    let w : Fin (n+1) → ℝ := fun j => m (z j)
    have hM : Matrix.fromCols (Matrix.of (fun i j => ∫ r, V i j r ∂μ j)) W =
        Matrix.fromBlocks (U*greaterYDifference n) ((U-greaterYRankStep n)*Matrix.diagonal w)
          (G*greaterYDifference n) (G*Matrix.diagonal w) := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          change (∫ r in Icc (z j.castSucc) (z j.succ), p (x i) r) = (U*greaterYDifference n) i j
          rw [hPInt,mul_greaterYDifference_apply]
        | inr j =>
          change m (z j)*(cdf (x i) (z j)-greaterYRankStep n i j) =
            ((U-greaterYRankStep n)*Matrix.diagonal w) i j
          rw [Matrix.mul_diagonal]
          exact mul_comm _ _
      | inr i =>
        cases j with
        | inl j =>
          change (∫ r in Icc (z j.castSucc) (z j.succ), C (y i) r) = (G*greaterYDifference n) i j
          rw [hCInt,mul_greaterYDifference_apply]
        | inr j =>
          change D (y i) (z j) = (G*Matrix.diagonal w) i j
          rw [Matrix.mul_diagonal,mul_comm]
          exact (hD i j).symm
    rw [hM,det_diffusionBlock_greaterY_terminal_columns]
    congr 1
    ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact hD i j

namespace Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "m" => scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1
local notation "p" => closedActualDualDensity G hNull hc hk
local notation "phat" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "C" => F.reverseAbsorbedCEntry hlu hNull Lb hb R
local notation "cdf" => F.reverseAbsorbedProjectionCDF hlu
local notation "d" => F.reflectedRelativeDensity hlu hNull Lb hb R

/-- The terminal derivative of the full reverse absorbed CDF is the
actual killed density, including either absorbing starting endpoint. -/
theorem reverseAbsorbedProjectionCDF_terminal_hasDerivAt
    {t : ℝ} (ht : 0 < t) (x : J) (z : I) :
    HasDerivAt (cdf t x.val) (p t x.val z.val) z.val := by
  by_cases hx : x.val ∈ I
  · have hd := (hasDerivAt_const z.val (1 : ℝ)).sub
      (F.reflectedClosedRealCDF_start_hasDerivAt hlu G hNull hc hk
        (Real.toNNReal_pos.mpr ht) z ⟨x.val,hx⟩)
    have he : HasDerivAt (fun r => 1-F.reflectedClosedRealCDF hlu t.toNNReal r x.val)
        (p t x.val z.val) z.val := by
      convert hd using 1 <;>
        simp only [zero_sub,neg_neg,closedActualDualDensity_eq_of_start_mem G hNull hc hk hx,
          actualLifetimeRegularDensityReal]
    apply he.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds z.property] with r hr
    rw [F.reverseAbsorbedProjectionCDF_eq hlu hr,projIcc_of_mem hlu.le x.property,
      F.reverseAbsorbedRealCDF_eq_one_sub_reflectedRealCDF hlu (Real.toNNReal_pos.mpr ht),
      F.reflectedClosedRealCDF_eq_of_mem hlu t.toNNReal (Ioo_subset_Icc_self hr)]
  · have hp0 : p t x.val z.val=0 := closedActualDualDensity_eq_zero_of_start_notMem G hNull hc hk hx _ _
    rw [hp0]
    have hxEnd : x.val=l ∨ x.val=u := by
      rcases lt_or_eq_of_le x.property.1 with h | h
      · exact Or.inr (le_antisymm x.property.2 (le_of_not_gt fun hu => hx ⟨h,hu⟩))
      · exact Or.inl h.symm
    rcases hxEnd with hl | hu
    · apply (hasDerivAt_const z.val (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds z.property] with r hr
      rw [F.reverseAbsorbedProjectionCDF_eq hlu hr,hl,
        projIcc_of_mem hlu.le ⟨le_rfl,hlu.le⟩,F.reverseAbsorbedRealCDF_lower hlu]
    · apply (hasDerivAt_const z.val (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds z.property] with r hr
      rw [F.reverseAbsorbedProjectionCDF_eq hlu hr,hu,
        projIcc_of_mem hlu.le ⟨hlu.le,le_rfl⟩,F.reverseAbsorbedRealCDF_upper hlu]

/-- The actual physical C continuation gives the reflected lower
Karlin--McGregor determinant after integration over all compact upper gaps.
The lower starting coordinates may lie at either physical reflector. -/
theorem integral_reverseAbsorbed_greaterYDensity_terminal {n : ℕ}
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (y z : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ J) (hy : ∀ i, y i ∈ J) (hz : ∀ j, z j ∈ I)
    (hOrder : Monotone z) :
    let q := fun xp : Fin n → ℝ =>
      (Matrix.fromBlocks (BlockFormula.A (p t) x xp)
        (fun i j => m (z j)*(cdf t (x i) (z j)-greaterYRankStep n i j))
        (fun i j => C t (y i) (xp j)) (BlockFormula.D (phat t.toNNReal) y z)).det
    IntegrableOn q (fibre z) ∧
      (∫ xp in fibre z, q xp)=determinantKernel (phat t.toNNReal) y z := by
  have hBox (j : Fin n) : Icc (z j.castSucc) (z j.succ) ⊆ I :=
    ordConnected_Ioo.out (hz j.castSucc) (hz j.succ)
  have hP (i j : Fin n) := integrableOn_Icc_integral_eq_sub_of_continuous_hasDerivAt (hOrder j.castSucc_lt_succ.le)
    ((closedActualDualDensity_continuousOn G hNull hc hk hlu).comp
      (f := fun r : ℝ => (t,x i,r)) (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun r hr => ⟨ht,hx i,hBox j hr⟩))
    (fun r hr => F.reverseAbsorbedProjectionCDF_terminal_hasDerivAt hlu hNull G hc hk
      ht ⟨x i,hx i⟩ ⟨r,hBox j hr⟩)
  have hC (i : Fin (n+1)) (j : Fin n) := integrableOn_Icc_integral_eq_sub_of_continuous_hasDerivAt (hOrder j.castSucc_lt_succ.le)
    ((F.reverseAbsorbedCEntry_continuousOn hlu hNull Lb hb R).comp
      (f := fun r : ℝ => (t,y i,r)) (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun r hr => ⟨ht,hy i,hBox j hr⟩))
    (fun r hr => F.reflectedRelativeDensity_hasDerivAt_start hlu hNull Lb hb R ht (y i) ⟨r,hBox j hr⟩)
  apply integral_greaterY_closedBlock_terminal_of_primitives (p t) (cdf t) (C t) (phat t.toNNReal)
    (fun y z => d t.toNNReal z y) m x y z
    (fun i j => (hP i j).1) (fun i j => (hC i j).1)
    (fun i j => (hP i j).2) (fun i j => (hC i j).2)
  intro i j
  rw [reverseAbsorbedProjection_speed_eq (E := E) hlu (Ioo_subset_Icc_self (hz j))]
  unfold reflectedLebesgueDensity
  rw [F.reflectedRelativeDensity_symm hlu hNull Lb hb R t.toNNReal (z j) (y i)]

/-- The literal physical determinant projects to the actual reflected
lower determinant for every physical lower start. This is the finite
regular-absorbing greater-Y version of the terminal projection. -/
theorem integral_reverseAbsorbedBlockDensity_terminal {n : ℕ}
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (y z : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ J) (hy : ∀ i, y i ∈ J) (hz : ∀ j, z j ∈ I)
    (hOrder : Monotone z) :
    let q := fun xp : Fin n → ℝ =>
      F.reverseAbsorbedBlockDensity hlu hNull Lb hb R G hc hk (greaterYRankStep n) t
        (Sum.elim x y) (Sum.elim xp z)
    IntegrableOn q (fibre z) ∧
      (∫ xp in fibre z, q xp)=determinantKernel (phat t.toNNReal) y z := by
  intro q
  obtain ⟨hi,hv⟩ := F.integral_reverseAbsorbed_greaterYDensity_terminal hlu hNull Lb hb R G hc hk ht
    x y z hx hy hz hOrder
  have he : q =ᵐ[volume.restrict (fibre z)] (fun xp : Fin n → ℝ =>
      (Matrix.fromBlocks (BlockFormula.A (p t) x xp)
        (fun i j => m (z j)*(cdf t (x i) (z j)-greaterYRankStep n i j))
        (fun i j => C t (y i) (xp j)) (BlockFormula.D (phat t.toNNReal) y z)).det) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := lower z) (b := upper z))] with xp hxp
    have hxpI (i : Fin n) : xp i ∈ I :=
      ordConnected_Ioo.out (hz i.castSucc) (hz i.succ) ⟨hxp.1 i,hxp.2 i⟩
    exact F.reverseAbsorbedBlockDensity_eq_fromBlocks hlu hNull Lb hb R G hc hk _ t x xp y z hxpI hz
  exact ⟨hi.congr he.symm,(integral_congr_ae he).trans hv⟩

end Stochastic.ScalarTwoRegularSiegmundFamily
end InterlacingDiffusions
