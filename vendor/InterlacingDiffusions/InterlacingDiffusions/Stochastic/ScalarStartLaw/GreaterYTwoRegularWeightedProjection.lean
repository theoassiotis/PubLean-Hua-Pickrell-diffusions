module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularProjectionFormula

/-! Both exterior initial Y intervals in the finite reverse absorbing
case. The signed analytic identities retain the literal dual speed. -/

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

/-- The entire finite initial greater-Y fibre is one closed rectangle,
including the left and right exterior intervals. -/
theorem greaterYInitialFibre_Icc_eq_rectangle {n : ℕ} {l u : ℝ}
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc l u) :
    greaterYInitialFibre (Icc l u) x = Icc (Fin.cons (α := fun _ => ℝ) l x) (Fin.snoc (α := fun _ => ℝ) x u) := by
  ext y
  constructor
  · intro hy
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => (hy.1 j).2) i
      exact (hy.2 0).1
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using (hy.2 (Fin.last n)).2
      · simpa only [Fin.snoc_castSucc] using (hy.1 j).1
  · intro hy
    refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩⟩
    · simpa only [Fin.snoc_castSucc] using hy.2 i.castSucc
    · simpa only [Fin.cons_succ] using hy.1 i.succ
    · have hLo : l ≤ Fin.cons (α := fun _ => ℝ) l x i := by
        refine Fin.cases (by simp) (fun j => (hx j).1) i
      exact hLo.trans (hy.1 i)
    · have hHi : Fin.snoc (α := fun _ => ℝ) x u i ≤ u := by
        refine Fin.lastCases (by simp) (fun j => ?_) i
        simpa only [Fin.snoc_castSucc] using (hx j).2
      exact (hy.2 i).trans hHi

/-- Physical boundary starts form a Lebesgue null subset of the initial
lower fibre; its two exterior intervals still remain part of the measure. -/
theorem ae_interior_greaterYInitialFibre {n : ℕ} {l u : ℝ} (x : Fin n → ℝ) :
    ∀ᵐ y ∂((volume : Measure (Fin (n+1) → ℝ)).restrict (greaterYInitialFibre (Icc l u) x)),
      ∀ i, y i ∈ Ioo l u := by
  have hNe (e : ℝ) : ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), ∀ i, y i ≠ e := by
    rw [volume_pi]
    exact ae_all_iff.mpr (fun i => Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) i e)
  filter_upwards [ae_restrict_mem (measurableSet_greaterYInitialFibre measurableSet_Icc x),
    ae_restrict_of_ae (hNe l),ae_restrict_of_ae (hNe u)] with y hy hl hu i
  exact ⟨lt_of_le_of_ne (hy.2 i).1 (hl i).symm,lt_of_le_of_ne (hy.2 i).2 (hu i)⟩

/-- Almost every initial fibre point is in the strict open lower chamber. -/
theorem ae_strictInterior_greaterYInitialFibre {n : ℕ} {l u : ℝ} (x : Fin n → ℝ) :
    ∀ᵐ y ∂((volume : Measure (Fin (n+1) → ℝ)).restrict (greaterYInitialFibre (Icc l u) x)),
      y ∈ interiorStrictChamber (Ioo l u) (n+1) := by
  have hInj : ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), Injective y := by
    rw [volume_pi]
    exact ae_injective_tuple volume (n+1)
  filter_upwards [ae_restrict_mem (measurableSet_greaterYInitialFibre measurableSet_Icc x),
    ae_restrict_of_ae hInj,ae_interior_greaterYInitialFibre x] with y hy hi hI
  exact ⟨(monotone_greaterYInterlaces_Y hy.1).strictMono_of_injective hi,hI⟩

/-- The real source normalizer over both exterior lower intervals. -/
def greaterYPhysicalProjectionNormalizer {n : ℕ} (l u : ℝ) (m : ℝ → ℝ)
    (hhat : (Fin (n+1) → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y in greaterYInitialFibre (Icc l u) x, (∏ i, m (y i))*hhat y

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
local notation "cdf" => F.reverseAbsorbedProjectionCDF hlu

/-- Equation (25) in the greater-Y orientation with two finite absorbing
primal endpoints. Both exterior intervals are integrated to their physical
walls and retain CDF traces one and zero. -/
theorem integral_reverseAbsorbed_weighted_greaterYDensity {n : ℕ}
    {t : ℝ} (ht : 0 < t) (x xp : Fin (n+1) → ℝ) (yp : Fin (n+2) → ℝ)
    (hx : ∀ i, x i ∈ J) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x) :
    let d := fun y : Fin (n+2) → ℝ => (∏ i, m (y i)) *
      diffusionBlockDensity (greaterYRankStep (n+1)) (p t) (cdf t) (phat t.toNNReal) m x xp y yp
    IntegrableOn d (greaterYInitialFibre J x) ∧
      (∫ y in greaterYInitialFibre J x, d y) =
        (∏ j, m (yp j)) * determinantKernel (p t) x xp := by
  intro d
  let lo : Fin (n+2) → ℝ := Fin.cons (α := fun _ => ℝ) l x
  let hi : Fin (n+2) → ℝ := Fin.snoc (α := fun _ => ℝ) x u
  have hLo (i : Fin (n+2)) : lo i ∈ J := by
    refine Fin.cases (show l ∈ J from ⟨le_rfl,hlu.le⟩) (fun j => hx j) i
  have hHi (i : Fin (n+2)) : hi i ∈ J := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [hi,Fin.snoc_last] using (show u ∈ J from ⟨hlu.le,le_rfl⟩)
    · simpa only [hi,Fin.snoc_castSucc] using hx j
  have hOrd (i : Fin (n+2)) : lo i ≤ hi i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · change l ≤ x 0
      exact (hx 0).1
    · change x i ≤ hi i.succ
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.succ_last,hi,Fin.snoc_last] using (hx (Fin.last n)).2
      · rw [show j.castSucc.succ=j.succ.castSucc from Fin.ext rfl]
        simpa only [hi,Fin.snoc_castSucc] using hOrder j.castSucc_lt_succ.le
  let H := F.reverseAbsorbedProjectionLocalData hlu hNull Lb hb R G hc hk ht xp yp lo hi hxp hyp hOrd
    (fun i => Icc_subset_Icc (hLo i).1 (hHi i).2)
    (fun i => Ioo_subset_Ioo (hLo i).1 (hHi i).2)
  have hLoEval (f : ℝ → ℝ) (i : Fin (n+2)) :
      f (lo i) = (@Fin.cons (n+1) (fun _ => ℝ) (f l) (fun j => f (x j))) i := by
    exact Fin.cases rfl (fun _ => rfl) i
  have hHiEval (f : ℝ → ℝ) (i : Fin (n+2)) :
      f (hi i) = (@Fin.snoc (n+1) (fun _ => ℝ) (fun j => f (x j)) (f u)) i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [hi,Fin.snoc_last,Fin.snoc_castSucc]
  have hPl (z : ℝ) : p t l z = 0 :=
    closedActualDualDensity_eq_zero_of_start_notMem G hNull hc hk (by simp) t z
  have hPu (z : ℝ) : p t u z = 0 :=
    closedActualDualDensity_eq_zero_of_start_notMem G hNull hc hk (by simp) t z
  have hFl (j : Fin (n+2)) : cdf t l (yp j) = 1 := by
    rw [F.reverseAbsorbedProjectionCDF_eq hlu (hyp j),projIcc_of_mem hlu.le ⟨le_rfl,hlu.le⟩]
    exact F.reverseAbsorbedRealCDF_lower hlu _ _
  have hFu (j : Fin (n+2)) : cdf t u (yp j) = 0 := by
    rw [F.reverseAbsorbedProjectionCDF_eq hlu (hyp j),projIcc_of_mem hlu.le ⟨hlu.le,le_rfl⟩]
    exact F.reverseAbsorbedRealCDF_upper hlu _ _
  have hFibre := greaterYInitialFibre_Icc_eq_rectangle x hx
  refine ⟨?_,?_⟩
  · rw [hFibre]
    exact integrableOn_weighted_diffusionBlockDensity_rectangle _ _ _ _ _ _ _ _ lo hi H.integrable_lowerRows
  · rw [hFibre]
    rw [integral_weighted_diffusionBlockDensity_rectangle_of_local _ _ _ _ _ _ _ _ lo hi H]
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := BlockFormula.A (p t) x xp
    let U : Matrix (Fin (n+1)) (Fin (n+2)) ℝ := fun i j => cdf t (x i) (yp j)
    let w : Fin (n+2) → ℝ := fun j => m (yp j)
    have hMat : Matrix.fromBlocks A
        (fun i j => m (yp j)*(cdf t (x i) (yp j)-greaterYRankStep (n+1) i j))
        (fun i j => p t (lo i) (xp j)-p t (hi i) (xp j))
        (fun i j => m (yp j)*(cdf t (lo i) (yp j)-cdf t (hi i) (yp j))) =
      Matrix.fromBlocks A ((U-greaterYRankStep (n+1))*Matrix.diagonal w)
        (greaterYDifference (n+1)*A)
        ((greaterYLeftCDFTrace (n+1)+greaterYDifference (n+1)*U)*Matrix.diagonal w) := by
      congr 1
      · ext i j
        rw [Matrix.mul_diagonal]
        exact mul_comm _ _
      · ext i j
        rw [greaterYDifference_mul_endpointValues]
        change p t (lo i) (xp j)-p t (hi i) (xp j) =
          (@Fin.cons (n+1) (fun _ => ℝ) 0 (fun k => p t (x k) (xp j))) i -
          (@Fin.snoc (n+1) (fun _ => ℝ) (fun k => p t (x k) (xp j)) 0) i
        rw [hLoEval (fun r => p t r (xp j)),hHiEval (fun r => p t r (xp j)),hPl,hPu]
      · ext i j
        rw [Matrix.mul_diagonal,greaterYLeftCDFTrace_add_mul_endpointValues]
        change m (yp j)*(cdf t (lo i) (yp j)-cdf t (hi i) (yp j)) =
          ((@Fin.cons (n+1) (fun _ => ℝ) 1 (fun k => cdf t (x k) (yp j))) i -
            (@Fin.snoc (n+1) (fun _ => ℝ) (fun k => cdf t (x k) (yp j)) 0) i)*m (yp j)
        rw [hLoEval (fun r => cdf t r (yp j)),hHiEval (fun r => cdf t r (yp j)),hFl,hFu]
        exact mul_comm _ _
    rw [hMat]
    exact det_diffusionBlock_greaterY_initial_rows A U w

/-- Equation (25) for the exact physical raw determinant. The C entries
at physical reflecting starts are the genuine continuous continuation. -/
theorem integral_reverseAbsorbedBlockDensity_weighted_greaterY {n : ℕ}
    {t : ℝ} (ht : 0 < t) (x xp : Fin (n+1) → ℝ) (yp : Fin (n+2) → ℝ)
    (hx : ∀ i, x i ∈ J) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x) :
    let d := fun y : Fin (n+2) → ℝ => (∏ i, m (y i)) *
      F.reverseAbsorbedBlockDensity hlu hNull Lb hb R G hc hk (greaterYRankStep (n+1)) t
        (Sum.elim x y) (Sum.elim xp yp)
    IntegrableOn d (greaterYInitialFibre J x) ∧
      (∫ y in greaterYInitialFibre J x, d y) =
        (∏ j, m (yp j)) * determinantKernel (p t) x xp := by
  intro d
  obtain ⟨hi,hv⟩ := F.integral_reverseAbsorbed_weighted_greaterYDensity hlu hNull Lb hb R G hc hk ht
    x xp yp hx hxp hyp hOrder
  have he : d =ᵐ[volume.restrict (greaterYInitialFibre J x)]
      (fun y => (∏ i, m (y i))*diffusionBlockDensity (greaterYRankStep (n+1)) (p t) (cdf t)
        (phat t.toNNReal) m x xp y yp) := by
    filter_upwards [ae_interior_greaterYInitialFibre x] with y hy
    exact congrArg (fun r => (∏ i, m (y i))*r)
      (F.reverseAbsorbedBlockDensity_eq_diffusionBlockDensity hlu hNull Lb hb R G hc hk _ ht x xp y yp hxp hy hyp)
  exact ⟨hi.congr he.symm,(integral_congr_ae he).trans hv⟩

/-- Equation (27) for the actual finite greater-Y density. Both true
normalizers retain explicit integrability and strict positive finiteness. -/
theorem integral_reverseAbsorbedBlockDensity_normalized_greaterY {n : ℕ}
    {t : ℝ} (ht : 0 < t) (lambda : ℝ) (hhat : (Fin (n+2) → ℝ) → ℝ)
    (x xp : Fin (n+1) → ℝ) (yp : Fin (n+2) → ℝ)
    (hx : ∀ i, x i ∈ J) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x)
    (hPos : ∀ y ∈ interiorStrictChamber I (n+2), 0 < hhat y)
    (hHx : IntegrableOn (fun y : Fin (n+2) → ℝ => (∏ i, m (y i))*hhat y)
        (greaterYInitialFibre J x) ∧ 0 < greaterYPhysicalProjectionNormalizer l u m hhat x)
    (hHxp : IntegrableOn (fun y : Fin (n+2) → ℝ => (∏ i, m (y i))*hhat y)
        (greaterYInitialFibre J xp) ∧ 0 < greaterYPhysicalProjectionNormalizer l u m hhat xp) :
    let rate := Real.exp (-lambda*t)
    let H := greaterYPhysicalProjectionNormalizer l u m hhat
    let q := fun y => F.reverseAbsorbedBlockDensity hlu hNull Lb hb R G hc hk (greaterYRankStep (n+1)) t
      (Sum.elim x y) (Sum.elim xp yp)
    let d := fun y => (((∏ i, m (y i))*hhat y)/H x) * ((rate*hhat yp/hhat y)*q y)
    IntegrableOn d (greaterYInitialFibre J x) ∧
      (∫ y in greaterYInitialFibre J x, d y) =
        ((rate*H xp/H x)*determinantKernel (p t) x xp)*(((∏ j, m (yp j))*hhat yp)/H xp) := by
  intro rate H q d
  obtain ⟨hi,hv⟩ := F.integral_reverseAbsorbedBlockDensity_weighted_greaterY hlu hNull Lb hb R G hc hk
    ht x xp yp hx hxp hyp hOrder
  have he : d =ᵐ[volume.restrict (greaterYInitialFibre J x)]
      (fun y => (rate*hhat yp/H x)*((∏ i, m (y i))*q y)) := by
    filter_upwards [ae_strictInterior_greaterYInitialFibre x] with y hy
    have hh : hhat y ≠ 0 := (hPos y hy).ne'
    dsimp [d]
    field_simp [hh,hHx.2.ne']
  refine ⟨(hi.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,hv]
  field_simp [show H x ≠ 0 from hHx.2.ne',show H xp ≠ 0 from hHxp.2.ne']

end Stochastic.ScalarTwoRegularSiegmundFamily
end InterlacingDiffusions
