module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightScalarInitialTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightProductTests
public import InterlacingDiffusions.Kernel.StrictInitialOffDiagonal
public import InterlacingDiffusions.Analysis.GreaterYBlockProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks

/-! Initial trace of the actual greater-Y right-wall block on separated
smooth product tests, including weak interlacing at physical starts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology Interval BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "Phys" => (insert wall I : Set ℝ)
local notation "mhat" => scalarScaleDensity a b c k
local notation "kd" => (1/(a c*k))
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

local notation "C₀" => absorbingRightBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Q₀" => absorbingRightProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

variable {nx ny m₀ : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny
local notation "entry" => absorbingRightBlockEntry X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hN in
/-- The actual one-wall block has the product evaluation as its initial
trace for moving physical starts, including reflecting and absorbing
starts at the right endpoint and weak interlacing. -/
theorem tendsto_absorbingRightProductBlockTest_initial
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ n, 0 < τ n)
    (e : Fin m₀ ≃ ι) (x : ι → Phys) (ξ : ℕ → ι → Phys)
    (hξ : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 (x i)))
    (hx : Monotone (fun i : Fin m₀ => (x (e i)).val))
    {r s : ℝ} (hrs : r ≤ s) (hK : Icc r s ⊆ I)
    (f f' : ι → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (hfD : ∀ j z, z ∈ Icc r s → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, Continuous (f' j))
    (lo hi : ι → ℝ) (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo r s)
    (hOrder : ∀ i j : Fin m₀, i < j → hi (e i) < lo (e j))
    (hSupp : ∀ j z, z ∉ Icc (lo j) (hi j) → f j z = 0 ∧ f' j z = 0) :
    let rank : Matrix (Fin nx) (Fin ny) ℝ :=
      fun i j => flowRankShift (fun z => (e.symm z).val) (.inl i) (.inr j)
    Tendsto (fun n => Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc r s))) rank
      (fun z => ∏ j, f j (z j)) (τ n : ℝ) (fun i => (ξ n i).val))
      atTop (𝓝 (∏ j, f j (x j).val)) := by
  classical
  let rank : Matrix (Fin nx) (Fin ny) ℝ :=
    fun i j => flowRankShift (fun z => (e.symm z).val) (.inl i) (.inr j)
  let A (n : ℕ) : Matrix ι ι ℝ :=
    Matrix.of fun i j => ∫ z in Icc r s, f j z * entry rank i j (τ n : ℝ) (ξ n i).val z
  let L₀ : Matrix ι ι ℝ := Matrix.of fun i j =>
    match i,j with
    | .inl i,.inl j => f (.inl j) (x (.inl i)).val
    | .inl i,.inr j => ∫ z in Icc r s, f (.inr j) z * (mhat z *
        ((if (x (.inl i)).val ≤ z then 1 else 0)-rank i j))
    | .inr i,.inl j => -(f' (.inl j) (x (.inr i)).val / mhat (x (.inr i)).val)
    | .inr i,.inr j => f (.inr j) (x (.inr i)).val
  have hOffIcc (j : ι) (z : ℝ) (hz : z ∉ Icc r s) : f j z = 0 ∧ f' j z = 0 :=
    hSupp j z (fun hs => hz (Ioo_subset_Icc_self (hBox j hs)))
  have hZeroL (j : ι) : f j r = 0 := (hSupp j r (fun hs => (lt_irrefl r) (hBox j hs).1)).1
  have hZeroR (j : ι) : f j s = 0 := (hSupp j s (fun hs => (lt_irrefl s) (hBox j hs).2)).1
  have hEntry (i j : ι) : Tendsto (fun n => A n i j) atTop (𝓝 (L₀ i j)) := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simpa only [A,L₀,Matrix.of_apply,absorbingRightBlockEntry,closedProductBlockMatrix,
          Real.toNNReal_coe] using absorbingRight_A_test_tendsto_initial X Y R R' D' hd
            hNull hc hk q₀ hN hτ (Eventually.of_forall hPos) (hξ (.inl i)) hrs hK
            (f (.inl j)) (hf _) (fun z hz => (hOffIcc _ z hz).1)
      | inr j =>
        simpa only [A,L₀,Matrix.of_apply,absorbingRightBlockEntry,closedProductBlockMatrix,
          Real.toNNReal_coe] using absorbingRight_B_test_tendsto_initial X Y R R' D' hd
            hNull hc hk q₀ hN hτ hPos (hξ (.inl i)) hK (f (.inr j))
            (hf _).continuousOn (rank i j)
    | inr i =>
      cases j with
      | inl j =>
        let g (z : ℝ) := f' (.inl j) z / mhat z
        have hg₀ (z : ℝ) (hz : z ∉ Icc r s) : g z = 0 := by
          simp [g,(hOffIcc _ z hz).2]
        have hg : Continuous g := continuous_of_continuousOn_of_zero_outside_interior_compact
          isCompact_Icc hK R.isOpen ((hfC (.inl j)).continuousOn.div (R.scaleDensity_continuousOn hc k)
            (fun z _ => (scalarScaleDensity_pos a b c hk z).ne')) hg₀
        have h := (absorbingRight_D_test_tendsto_initial X Y G R R' D' hd hNull hc hk L hbd hρ hNoise
          q₀ u v huv hN hτ (Eventually.of_forall hPos) (hξ (.inr i)) hK g hg hg₀).neg
        apply h.congr'
        exact Eventually.of_forall fun n => by
          change -(∫ z in Icc r s, g z * pd (τ n) u v (ξ n (.inr i)).val z) =
            ∫ z in Icc r s, f (.inl j) z * C₀ (τ n : ℝ) (ξ n (.inr i)).val z
          rw [absorbingRightBlockC_setIntegral_eq X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
            q₀ u v huv hN hrs hK (NNReal.coe_pos.mpr (hPos n))
            (ξ n (.inr i)).property _ _ (hfD _) (hfC _).continuousOn (hZeroL _) (hZeroR _)]
          simp only [Real.toNNReal_coe,g]
      | inr j =>
        simpa only [A,L₀,Matrix.of_apply,absorbingRightBlockEntry,closedProductBlockMatrix,
          Real.toNNReal_coe] using absorbingRight_D_test_tendsto_initial X Y G R R' D' hd hNull hc hk
            L hbd hρ hNoise q₀ u v huv hN hτ (Eventually.of_forall hPos) (hξ (.inr i)) hK
            (f (.inr j)) (hf _) (fun z hz => (hOffIcc _ z hz).1)
  let N := L₀.submatrix e e
  have hrank (i j : Fin m₀) :
      flowRankShift (fun z => (e.symm z).val) (e i) (e j) = (if i < j then 1 else 0) := by
    simp only [flowRankShift,Equiv.symm_apply_apply,Fin.lt_def]
  have hZero (i j : Fin m₀)
      (hdir : (i < j ∧ (x (e i)).val < lo (e j)) ∨ (j < i ∧ hi (e j) < (x (e i)).val)) :
      N i j = 0 := by
    have hmiss : (x (e i)).val ∉ Icc (lo (e j)) (hi (e j)) := by
      intro hs
      rcases hdir with ⟨_,h⟩ | ⟨_,h⟩
      · exact not_le_of_gt h hs.1
      · exact not_le_of_gt h hs.2
    obtain ⟨hf₀,hf₁⟩ := hSupp _ _ hmiss
    have hStep (z : ℝ) (hz : z ∈ Icc (lo (e j)) (hi (e j))) :
        (if (x (e i)).val ≤ z then (1 : ℝ) else 0) = flowRankShift (fun z => (e.symm z).val) (e i) (e j) := by
      rw [hrank]
      rcases hdir with ⟨hij,h⟩ | ⟨hji,h⟩
      · rw [ite_eq_left hij,ite_eq_left (h.le.trans hz.1)]
      · rw [ite_eq_right (not_lt_of_gt hji),ite_eq_right (not_le_of_gt (hz.2.trans_lt h))]
    cases hI : e i <;> cases hJ' : e j
    · simpa only [N,Matrix.submatrix_apply,L₀,Matrix.of_apply,hI,hJ'] using hf₀
    · rename_i i' j'
      simp only [N,Matrix.submatrix_apply,L₀,Matrix.of_apply,hI,hJ']
      change (∫ z in Icc r s, f (.inr j') z * (mhat z *
        ((if (x (.inl i')).val ≤ z then 1 else 0)-rank i' j'))) = 0
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun z => by
        change f (.inr j') z * (mhat z * ((if (x (.inl i')).val ≤ z then 1 else 0)-rank i' j')) = 0
        by_cases hs : z ∈ Icc (lo (.inr j')) (hi (.inr j'))
        · have hs' : z ∈ Icc (lo (e j)) (hi (e j)) := by rwa [hJ']
          have h := hStep z hs'
          rw [hI,hJ'] at h
          have h' : (if (x (.inl i')).val ≤ z then (1 : ℝ) else 0) = rank i' j' := h
          rw [h',sub_self,mul_zero,mul_zero]
        · rw [(hSupp _ _ hs).1,zero_mul]
    · simp only [N,Matrix.submatrix_apply,L₀,Matrix.of_apply,hI,hJ'] at hf₁ ⊢
      rw [hf₁,zero_div,neg_zero]
    · simpa only [N,Matrix.submatrix_apply,L₀,Matrix.of_apply,hI,hJ'] using hf₀
  have hD : L₀.det = ∏ j, f j (x j).val := by
    rw [← Matrix.det_submatrix_equiv_self e L₀]
    have h := det_eq_prod_diagonal_of_ordered_supports
      (fun i => (x (e i)).val) (fun i => lo (e i)) (fun i => hi (e i)) hx hOrder N hZero
    rw [h]
    have hd (i : Fin m₀) : N i i = f (e i) (x (e i)).val := by
      cases hI : e i <;> simp only [N,Matrix.submatrix_apply,L₀,Matrix.of_apply,hI]
    simp_rw [hd]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  have hMat : Tendsto A atTop (𝓝 L₀) := tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => hEntry i j
  have h : Tendsto (fun n => (A n).det) atTop (𝓝 L₀.det) :=
    (continuous_id.matrix_det.tendsto L₀).comp hMat
  rw [hD] at h
  apply h.congr'
  exact Eventually.of_forall fun n =>
    (absorbingRightProductBlockTest_eq_det X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hN hK (NNReal.coe_pos.mpr (hPos n)) rank (fun i => (ξ n i).val)
      (fun i => (ξ n i).property) f (fun j => (hf j).continuousOn)).symm

include D hd q₀ huv hN in
/-- The same checked trace in the literal opposite unequal source rank,
with one more reflected lower coordinate than absorbed upper coordinates. -/
theorem tendsto_absorbingRightGreaterYProductBlockTest_initial
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ n, 0 < τ n)
    (x : (Fin n ⊕ Fin (n+1)) → Phys) (ξ : ℕ → (Fin n ⊕ Fin (n+1)) → Phys)
    (hξ : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 (x i)))
    (hx : Monotone (fun i : Fin (2*n+1) => (x (greaterYFlowRankEquiv n i)).val))
    {r s : ℝ} (hrs : r ≤ s) (hK : Icc r s ⊆ I)
    (f f' : (Fin n ⊕ Fin (n+1)) → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (hfD : ∀ j z, z ∈ Icc r s → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, Continuous (f' j))
    (lo hi : (Fin n ⊕ Fin (n+1)) → ℝ) (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo r s)
    (hOrder : ∀ i j : Fin (2*n+1), i < j →
      hi (greaterYFlowRankEquiv n i) < lo (greaterYFlowRankEquiv n j))
    (hSupp : ∀ j z, z ∉ Icc (lo j) (hi j) → f j z = 0 ∧ f' j z = 0) :
    Tendsto (fun N => absorbingRightProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
      (Measure.pi (fun _ : Fin n ⊕ Fin (n+1) => volume.restrict (Icc r s))) (greaterYRankStep n)
      (fun z => ∏ j, f j (z j)) (τ N : ℝ) (fun i => (ξ N i).val))
      atTop (𝓝 (∏ j, f j (x j).val)) := by
  have h := tendsto_absorbingRightProductBlockTest_initial X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
    q₀ u v huv hN hτ hPos (greaterYFlowRankEquiv n) x ξ hξ hx hrs hK f f' hf hfD hfC lo hi hBox hOrder hSupp
  have hrank : (fun i j => flowRankShift
      (fun z => ((greaterYFlowRankEquiv n).symm z).val) (.inl i) (.inr j)) = greaterYRankStep n := by
    funext i j
    exact greaterYFlowRankShift_upperRight i j
  simpa only [hrank] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
