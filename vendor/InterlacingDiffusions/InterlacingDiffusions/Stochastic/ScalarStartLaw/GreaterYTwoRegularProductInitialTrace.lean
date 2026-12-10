module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularProductTests
public import InterlacingDiffusions.Kernel.StrictInitialOffDiagonal
public import InterlacingDiffusions.Analysis.GreaterYBlockProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks

/-! Initial trace of the literal reversed finite block on separated
smooth product tests. Weak contact starts and physical reflected lower
wall starts are retained. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option Elab.async false
open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology Interval BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "mid" => ((l+u)/2)
local notation "m" => scalarSpeedDensity E.diffusion E.drift mid 1
variable {nx ny m₀ : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny
local notation "entry" => F.reverseAbsorbedBlockEntry hlu hNull L hb R G hc hk
local notation "Q₀" => F.reverseAbsorbedProductBlockTest hlu hNull L hb R G hc hk

/-- The actual reversed block has the product evaluation as its initial
trace for moving physical starts. Upper starts are interior, lower
starts may lie at either reflecting wall, and initial contacts may be weak. -/
theorem tendsto_reverseAbsorbedProductBlockTest_initial
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ n, 0 < τ n)
    (e : Fin m₀ ≃ ι) (x : ι → J) (ξ : ℕ → ι → J)
    (hX : ∀ i, (x (.inl i)).val ∈ I) (hΞ : ∀ n i, (ξ n (.inl i)).val ∈ I)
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
    | .inl i,.inr j => ∫ z in Icc r s, f (.inr j) z * (m z *
        ((if (x (.inl i)).val ≤ z then 1 else 0)-rank i j))
    | .inr i,.inl j => -(f' (.inl j) (x (.inr i)).val / m (x (.inr i)).val)
    | .inr i,.inr j => f (.inr j) (x (.inr i)).val
  have hOffIcc (j : ι) (z : ℝ) (hz : z ∉ Icc r s) : f j z = 0 ∧ f' j z = 0 :=
    hSupp j z (fun hs => hz (Ioo_subset_Icc_self (hBox j hs)))
  have hZeroL (j : ι) : f j r = 0 := (hSupp j r (fun hs => (lt_irrefl r) (hBox j hs).1)).1
  have hZeroR (j : ι) : f j s = 0 := (hSupp j s (fun hs => (lt_irrefl s) (hBox j hs).2)).1
  have hξI (i : Fin nx) : Tendsto
      (fun n => (⟨(ξ n (.inl i)).val,hΞ n i⟩ : I)) atTop (𝓝 ⟨(x (.inl i)).val,hX i⟩) :=
    tendsto_subtype_rng.mpr ((continuous_subtype_val.tendsto (x (.inl i))).comp (hξ (.inl i)))
  have hEntry (i j : ι) : Tendsto (fun n => A n i j) atTop (𝓝 (L₀ i j)) := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h := reverseAbsorbedA_test_tendsto_initial hNull G hc hk hτ
          (Eventually.of_forall hPos) (hξI i) hK (f (.inl j)) (hf _) (fun z hz => (hOffIcc _ z hz).1)
        apply h.congr'
        exact Eventually.of_forall fun n => by
          change (∫ z in Icc r s, f (.inl j) z * actualLifetimeRegularDensity G
            (dualInteriorRegular (E := E)) hNull hc hk (τ n) (ξ n (.inl i)).val z) = _
          apply integral_congr_ae
          exact Eventually.of_forall fun z => by
            dsimp only [A,Matrix.of_apply,reverseAbsorbedBlockEntry]
            rw [closedActualDualDensity_eq_of_start_mem G hNull hc hk (hΞ n i)]
            simp only [actualLifetimeRegularDensityReal,Real.toNNReal_coe]
      | inr j =>
        simpa only [A,L₀,Matrix.of_apply,reverseAbsorbedBlockEntry,Real.toNNReal_coe] using
          F.reverseAbsorbedB_test_tendsto_initial hlu hNull L hb G hτ hPos (hξI i) hK
            (f (.inr j)) (hf _).continuousOn (rank i j)
    | inr i =>
      cases j with
      | inl j =>
        simpa only [A,L₀,Matrix.of_apply,reverseAbsorbedBlockEntry] using
          F.reverseAbsorbedC_test_tendsto_initial hlu hNull L hb R hτ (Eventually.of_forall hPos)
            (hξ (.inr i)) hrs hK (f (.inl j)) (f' (.inl j)) (hfD _) (hfC _)
            (fun z hz => (hOffIcc _ z hz).2) (hZeroL _) (hZeroR _)
      | inr j =>
        simpa only [A,L₀,Matrix.of_apply,reverseAbsorbedBlockEntry,Real.toNNReal_coe] using
          F.reverseAbsorbedD_test_tendsto_initial hlu hNull L hb R hτ (Eventually.of_forall hPos)
            (hξ (.inr i)) hK (f (.inr j)) (hf _) (fun z hz => (hOffIcc _ z hz).1)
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
      change (∫ z in Icc r s, f (.inr j') z * (m z *
        ((if (x (.inl i')).val ≤ z then 1 else 0)-rank i' j'))) = 0
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun z => by
        change f (.inr j') z * (m z * ((if (x (.inl i')).val ≤ z then 1 else 0)-rank i' j')) = 0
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
    (F.reverseAbsorbedProductBlockTest_eq_det hlu hNull L hb R G hc hk hK
      (NNReal.coe_pos.mpr (hPos n)) rank (fun i => (ξ n i).val)
      (fun i => (ξ n i).property) f (fun j => (hf j).continuousOn)).symm

/-- The same checked trace in the literal opposite unequal source rank,
with one more reflected lower coordinate than absorbed upper coordinates. -/
theorem tendsto_reverseAbsorbedGreaterYProductBlockTest_initial
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ n, 0 < τ n)
    (x : (Fin n ⊕ Fin (n+1)) → J) (ξ : ℕ → (Fin n ⊕ Fin (n+1)) → J)
    (hX : ∀ i, (x (.inl i)).val ∈ I) (hΞ : ∀ n i, (ξ n (.inl i)).val ∈ I)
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
    Tendsto (fun N => F.reverseAbsorbedProductBlockTest hlu hNull L hb R G hc hk
      (Measure.pi (fun _ : Fin n ⊕ Fin (n+1) => volume.restrict (Icc r s))) (greaterYRankStep n)
      (fun z => ∏ j, f j (z j)) (τ N : ℝ) (fun i => (ξ N i).val))
      atTop (𝓝 (∏ j, f j (x j).val)) := by
  have h := F.tendsto_reverseAbsorbedProductBlockTest_initial hlu hNull L hb R G hc hk
    hτ hPos (greaterYFlowRankEquiv n) x ξ hX hΞ hξ hx hrs hK f f' hf hfD hfC lo hi hBox hOrder hSupp
  have hrank : (fun i j => flowRankShift
      (fun z => ((greaterYFlowRankEquiv n).symm z).val) (.inl i) (.inr j)) = greaterYRankStep n := by
    funext i j
    exact greaterYFlowRankShift_upperRight i j
  simpa only [hrank] using h

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
