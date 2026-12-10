module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftScalarInitialTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSourceRankEquivalences
public import InterlacingDiffusions.Kernel.StrictInitialOffDiagonal
public import InterlacingDiffusions.Kernel.FlowBlockPositivity

/-! The vanishing remaining-time limit of the actual equal-size
absorbing-left block on smooth products in ordered terminal boxes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "D₀" => fun (t x z : ℝ) => pd t.toNNReal u v x z
local notation "P₀" => fun (t x z : ℝ) => p t.toNNReal x z
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "Q₀" => absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v


variable {n : ℕ}
local notation "ι" => Fin n ⊕ Fin n
local notation "e" => equalFlowRankEquiv n
local notation "entry" => absorbingLeftBlockEntry X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv in
/-- On ordered terminal boxes the actual block converges to evaluation
at the source, jointly with a moving interior start. The source rank can
be weak because the terminal supports remain strictly ordered. -/
theorem tendsto_absorbingLeftEqualProductBlockTest_initial
    (U : LifetimeScalarKernelFamily a d E hB ℱ hBa hind)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ m, 0 < τ m)
    (x : ι → I) (ξ : ℕ → ι → I)
    (hξ : ∀ i, Tendsto (fun m => ξ m i) atTop (𝓝 (x i)))
    (hx : Monotone (fun i : Fin (2*n) => (x (e i)).val))
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I)
    (f f' : ι → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (hfD : ∀ j z, z ∈ Icc l r → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, Continuous (f' j))
    (lo hi : ι → ℝ)
    (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo l r)
    (hOrder : ∀ i j : Fin (2*n), i < j → hi (e i) < lo (e j))
    (hSupp : ∀ j z, z ∉ Icc (lo j) (hi j) → f j z = 0 ∧ f' j z = 0) :
    let rank : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      flowRankShift equalFlowRank (.inl i) (.inr j)
    Tendsto (fun m => Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc l r))) rank
      (fun z => ∏ j, f j (z j)) (τ m : ℝ) (fun i => (ξ m i).val))
      atTop (𝓝 (∏ j, f j (x j).val)) := by
  classical
  let rank : Matrix (Fin n) (Fin n) ℝ := fun i j => flowRankShift equalFlowRank (.inl i) (.inr j)
  let A (m : ℕ) : Matrix ι ι ℝ :=
    Matrix.of fun i j => ∫ z in Icc l r, f j z * entry rank i j (τ m : ℝ) (ξ m i).val z
  let L₀ : Matrix ι ι ℝ := Matrix.of fun i j =>
    match i,j with
    | .inl i,.inl j => f (.inl j) (x (.inl i)).val
    | .inl i,.inr j => ∫ z in Icc l r, f (.inr j) z * (mhat z *
        ((if (x (.inl i)).val ≤ z then 1 else 0)-rank i j))
    | .inr i,.inl j => -(f' (.inl j) (x (.inr i)).val / mhat (x (.inr i)).val)
    | .inr i,.inr j => f (.inr j) (x (.inr i)).val
  have hEnd' : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤ := Or.inl hSigma
  have hOffIcc (j : ι) (z : ℝ) (hz : z ∉ Icc l r) : f j z = 0 ∧ f' j z = 0 :=
    hSupp j z (fun hs => hz (Ioo_subset_Icc_self (hBox j hs)))
  have hZeroL (j : ι) : f j l = 0 := (hSupp j l (fun hs => (lt_irrefl l) (hBox j hs).1)).1
  have hZeroR (j : ι) : f j r = 0 := (hSupp j r (fun hs => (lt_irrefl r) (hBox j hs).2)).1
  have hEntry (i j : ι) : Tendsto (fun m => A m i j) atTop (𝓝 (L₀ i j)) := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simpa only [A,L₀,Matrix.of_apply,absorbingLeftBlockEntry,closedProductBlockMatrix,
          Real.toNNReal_coe] using absorbingLeft_P_test_tendsto_initial X R hNull hc hk hτ
            (Eventually.of_forall hPos) (hξ (.inl i)) (f (.inl j)) (hf _)
            (fun z hz => (hOffIcc _ z hz).1)
      | inr j =>
        have h := absorbingLeft_B_test_tendsto_initial X Y G R R' D D' hd hNull hc hk L hbd
          hρ hNoise q₀ u v huv hSigma hτ hPos (hξ (.inl i)) hJ (f (.inr j))
          (hf _).continuousOn (rank i j)
        apply h.congr'
        exact Eventually.of_forall fun m => by
          have hn : (ξ m (.inl i)).val ≠ wall := fun he => D.endpoint_outside
            (he ▸ (ξ m (.inl i)).property)
          simp only [A,Matrix.of_apply,absorbingLeftBlockEntry,closedProductBlockMatrix,
            absorbingLeftBlockCDF,ite_eq_right hn,Real.toNNReal_coe]
    | inr i =>
      cases j with
      | inl j =>
        let g (z : ℝ) := f' (.inl j) z / mhat z
        have hg₀ (z : ℝ) (hz : z ∉ Icc l r) : g z = 0 := by
          simp [g,(hOffIcc _ z hz).2]
        have hg : Continuous g := continuous_of_continuousOn_of_zero_outside_interior_compact
          isCompact_Icc hJ R.isOpen ((hfC (.inl j)).continuousOn.div (R.scaleDensity_continuousOn hc k)
            (fun z _ => (scalarScaleDensity_pos a b c hk z).ne')) hg₀
        have h := (absorbingLeft_D_test_tendsto_initial Y G R R' D' hd hNull hc hk L hbd hρ hNoise
          q₀ u v huv hEnd' U hτ (Eventually.of_forall hPos) (hξ (.inr i)) hJ g hg hg₀).neg
        apply h.congr'
        exact Eventually.of_forall fun m => by
          change -(∫ z in Icc l r, pd (τ m) u v (ξ m (.inr i)).val z * g z) =
            ∫ z in Icc l r, f (.inl j) z * C₀ (τ m : ℝ) (ξ m (.inr i)).val z
          rw [absorbingLeftBlockC_setIntegral_eq X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
            q₀ u v huv hEnd' hlr hJ (NNReal.coe_pos.mpr (hPos m))
            (mem_insert_of_mem wall (ξ m (.inr i)).property) _ _ (hfD _) (hfC _).continuousOn
            (hZeroL _) (hZeroR _)]
          simp only [Real.toNNReal_coe,g,mul_comm]
      | inr j =>
        simpa only [A,L₀,Matrix.of_apply,absorbingLeftBlockEntry,closedProductBlockMatrix,
          Real.toNNReal_coe,mul_comm] using absorbingLeft_D_test_tendsto_initial Y G R R' D'
            hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd' U hτ (Eventually.of_forall hPos)
            (hξ (.inr i)) hJ (f (.inr j)) (hf _) (fun z hz => (hOffIcc _ z hz).1)
  let N := L₀.submatrix e e
  have hrank (i j : Fin (2*n)) :
      flowRankShift equalFlowRank (e i) (e j) = (if i < j then 1 else 0) := by
    have heq (i : Fin (2*n)) : equalFlowRank (e i) = i.val := by
      simpa only [Equiv.symm_apply_apply] using (equalFlowRankEquiv_symm_val (e i)).symm
    simp only [flowRankShift,heq,Fin.lt_def]
  have hZero (i j : Fin (2*n))
      (hdir : (i < j ∧ (x (e i)).val < lo (e j)) ∨ (j < i ∧ hi (e j) < (x (e i)).val)) :
      N i j = 0 := by
    have hmiss : (x (e i)).val ∉ Icc (lo (e j)) (hi (e j)) := by
      intro hs
      rcases hdir with ⟨_,h⟩ | ⟨_,h⟩
      · exact not_le_of_gt h hs.1
      · exact not_le_of_gt h hs.2
    obtain ⟨hf₀,hf₁⟩ := hSupp _ _ hmiss
    have hStep (z : ℝ) (hz : z ∈ Icc (lo (e j)) (hi (e j))) :
        (if (x (e i)).val ≤ z then (1 : ℝ) else 0) = flowRankShift equalFlowRank (e i) (e j) := by
      rw [hrank]
      rcases hdir with ⟨hij,h⟩ | ⟨hji,h⟩
      · rw [ite_eq_left hij,ite_eq_left (h.le.trans hz.1)]
      · rw [ite_eq_right (not_lt_of_gt hji),ite_eq_right (not_le_of_gt (hz.2.trans_lt h))]
    cases hI : e i <;> cases hJ' : e j
    · simpa only [N,Matrix.submatrix_apply,L₀,Matrix.of_apply,hI,hJ'] using hf₀
    · rename_i i' j'
      simp only [N,Matrix.submatrix_apply,L₀,Matrix.of_apply,hI,hJ']
      change (∫ z in Icc l r, f (.inr j') z * (mhat z *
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
    have hd (i : Fin (2*n)) : N i i = f (e i) (x (e i)).val := by
      cases hI : e i <;> simp only [N,Matrix.submatrix_apply,L₀,Matrix.of_apply,hI]
    simp_rw [hd]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  have hMat : Tendsto A atTop (𝓝 L₀) := tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => hEntry i j
  have h : Tendsto (fun m => (A m).det) atTop (𝓝 L₀.det) :=
    (continuous_id.matrix_det.tendsto L₀).comp hMat
  rw [hD] at h
  apply h.congr'
  exact Eventually.of_forall fun m =>
    (absorbingLeftProductBlockTest_eq_det X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd' hJ (NNReal.coe_pos.mpr (hPos m)) rank (fun i => (ξ m i).val)
      (fun i => mem_insert_of_mem wall (ξ m i).property) f (fun j => (hf j).continuousOn)).symm


end InterlacingDiffusions.Stochastic.ScalarStartLaw
