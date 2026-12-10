module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedProductTests
public import InterlacingDiffusions.Kernel.StrictInitialOffDiagonal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSourceRankEquivalences
public import InterlacingDiffusions.Kernel.FlowBlockPositivity
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Order-separated smooth product tests have the actual time-zero
trace for the two regular mixed endpoint orientations in the equal row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)

local notation "mid" => (l+u)/2
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "pX" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "C" => X.actualFiniteMixedCEntry X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "Q" => finiteMixedBlockCDF X Dᵤ hNull R L hb hρ hNoise
local notation "κ" => X.realTimeKernel hNull R Dᵤ L hb hρ hNoise
local notation "ss" => scalarScaleDensity a b mid 1

variable {c : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c}
  (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (V : LifetimeScalarKernelFamily a A.dualDrift E hB ℱ hBa hind)
  {n : ℕ}

local notation "ι" => Fin n ⊕ Fin n
local notation "e" => equalFlowRankEquiv n
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "entry" => finiteMixedBlockEntry X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

include Y hlu Dₗ Y₀ RY DY LY hbY X₀ U in
private theorem finiteMixedCDF_test_tendsto_initial
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ n, 0 < τ n)
    {x : I} {ξ : ℕ → I} (hξ : Tendsto ξ atTop (𝓝 x))
    {r s : ℝ} (hJ : Icc r s ⊆ I) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc r s)) (shift : ℝ) :
    Tendsto (fun n => ∫ z in Icc r s, g z * (ss z * (Q (τ n : ℝ) (ξ n).val z-shift)))
      atTop (𝓝 (∫ z in Icc r s, g z * (ss z * ((if x.val ≤ z then 1 else 0)-shift)))) := by
  have hM : ContinuousOn (fun z => g z * ss z) (Icc r s) := hg.mul
    ((R.scaleDensity_continuousOn (show mid ∈ I from ⟨by linarith,by linarith⟩) 1).mono hJ)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  let f (n : ℕ) (z : ℝ) := g z * (ss z * (Q (τ n : ℝ) (ξ n).val z-shift))
  apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc r s))
    (fun _ => max M 0 * (1+‖shift‖))
  · intro n
    have hC := finiteMixedBlockEntry_continuousOn_terminal X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
      hρ hNoise X₀ (fun _ _ => shift : Matrix (Fin 1) (Fin 1) ℝ) (.inl 0) (.inr 0)
      (NNReal.coe_pos.mpr (hPos n)) (Ioo_subset_Icc_self (ξ n).property)
    exact ((hg.mul (hC.mono hJ)).aemeasurable measurableSet_Icc).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have hCDF := finiteMixedBlockCDF_mem_unitInterval X Dᵤ hNull R L hb hρ hNoise
      (τ n : ℝ) (ξ n).val (hJ hz)
    have hn : ‖Q (τ n : ℝ) (ξ n).val z‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hCDF.1] using hCDF.2
    rw [← mul_assoc,norm_mul]
    exact mul_le_mul ((hM z hz).trans (le_max_left _ _))
      ((norm_sub_le _ _).trans (add_le_add hn le_rfl)) (norm_nonneg _) (le_max_right _ _)
  · have hNot : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ x.val := by simp [ae_iff,measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hNot] with z hz hn
    have h := X.finiteMixedFullCDF_tendsto_initial_of_ne U hNull R Dᵤ L hb hρ hNoise hτ hξ ⟨z,hJ hz⟩ hn
    simpa only [finiteMixedBlockCDF,dite_eq_left (hJ hz),Real.toNNReal_coe] using
      ((h.sub_const shift).const_mul (ss z)).const_mul (g z)

include F U V in
/-- The weakly ordered interior start has its own product evaluation as
the strict ordered compact products' initial block action. -/
theorem tendsto_finiteMixedEqualProductBlockTest_initial
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ m, 0 < τ m)
    (x : ι → I) (ξ : ℕ → ι → I)
    (hξ : ∀ i, Tendsto (fun m => ξ m i) atTop (𝓝 (x i)))
    (hx : Monotone (fun i : Fin (2*n) => (x (e i)).val))
    {r s : ℝ} (hrs : r ≤ s) (hJ : Icc r s ⊆ I)
    (f f' : ι → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (hfD : ∀ j z, z ∈ Icc r s → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, Continuous (f' j))
    (lo hi : ι → ℝ)
    (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo r s)
    (hOrder : ∀ i j : Fin (2*n), i < j → hi (e i) < lo (e j))
    (hSupp : ∀ j z, z ∉ Icc (lo j) (hi j) → f j z = 0 ∧ f' j z = 0) :
    let rank : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      flowRankShift equalFlowRank (.inl i) (.inr j)
    Tendsto (fun m => Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc r s))) rank
      (fun z => ∏ j, f j (z j)) (τ m : ℝ) (fun i => (ξ m i).val))
      atTop (𝓝 (∏ j, f j (x j).val)) := by
  classical
  let rank : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    flowRankShift equalFlowRank (.inl i) (.inr j)
  let A (m : ℕ) : Matrix ι ι ℝ :=
    Matrix.of fun i j => ∫ z in Icc r s, f j z * entry rank i j (τ m : ℝ) (ξ m i).val z
  let L₀ : Matrix ι ι ℝ := Matrix.of fun i j =>
    match i,j with
    | .inl i,.inl j => f (.inl j) (x (.inl i)).val
    | .inl i,.inr j => ∫ z in Icc r s, f (.inr j) z * (ss z *
        ((if (x (.inl i)).val ≤ z then 1 else 0)-rank i j))
    | .inr i,.inl j => -(f' (.inl j) (x (.inr i)).val / ss (x (.inr i)).val)
    | .inr i,.inr j => f (.inr j) (x (.inr i)).val
  have hOffIcc (j : ι) (z : ℝ) (hz : z ∉ Icc r s) : f j z = 0 ∧ f' j z = 0 :=
    hSupp j z (fun hs => hz (Ioo_subset_Icc_self (hBox j hs)))
  have hZeroL (j : ι) : f j r = 0 := (hSupp j r (fun hs => (lt_irrefl r) (hBox j hs).1)).1
  have hZeroR (j : ι) : f j s = 0 := (hSupp j s (fun hs => (lt_irrefl s) (hBox j hs).2)).1
  have hEntry (i j : ι) : Tendsto (fun m => A m i j) atTop (𝓝 (L₀ i j)) := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simpa only [A,L₀,Matrix.of_apply,finiteMixedBlockEntry,Real.toNNReal_coe] using
          X.finiteMixedDensity_test_tendsto_initial X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise U
            hτ (Eventually.of_forall hPos) (hξ (.inl i)) hJ (f (.inl j)) (hf _)
            (fun z hz => (hOffIcc _ z hz).1)
      | inr j =>
        simpa only [A,L₀,Matrix.of_apply,finiteMixedBlockEntry] using
          finiteMixedCDF_test_tendsto_initial X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
            hρ hNoise X₀ U hτ hPos (hξ (.inl i)) hJ (f (.inr j)) (hf _).continuousOn (rank i j)
    | inr i =>
      cases j with
      | inl j =>
        let g (z : ℝ) := f' (.inl j) z / ss z
        have hg₀ (z : ℝ) (hz : z ∉ Icc r s) : g z = 0 := by
          simp [g,(hOffIcc _ z hz).2]
        have hg : Continuous g := by
          have hC : ContinuousOn g I := (hfC _).continuousOn.div
            (R.scaleDensity_continuousOn (show mid ∈ I from ⟨by linarith,by linarith⟩) 1)
            (fun z _ => (scalarScaleDensity_pos a b mid one_pos z).ne')
          apply continuous_iff_continuousAt.mpr
          intro z
          by_cases hz : z ∈ I
          · exact (hC z hz).continuousAt (isOpen_Ioo.mem_nhds hz)
          · have hOut : z ∈ (Icc r s)ᶜ := fun hz' => hz (hJ hz')
            have hconst : ContinuousAt (fun _ : ℝ => (0:ℝ)) z := continuousAt_const
            apply hconst.congr_of_eventuallyEq
            filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hOut] with z hz using hg₀ z hz
        have h := (Y.finiteMixedDensity_test_tendsto_initial Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise V
          hτ (Eventually.of_forall hPos) (hξ (.inr i)) hJ g hg hg₀).neg
        apply h.congr'
        exact Eventually.of_forall fun m => by
          change -(∫ z in Icc r s, g z * pY (τ m) (ξ m (.inr i)).val z) =
            ∫ z in Icc r s, f (.inl j) z * C (τ m : ℝ) (ξ m (.inr i)).val z
          rw [finiteMixedBlockC_setIntegral_eq F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
            hρ hNoise X₀ hrs hJ (NNReal.coe_pos.mpr (hPos m))
            (Ioo_subset_Icc_self (ξ m (.inr i)).property) _ _ (hfD _) (hfC _).continuousOn
            (hZeroL _) (hZeroR _)]
          simp only [g,Real.toNNReal_coe]
      | inr j =>
        simpa only [A,L₀,Matrix.of_apply,finiteMixedBlockEntry,Real.toNNReal_coe] using
          Y.finiteMixedDensity_test_tendsto_initial Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise V
            hτ (Eventually.of_forall hPos) (hξ (.inr i)) hJ (f (.inr j)) (hf _)
            (fun z hz => (hOffIcc _ z hz).1)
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
      change (∫ z in Icc r s, f (.inr j') z * (ss z *
        ((if (x (.inl i')).val ≤ z then 1 else 0)-rank i' j'))) = 0
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun z => by
        change f (.inr j') z * (ss z * ((if (x (.inl i')).val ≤ z then 1 else 0)-rank i' j')) = 0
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
    (finiteMixedProductBlockTest_eq_det X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
      hρ hNoise X₀ hJ (NNReal.coe_pos.mpr (hPos m)) rank (fun i => (ξ m i).val)
      (fun i => Ioo_subset_Icc_self (ξ m i).property) f (fun j => (hf j).continuousOn)).symm

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
