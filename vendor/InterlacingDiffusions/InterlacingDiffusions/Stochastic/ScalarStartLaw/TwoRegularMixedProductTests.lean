module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedTerminalPrimitive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedScalarInitialTests
public import InterlacingDiffusions.Analysis.BlockProductTests
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Product test integration and uniform bounds for the actual finite mixed block. -/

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

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "M₀" => finiteMixedBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "C₀" => C
local notation "A₀" => fun (t x z : ℝ) => pX t.toNNReal x z
local notation "D₀" => fun (t x z : ℝ) => pY t.toNNReal x z

/-- One actual block entry, displayed as a function of its own terminal coordinate. -/
def finiteMixedBlockEntry (rank : Matrix (Fin nx) (Fin ny) ℝ) (i j : ι) (t x z : ℝ) : ℝ :=
  match i,j with
  | .inl _,.inl _ => A₀ t x z
  | .inl i,.inr j => ss z * (Q t x z-rank i j)
  | .inr _,.inl _ => C₀ t x z
  | .inr _,.inr _ => D₀ t x z

local notation "entry" => finiteMixedBlockEntry X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

theorem finiteMixedBlockCDF_mem_unitInterval (t : ℝ) (x : ℝ) {z : ℝ} (hz : z ∈ I) :
    Q t x z ∈ Icc (0 : ℝ) 1 := by
  have hk : (κ t.toNNReal x) (Ioc z u) ≤ 1 :=
    (measure_mono (subset_univ (Ioc z u))).trans
      (X.realStartKernel_mass_le_one hNull R Dᵤ L hb hρ hNoise (x,t.toNNReal))
  have hlow : (κ t.toNNReal x).real (Ioc z u) ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hk).trans_eq ENNReal.toReal_one
  rw [finiteMixedBlockCDF,dite_eq_left hz,OneWallLifetimeKernelFamily.actualFiniteMixedFullCDF]
  change 1 - (κ t.toNNReal x).real (Ioc z u) ∈ Icc (0 : ℝ) 1
  exact ⟨sub_nonneg.mpr hlow, sub_le_self _ measureReal_nonneg⟩

include X₀ in
theorem finiteMixedBlockEntry_continuousOn_terminal
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (i j : ι) {t x : ℝ} (ht : 0 < t) (hx : x ∈ J) :
    ContinuousOn (entry rank i j t x) I := by
  let e (y : ℝ) : ℝ × ℝ × ℝ := (t,x,y)
  have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hM : MapsTo e I (Pos ×ˢ (J ×ˢ J)) := fun _ hz => ⟨ht,hx,Ioo_subset_Icc_self hz⟩
  have hX : ContinuousOn (A₀ t x) I :=
    ((X.actualFiniteMixedDensity_continuousOn_time_start_terminal
      X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise).comp he.continuousOn hM).congr (fun _ _ => rfl)
  have hY : ContinuousOn (D₀ t x) I :=
    ((Y.actualFiniteMixedDensity_continuousOn_time_start_terminal
      Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise).comp he.continuousOn hM).congr (fun _ _ => rfl)
  have hC : ContinuousOn (C₀ t x) I :=
    ((X.actualFiniteMixedCEntry_value_space_continuousOn X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise).1.comp
      he.continuousOn hM).congr (fun _ _ => rfl)
  have hQ : ContinuousOn (Q t x) I := by
    intro z hz
    have h := (finiteMixedBlockCDF_terminal_hasDerivAt X hlu Dᵤ hNull R L hb hρ hNoise X₀
      (Real.toNNReal_pos.mpr ht) hx ⟨z,hz⟩).continuousAt.continuousWithinAt (s := I)
    simpa only [Real.coe_toNNReal t ht.le] using h
  have hs : ContinuousOn ss I :=
    R.scaleDensity_continuousOn (show mid ∈ I from ⟨by linarith,by linarith⟩) 1
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hX
    | inr j => exact (hs.mul (hQ.sub (continuousOn_const (c := rank i j)))).congr (fun _ _ => rfl)
  | inr i =>
    cases j with
    | inl j => exact hC
    | inr j => exact hY

include F X₀ in
/-- Testing C against a compact smooth column integrates the normalized
dual row against the negative derivative of the test. -/
theorem finiteMixedBlockC_setIntegral_eq
    {r s t x : ℝ} (hrs : r ≤ s) (hJ : Icc r s ⊆ I) (ht : 0 < t) (hx : x ∈ J)
    (f f' : ℝ → ℝ) (hf : ∀ z ∈ Icc r s, HasDerivAt f (f' z) z)
    (hf' : ContinuousOn f' (Icc r s)) (hr : f r = 0) (hs : f s = 0) :
    (∫ z in Icc r s, f z * C₀ t x z) =
      -(∫ z in Icc r s, (f' z / ss z) * D₀ t x z) := by
  have hder (z : ℝ) (hz : z ∈ Icc r s) :
      HasDerivAt (fun w => D₀ t x w / ss w) (C₀ t x z) z := by
    have h := F.finiteMixedC_hasDerivAt_terminal_primitive X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
      hρ hNoise X₀ (Real.toNNReal_pos.mpr ht) hx ⟨z,hJ hz⟩
    simpa only [Real.coe_toNNReal t ht.le] using h
  have hCont : ContinuousOn (C₀ t x) (Icc r s) :=
    (finiteMixedBlockEntry_continuousOn_terminal X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
      hρ hNoise X₀ (0 : Matrix (Fin 1) (Fin 1) ℝ) (.inr 0) (.inl 0) ht hx).mono hJ
  rw [setIntegral_mul_terminalDeriv_eq_neg hrs f f' (fun z => D₀ t x z/ss z)
    (C₀ t x) hf hder hf' hCont hr hs]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by dsimp only [Pi.div_apply]; ring

include X₀ in
/-- Testing the full actual determinant by a product gives a determinant
of tested scalar columns. -/
theorem finiteMixedProductBlockTest_eq_det
    {r s t : ℝ} (hJ : Icc r s ⊆ I) (ht : 0 < t)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ J) (f : ι → ℝ → ℝ) (hf : ∀ j, ContinuousOn (f j) (Icc r s)) :
    Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc r s))) rank
      (fun z => ∏ j, f j (z j)) t w =
        (Matrix.of fun i j => ∫ z in Icc r s, f j z * entry rank i j t (w i) z).det := by
  unfold finiteMixedProductBlockTest
  have hMat (z : ι → ℝ) : M₀ rank t w z = (Matrix.of fun i j => entry rank i j t (w i) (z j)) := by
    funext i j
    cases i <;> cases j <;> rfl
  simp_rw [hMat]
  apply integral_productTest_det_columns_pi (fun _ => volume.restrict (Icc r s)) f
    (fun i j z => entry rank i j t (w i) z)
  intro i j
  have h := finiteMixedBlockEntry_continuousOn_terminal X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
    hρ hNoise X₀ rank i j ht (hw i)
  exact ((hf j).mul (h.mono hJ)).integrableOn_compact isCompact_Icc

include F X₀ in
/-- Smooth product tests have one bound over the full closed physical
start chart and every strictly positive time. -/
theorem exists_finiteMixedProductBlockTest_uniform_bound
    {r s : ℝ} (hrs : r ≤ s) (hJ : Icc r s ⊆ I)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f f' : ι → ℝ → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (Icc r s))
    (hfD : ∀ j z, z ∈ Icc r s → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, ContinuousOn (f' j) (Icc r s))
    (hr : ∀ j, f j r = 0) (hs : ∀ j, f j s = 0) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t > (0 : ℝ), ∀ w : ι → ℝ, (∀ i, w i ∈ J) →
      ‖Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc r s))) rank
        (fun z => ∏ j, f j (z j)) t w‖ ≤ N := by
  have hmC : ContinuousOn ss (Icc r s) :=
    (R.scaleDensity_continuousOn (show mid ∈ I from ⟨by linarith,by linarith⟩) 1).mono hJ
  have hM (i j : ι) : ∃ M : ℝ, ∀ t > (0 : ℝ), ∀ x ∈ J,
      ‖∫ z in Icc r s, f j z * entry rank i j t x z‖ ≤ M := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf (.inl j))
        refine ⟨max M 0,fun t ht x hx => ?_⟩
        have hD := X.finiteMixedDensity_absMass_le_one X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
          (Real.toNNReal_pos.mpr ht) hx hJ
        have h := norm_setIntegral_mul_le_mul_absMass (M := max M 0)
          (f (.inl j)) (A₀ t x) (fun z hz => (hM z hz).trans (le_max_left _ _)) hD.1
        exact h.trans (by simpa using mul_le_mul_of_nonneg_left hD.2 (le_max_right M 0))
      | inr j =>
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hf (.inr j)).mul hmC)
        let B := max M 0 * (1 + ‖rank i j‖)
        refine ⟨∫ _ in Icc r s, B,fun t ht x hx => ?_⟩
        apply norm_integral_le_of_norm_le (integrable_const B)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        change ‖f (.inr j) z * (ss z * (Q t x z-rank i j))‖ ≤ B
        have hCDF := finiteMixedBlockCDF_mem_unitInterval X Dᵤ hNull R L hb hρ hNoise t x (hJ hz)
        have hNorm : ‖Q t x z‖ ≤ 1 := by
          simpa only [Real.norm_eq_abs,abs_of_nonneg hCDF.1] using hCDF.2
        rw [← mul_assoc,norm_mul]
        exact mul_le_mul ((hM z hz).trans (le_max_left _ _))
          ((norm_sub_le _ _).trans (add_le_add hNorm le_rfl)) (norm_nonneg _) (le_max_right _ _)
    | inr i =>
      cases j with
      | inl j =>
        have hC : ContinuousOn (fun z => f' (.inl j) z / ss z) (Icc r s) :=
          (hfC _).div hmC (fun z _ => (scalarScaleDensity_pos a b mid one_pos z).ne')
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
        refine ⟨max M 0,fun t ht x hx => ?_⟩
        change ‖∫ z in Icc r s, f (.inl j) z * C₀ t x z‖ ≤ _
        rw [finiteMixedBlockC_setIntegral_eq F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
          hρ hNoise X₀ hrs hJ ht hx _ _ (hfD _) (hfC _) (hr _) (hs _),norm_neg]
        have hD := Y.finiteMixedDensity_absMass_le_one Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
          (Real.toNNReal_pos.mpr ht) hx hJ
        have h := norm_setIntegral_mul_le_mul_absMass (M := max M 0)
          (fun z => f' (.inl j) z / ss z) (D₀ t x) (fun z hz => (hM z hz).trans (le_max_left _ _)) hD.1
        exact h.trans (by simpa using mul_le_mul_of_nonneg_left hD.2 (le_max_right M 0))
      | inr j =>
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf (.inr j))
        refine ⟨max M 0,fun t ht x hx => ?_⟩
        have hD := Y.finiteMixedDensity_absMass_le_one Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
          (Real.toNNReal_pos.mpr ht) hx hJ
        have h := norm_setIntegral_mul_le_mul_absMass (M := max M 0)
          (f (.inr j)) (D₀ t x) (fun z hz => (hM z hz).trans (le_max_left _ _)) hD.1
        exact h.trans (by simpa using mul_le_mul_of_nonneg_left hD.2 (le_max_right M 0))
  choose M hM using hM
  let K := Finset.univ.sup (fun ij : ι × ι => (M ij.1 ij.2).toNNReal)
  obtain ⟨N,hN,hbound⟩ := exists_det_norm_bound_of_entry_norm_le ι (K : ℝ)
  refine ⟨N,hN,fun t ht w hw => ?_⟩
  rw [finiteMixedProductBlockTest_eq_det X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
    hρ hNoise X₀ hJ ht rank w hw f hf]
  apply hbound
  intro i j
  exact ((hM i j t ht (w i) (hw i)).trans (Real.le_coe_toNNReal _)).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun ij : ι × ι => (M ij.1 ij.2).toNNReal)
      (Finset.mem_univ (i,j))))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
