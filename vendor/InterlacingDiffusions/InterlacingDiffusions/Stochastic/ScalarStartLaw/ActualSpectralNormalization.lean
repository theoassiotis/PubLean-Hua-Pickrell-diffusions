module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualDualSpectralDeterminant
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinks

/-! The source spectral fibre normalizer and invariance of the primal
Doob kernel under the harmless scaling of its first eigenfunction. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory ContDiff BigOperators
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The primal Doob weight from equation (41) on the physical chamber. -/
def actualPrimalSpectralWeight {n : ℕ} {I : Set ℝ}
    (φ : Fin n → ℝ → ℝ) (x : interiorStrictChamber I n) : ℝ≥0∞ :=
  ENNReal.ofReal (spectralDeterminant φ x.val)

theorem measurable_actualPrimalSpectralWeight {n : ℕ} {I : Set ℝ}
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ j, ContinuousOn (φ j) I) :
    Measurable (actualPrimalSpectralWeight (I := I) φ) := by
  apply Measurable.ennreal_ofReal
  change Measurable (fun x : interiorStrictChamber I n =>
    (Matrix.of (fun i j : Fin n => φ i (x.val j))).det)
  simp only [Matrix.det_apply',Matrix.of_apply]
  refine Finset.measurable_fun_sum _ fun σ _ => measurable_const.mul ?_
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  exact (continuousOn_iff_continuous_domRestrict.mp (hφ (σ i))).measurable.comp
    (((measurable_pi_apply i).comp measurable_subtype_coe).codRestrict
      (fun x : interiorStrictChamber I n => x.property.2 i))

variable {a b : ℝ → ℝ} {I : Set ℝ} {c k : ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hc : c ∈ I) (hk : 0 < k) {n : ℕ}
  (φ : Fin (n+1) → ℝ → ℝ) (hφ : ∀ j, ContDiffOn ℝ n (φ j) I)
  (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)

local notation "hhat" => (actualDualSpectralWeight (I := I) a b c k φ)
local notation "H" => (gtFibreNormalizer R c k hhat)

include R hk hφ hECT hd hFirst in
/-- The dual determinant (42) is an admissible positive finite Doob
weight on the actual strict dual chamber. -/
theorem actualDualSpectralWeight_pos_finite (x : interiorStrictChamber I n) :
    0 < hhat x ∧ hhat x < ⊤ := by
  exact ⟨ENNReal.ofReal_pos.mpr (hECT.spectralScaleFlux_det_pos R hk hφ hd hFirst
    x.property.2 x.property.1),ENNReal.ofReal_lt_top⟩

include R hk hφ hECT hd hFirst in
/-- Any measurable extension of the dual weight has the same literal
fibre integral. The strict physical part of that fibre has full measure. -/
theorem lintegral_spectralDualWeight_fibre_eq
    (gbar : (Fin n → ℝ) → ℝ≥0∞)
    (hbar : ∀ y : interiorStrictChamber I n, gbar y.val = hhat y)
    (x : interiorStrictChamber I (n+1)) :
    (∫⁻ y in fibre x.val, ENNReal.ofReal (∏ i, scalarScaleDensity a b c k (y i)) * gbar y) =
      ENNReal.ofReal (spectralDeterminant φ x.val / d) := by
  calc
    _ = weightedNormalizer (fun y => ENNReal.ofReal (scalarScaleDensity a b c k y))
          (fun y => ENNReal.ofReal (spectralDeterminant
            (fun j : Fin n => scalarScaleFlux a b c k (φ j.succ)) y)) x.val := by
      unfold weightedNormalizer
      apply lintegral_congr_ae
      filter_upwards [ae_mem_strictFibre_restrict_volume x.val] with y hy
      have hF := strictFibre_subset_fibre x.val hy
      let Y : interiorStrictChamber I n := ⟨y,strictMono_of_mem_strictFibre x.property.1.monotone hy,
        fun j => R.ordConnected.out (x.property.2 j.castSucc) (x.property.2 j.succ) ⟨hF.1 j,hF.2 j⟩⟩
      change _ * gbar Y.val = _ * hhat Y
      rw [hbar, ENNReal.ofReal_prod_of_nonneg (fun j _ => (scalarScaleDensity_pos a b c hk (y j)).le)]
    _ = _ := weightedNormalizer_spectralScaleFlux_eq R hk hφ hECT hd hFirst x.property.2 x.property.1

include hc hk hφ hECT hd hFirst in
/-- The physical initial-link normalizer is exactly `h_n/d`, where `d`
is the value of the positive constant first eigenfunction. -/
theorem gtFibreNormalizer_actualSpectralWeight_eq (x : interiorStrictChamber I (n+1)) :
    H x = ENNReal.ofReal (spectralDeterminant φ x.val / d) := by
  have hDiff (j : Fin n) : ContDiffOn ℝ 1 (φ j.succ) I := by
    have hle : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    exact (hφ j.succ).of_le hle
  have hm := measurable_actualDualSpectralWeight R hc hk φ hDiff
  obtain ⟨gbar,_,hbar,he,_⟩ := gtFibreNormalizer_and_lowerLink_eq_density R c k hc hk hhat hm
  rw [he]
  exact lintegral_spectralDualWeight_fibre_eq R hk φ hφ hECT hd hFirst gbar hbar x

include hc hk hφ hECT hd hFirst in
/-- The source finite-positive hypothesis holds for the actual physical
normalizer at every strict interior upper start. -/
theorem gtFibreNormalizer_actualSpectralWeight_pos_finite (x : interiorStrictChamber I (n+1)) :
    0 < H x ∧ H x < ⊤ := by
  rw [gtFibreNormalizer_actualSpectralWeight_eq R hc hk φ hφ hECT hd hFirst]
  exact ⟨ENNReal.ofReal_pos.mpr (div_pos (hECT.spectralDeterminant_pos R.isOpen R.ordConnected
    hφ x.property.2 x.property.1) hd),ENNReal.ofReal_lt_top⟩

include R hφ hECT hd in
/-- The arbitrary positive scaling factor in the spectral fibre weight
cancels in the Doob transform of the actual upper transition. -/
theorem hTransform_eq_of_spectral_normalizer
    (κ : Kernel (interiorStrictChamber I (n+1)) (interiorStrictChamber I (n+1)))
    [IsSFiniteKernel κ] (t : ℝ≥0) (rate : ℝ) (H₁ : interiorStrictChamber I (n+1) → ℝ≥0∞)
    (hEq : ∀ x, H₁ x = ENNReal.ofReal (spectralDeterminant φ x.val / d)) :
    hTransform κ (fellerDoobEigenvalue rate t) H₁ =
      hTransform κ (fellerDoobEigenvalue rate t) (actualPrimalSpectralWeight φ) := by
  have hH₁ : Measurable H₁ := by
    rw [show H₁ = (fun x => ENNReal.ofReal (spectralDeterminant φ x.val / d)) from funext hEq]
    apply Measurable.ennreal_ofReal
    have hm := measurable_actualPrimalSpectralWeight (I := I) φ (fun j => (hφ j).continuousOn)
    have hp (x : interiorStrictChamber I (n+1)) :=
      hECT.spectralDeterminant_pos R.isOpen R.ordConnected hφ x.property.2 x.property.1
    have hReal : (fun x : interiorStrictChamber I (n+1) => spectralDeterminant φ x.val) =
        fun x => (actualPrimalSpectralWeight φ x).toReal := by
      funext x
      exact (ENNReal.toReal_ofReal (hp x).le).symm
    have hm' := hm.ennreal_toReal
    rw [← hReal] at hm'
    exact hm'.div_const _
  apply Kernel.ext
  intro x
  have hm := measurable_actualPrimalSpectralWeight φ (fun j => (hφ j).continuousOn)
  unfold hTransform weightedKernel
  rw [Kernel.withDensity_apply κ (measurable_weight hH₁ hH₁ _),
    Kernel.withDensity_apply κ (measurable_weight hm hm _),fellerDoobEigenvalue_inv]
  congr 1
  funext y
  have hp := hECT.spectralDeterminant_pos R.isOpen R.ordConnected hφ x.property.2 x.property.1
  rw [hEq x,hEq y,actualPrimalSpectralWeight,actualPrimalSpectralWeight,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_div_of_pos (div_pos hp hd),← ENNReal.ofReal_div_of_pos hp]
  congr 1
  field_simp [hd.ne',hp.ne']


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {E : ScalarInteriorExhaustion I c} (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hφ hECT hd hFirst in
/-- Dividing all values of the primal determinant by the same positive
constant leaves the actual Doob transition unchanged. -/
theorem actualFellerKMDoobKernel_spectral_normalizer_eq (t : ℝ≥0) (rate : ℝ) :
    actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) H =
      actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t)
        (actualPrimalSpectralWeight φ) := by
  let : IsFiniteKernel (actualFellerKMKernel (n := n+1) F R hNull hc hk t) :=
    actualFellerKMKernel_isFinite F R hNull hc hk t
  exact hTransform_eq_of_spectral_normalizer R φ hφ hECT hd
    (actualFellerKMKernel F R hNull hc hk t) t rate H
    (gtFibreNormalizer_actualSpectralWeight_eq R hc hk φ hφ hECT hd hFirst)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
