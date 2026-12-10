module

/- Gaussian angular-density calculation.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import InterlacingDiffusions.Analysis.BrownianEntranceConsistency
public import InterlacingDiffusions.Analysis.GaussianDeterminantPositive

/-! The exact chamber-density comparison for a diagonal external source.
The angular calculation can provide its density up to a scalar. Probability
normalization then identifies the actual finite Dyson transition. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace HuaPickrell.DysonReuse

noncomputable section

abbrev Time := ℝ≥0

/-- Chamber density with respect to the ordinary chamber Lebesgue measure. -/
def gaussianDysonChamberDensity {n : ℕ} (t : Time) (x y : StrictY n) : ℝ≥0∞ :=
  ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a t b) x.val y.val) *
    (chamberVandermonde n y / chamberVandermonde n x)

theorem measurable_gaussianDysonChamberDensity {n : ℕ} (t : Time) :
    Measurable (uncurry (@gaussianDysonChamberDensity n t)) :=
  ((measurable_gaussian_determinant n t).comp
    (measurable_subtype_coe.prodMap measurable_subtype_coe)).ennreal_ofReal.mul
    (((measurable_chamberVandermonde n).comp measurable_snd).div
      ((measurable_chamberVandermonde n).comp measurable_fst))

theorem measurable_gaussianDysonChamberDensity_comp {E : Type*} [MeasurableSpace E]
    {n : ℕ} (t : Time) {f g : E → StrictY n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun e => gaussianDysonChamberDensity t (f e) (g e)) := by
  change Measurable (uncurry (@gaussianDysonChamberDensity n t) ∘ fun e => (f e, g e))
  exact (measurable_gaussianDysonChamberDensity t).comp (hf.prodMk hg)

theorem gaussianDyson_apply_withDensity {n : ℕ} {t : Time} (ht : t ≠ 0) (x : StrictY n) :
    gaussianDyson n t x = (chamberVolume n).withDensity (gaussianDysonChamberDensity t x) := by
  rw [gaussianDyson_eq_densityKernel n ht]
  exact densityKernel_apply _ (measurable_gaussianDysonChamberDensity t) x


/-- The part of the diagonal-source spectral density that varies with
the terminal strictly ordered spectrum. -/
noncomputable def denseWegnerAngularWeight {n : ℕ} (t : Time) (x y : StrictY n) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ j, Real.exp (-(y.val j) ^ 2 / (2 * (t : ℝ)))) *
    ENNReal.ofReal (exponentialDet (fun i => x.val i / (t : ℝ)) y.val) *
    chamberVandermonde n y

noncomputable def denseWegnerAngularNormalizer {n : ℕ} (t : Time) (x : StrictY n) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ j, gaussianPDFReal (x.val j) t 0) / chamberVandermonde n x

theorem measurable_denseWegnerAngularWeight {n : ℕ} (t : Time) (x : StrictY n) :
    Measurable (denseWegnerAngularWeight t x) := by
  have hProd : Measurable (fun y : StrictY n => ∏ j, Real.exp (-(y.val j) ^ 2 / (2 * (t : ℝ)))) := by
    apply Finset.measurable_fun_prod
    intro i _
    have hi := (measurable_pi_apply i).comp (measurable_subtype_coe : Measurable (fun y : StrictY n => y.val))
    exact Real.continuous_exp.measurable.comp ((hi.pow_const 2).neg.div_const _)
  have hDet : Measurable (fun y : StrictY n => exponentialDet (fun i => x.val i / (t : ℝ)) y.val) := by
    have hCont : Continuous (fun y : Fin n → ℝ => exponentialDet (fun i => x.val i / (t : ℝ)) y) := by
      unfold exponentialDet
      apply Continuous.matrix_det
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun y : Fin n → ℝ => Real.exp ((x.val i / (t : ℝ)) * y j))
      fun_prop
    exact hCont.measurable.comp measurable_subtype_coe
  exact (hProd.ennreal_ofReal.mul hDet.ennreal_ofReal).mul (measurable_chamberVandermonde n)

theorem denseWegnerAngularNormalizer_pos_finite {n : ℕ} {t : Time} (ht : t ≠ 0) (x : StrictY n) :
    0 < denseWegnerAngularNormalizer t x ∧ denseWegnerAngularNormalizer t x < ⊤ := by
  have hPos : 0 < ∏ j, gaussianPDFReal (x.val j) t 0 :=
    Finset.prod_pos fun j _ => gaussianPDFReal_pos _ _ _ ht
  obtain ⟨hV, hV'⟩ := chamberVandermonde_pos_finite n x
  exact ⟨ENNReal.div_pos (ENNReal.ofReal_pos.mpr hPos).ne' hV'.ne,
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top hV.ne').lt_top⟩

theorem gaussianDysonChamberDensity_eq_angular_weight {n : ℕ} (t : Time) (x y : StrictY n) :
    gaussianDysonChamberDensity t x y = denseWegnerAngularNormalizer t x * denseWegnerAngularWeight t x y := by
  have hG : 0 ≤ ∏ i, gaussianPDFReal (x.val i) t 0 :=
    Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
  have hE : 0 ≤ ∏ j, Real.exp (-(y.val j) ^ 2 / (2 * (t : ℝ))) :=
    Finset.prod_nonneg fun j _ => (Real.exp_pos _).le
  unfold gaussianDysonChamberDensity denseWegnerAngularWeight denseWegnerAngularNormalizer
  rw [gaussian_determinant_factorization, ENNReal.ofReal_mul (mul_nonneg hG hE), ENNReal.ofReal_mul hG]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Matching an angular density up to its normalization suffices for
the actual positive-time Gaussian Dyson law. The spectral integration
identity supplying that density is a separate mathematical assertion. -/
theorem eq_gaussianDyson_of_angular_density {n : ℕ} {t : Time} (ht : t ≠ 0) (x : StrictY n)
    (μ : Measure (StrictY n)) [IsProbabilityMeasure μ] {c : ℝ≥0∞}
    (hμ : μ = (chamberVolume n).withDensity (fun y => c * denseWegnerAngularWeight t x y)) :
    μ = gaussianDyson n t x := by
  let w := denseWegnerAngularWeight t x
  let normalizer := denseWegnerAngularNormalizer t x
  let W := ∫⁻ y, w y ∂chamberVolume n
  have hw := measurable_denseWegnerAngularWeight t x
  have hNative : gaussianDyson n t x = (chamberVolume n).withDensity (fun y => normalizer * w y) := by
    rw [gaussianDyson_apply_withDensity ht]
    congr 1
    funext y
    exact gaussianDysonChamberDensity_eq_angular_weight t x y
  have hProb : IsProbabilityMeasure (gaussianDyson n t x) := by infer_instance
  have hMass : (gaussianDyson n t x) univ = 1 := hProb.measure_univ
  rw [hNative, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_const_mul _ hw] at hMass
  change normalizer * W = 1 at hMass
  have hMeasure : μ univ = 1 := measure_univ
  rw [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_const_mul _ hw] at hMeasure
  change c * W = 1 at hMeasure
  have hW₀ : W ≠ 0 := by
    intro h
    rw [h, mul_zero] at hMass
    exact zero_ne_one hMass
  have hW₁ : W ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (denseWegnerAngularNormalizer_pos_finite ht x).1.ne'] at hMass
    exact ENNReal.top_ne_one hMass
  have hc : c = normalizer := (ENNReal.mul_left_inj hW₀ hW₁).mp (hMeasure.trans hMass.symm)
  simp only [hNative, hμ, hc, w]

end
end HuaPickrell.DysonReuse
