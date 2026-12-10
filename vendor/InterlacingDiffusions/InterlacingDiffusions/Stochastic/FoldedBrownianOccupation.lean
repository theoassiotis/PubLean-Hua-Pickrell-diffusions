module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Integrable spatial speed weights give finite clock integrals along
folded Brownian paths, with no boundedness assumption on the weight.
The Gaussian estimate is integrated at the initial time using the
locally integrable singularity t⁻¹/². -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

private theorem lintegral_abs_comp_le_twice {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : ℝ, f |z|) ≤ 2 * ∫⁻ z : ℝ, f z := by
  have hNeg : (∫⁻ z : ℝ, f (-z)) = ∫⁻ z : ℝ, f z := by
    calc
      _ = ∫⁻ z, f z ∂(Measure.map (fun z : ℝ => -z) volume) :=
        (lintegral_map hf continuous_neg.measurable).symm
      _ = _ := by rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
  calc
    _ ≤ ∫⁻ z : ℝ, f z + f (-z) := by
      apply lintegral_mono
      intro z
      change f |z| ≤ f z + f (-z)
      by_cases h : 0 ≤ z
      · rw [abs_of_nonneg h]
        exact le_self_add
      · rw [abs_of_neg (lt_of_not_ge h)]
        exact le_add_self
    _ = _ := by rw [lintegral_add_left hf,hNeg,two_mul]

private theorem gaussianPDF_le_peak (μ : ℝ) (v : ℝ≥0) (z : ℝ) :
    gaussianPDF μ v z ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal]
  apply mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (mul_nonneg (by norm_num) v.coe_nonneg)

theorem lintegral_foldedGaussian_le_peak_mul
    (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : ℝ, f |z| ∂gaussianReal μ v) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (2 * ∫⁻ z : ℝ, f z) := by
  let C := ENNReal.ofReal (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hAbs : Measurable (fun z : ℝ => f |z|) := hf.comp continuous_abs.measurable
  rw [gaussianReal_of_var_ne_zero μ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF μ v) hAbs]
  calc
    _ ≤ ∫⁻ z : ℝ, C * f |z| :=
      lintegral_mono fun z => mul_le_mul_left (gaussianPDF_le_peak μ v z) _
    _ = C * ∫⁻ z : ℝ, f |z| := lintegral_const_mul C hAbs
    _ ≤ _ := mul_le_mul_right (lintegral_abs_comp_le_twice hf) _

private theorem lintegral_Gaussian_peak_lt_top (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ r in Ioc 0 T, ENNReal.ofReal (Real.sqrt (2 * Real.pi * r))⁻¹) < ⊤ := by
  have hi : IntervalIntegrable (fun r : ℝ => r ^ (-1 / 2 : ℝ)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi
  have hMul : IntegrableOn (fun r : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * r ^ (-1 / 2 : ℝ)) (Ioc 0 T) :=
    hi'.const_mul _
  have hEq (r : ℝ) (hr : r ∈ Ioc 0 T) :
      (Real.sqrt (2 * Real.pi))⁻¹ * r ^ (-1 / 2 : ℝ) = (Real.sqrt (2 * Real.pi * r))⁻¹ := by
    have he : r ^ (-1 / 2 : ℝ) = (Real.sqrt r)⁻¹ := by
      rw [Real.sqrt_eq_rpow,show (-1 / 2 : ℝ) = -(1 / 2) from by ring,Real.rpow_neg hr.1.le]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),mul_inv_rev, he, mul_comm]
  have hInt : IntegrableOn (fun r : ℝ => (Real.sqrt (2 * Real.pi * r))⁻¹) (Ioc 0 T) :=
    hMul.congr ((ae_restrict_mem measurableSet_Ioc).mono fun _ hz => hEq _ hz)
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hInt.2

/-- The actual clock integral of an integrable nonnegative speed weight
along the folded Brownian trajectory is finite almost surely. -/
theorem foldedBrownian_lintegral_lt_top_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : Measurable (uncurry B))
    (x T : ℝ) (hT : 0 ≤ T) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hf' : (∫⁻ z : ℝ, f z) < ⊤) :
    ∀ᵐ ω ∂P, (∫⁻ r in Ioc 0 T, f |x + B r.toNNReal ω|) < ⊤ := by
  let Y (ω : Ω) (r : ℝ) := f |x + B r.toNNReal ω|
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have hBM : Measurable (fun p : Ω × ℝ => B p.2.toNNReal p.1) :=
    hBm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hY : Measurable (uncurry Y) :=
    hf.comp (continuous_abs.measurable.comp (measurable_const.add hBM))
  refine ae_lt_top hY.lintegral_prod_right ?_
  apply ne_of_lt
  rw [lintegral_lintegral_swap (μ := P) (ν := ν) hY.aemeasurable]
  have hPeak : Measurable (fun r : ℝ => ENNReal.ofReal (Real.sqrt (2 * Real.pi * r))⁻¹) :=
    (continuous_const.mul continuous_id).sqrt.measurable.inv.ennreal_ofReal
  let K := (2 : ℝ≥0∞) * ∫⁻ z : ℝ, f z
  have hK : K < ⊤ := ENNReal.mul_lt_top (by norm_num) hf'
  have hBound : ∀ᵐ r ∂ν, (∫⁻ ω, Y ω r ∂P) ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi * r))⁻¹ * K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hR : 0 < r := hr.1
    have hv : r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hR).ne'
    have hLaw := gaussianReal_const_add (hB.hasLaw_eval r.toNNReal) x
    have hM : Measurable (fun z : ℝ => f |z|) := hf.comp continuous_abs.measurable
    have hEq : (∫⁻ ω, Y ω r ∂P) = ∫⁻ z : ℝ, f |z| ∂gaussianReal x r.toNNReal := by
      simpa only [Y,zero_add] using hLaw.lintegral_comp hM.aemeasurable
    rw [hEq]
    simpa only [K,Real.coe_toNNReal _ hR.le] using lintegral_foldedGaussian_le_peak_mul x hv hf
  refine (lintegral_mono_ae hBound).trans_lt ?_
  rw [lintegral_mul_const K hPeak]
  exact ENNReal.mul_lt_top (lintegral_Gaussian_peak_lt_top T hT) hK

end InterlacingDiffusions.Stochastic
