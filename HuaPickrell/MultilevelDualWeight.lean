module

public import HuaPickrell.ScalarGaugeConsequences
import Mathlib.Tactic

/-! The all-time killed dual eigenrelation for the lower row in (15). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open InterlacingDiffusions

namespace HuaPickrell.Multilevel

def lowerWeight (s : ℂ) (n : ℕ) (x : Interior n) : ℝ≥0∞ :=
  ENNReal.ofReal (dualVandermondeWeight s (Interior.toChamber x))

theorem lowerWeight_pos_finite (s : ℂ) (n : ℕ) (x : Interior n) :
    0 < lowerWeight s n x ∧ lowerWeight s n x < ∞ := by
  exact ⟨ENNReal.ofReal_pos.mpr (mul_pos (vandermonde_pos_of_strictMono x.property)
    (dualParticleWeight_pos s (Interior.toChamber x))), ENNReal.ofReal_lt_top⟩

theorem lowerWeight_measurable (s : ℂ) (n : ℕ) : Measurable (lowerWeight s n) := by
  have hscalar : Continuous (dualEigenfunction s n) := by
    rw [show dualEigenfunction s n = speed s n from funext (dualEigenfunction_eq_speed s n)]
    exact continuous_speed s n
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  have hdelta : Continuous (fun x : Interior n => HuaPickrell.vandermonde x.val) :=
    (continuous_vandermonde n).comp continuous_subtype_val
  exact hdelta.mul (continuous_finsetProd _ fun i _ => hscalar.comp
    ((continuous_apply i).comp continuous_subtype_val))

theorem dual_density_weight (s : ℂ) (n : ℕ) {t : Time} (ht : 0 < t)
    (x y : Interior n) :
    determinantKernel (ScalarGauge.dualDensity s (n + 1) t) x.val y.val *
      dualVandermondeWeight s (Interior.toChamber y) =
    (Real.exp ((n : ℝ) * dualEigenvalue s n * (t : ℝ)) *
      dualParticleWeight s (Interior.toChamber x)) *
      (determinantKernel (ScalarGauge.primalDensity s n t) x.val y.val *
        HuaPickrell.vandermonde y.val) := by
  have h := karlinMcGregor_of_scalarDoob (ScalarGauge.primalDensity_scalarDoob s n) ht
    (Interior.toChamber x) (Interior.toChamber y)
  change determinantKernel (ScalarGauge.primalDensity s n t) x.val y.val =
    Real.exp (-(n : ℝ) * dualEigenvalue s n * (t : ℝ)) *
      (dualParticleWeight s (Interior.toChamber y) / dualParticleWeight s (Interior.toChamber x)) *
      determinantKernel (ScalarGauge.dualDensity s (n + 1) t) x.val y.val at h
  unfold dualVandermondeWeight
  rw [h, show -(n : ℝ) * dualEigenvalue s n * (t : ℝ) =
    -((n : ℝ) * dualEigenvalue s n * (t : ℝ)) by ring, Real.exp_neg]
  change _ * (HuaPickrell.vandermonde y.val * _) = _
  field_simp [(dualParticleWeight_pos s (Interior.toChamber x)).ne', Real.exp_ne_zero]

set_option maxHeartbeats 800000 in
/-- The rank-`n` lower Vandermonde times the reciprocal speed factors
has the upper rank eigenvalue for the actual killed dual determinant. -/
theorem lowerWeight_dualKM_eigen (s : ℂ) (n : ℕ) (t : Time) (x : Interior n) :
    (∫⁻ y, lowerWeight s n y ∂interiorKM (ScalarGauge.dualDensity s (n + 1)) n t x) =
      interiorEigenvalue s (n + 1) t * lowerWeight s n x := by
  by_cases hzero : t = 0
  · subst t
    simp only [interiorKM, ite_true, Kernel.lintegral_id' (lowerWeight_measurable s n),
      interiorEigenvalue, NNReal.coe_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  have ht := pos_of_ne_zero hzero
  let q := ScalarGauge.dualDensity s (n + 1)
  let D (y : Interior n) := determinantKernel (q t) x.val y.val
  let C := Real.exp ((n : ℝ) * dualEigenvalue s n * (t : ℝ)) *
    dualParticleWeight s (Interior.toChamber x)
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (dualParticleWeight_pos s _).le
  have hD : ∀ y, 0 ≤ D y :=
    ScalarGauge.karlinMcGregor_nonneg (ScalarGauge.dualSlope s (n + 1))
      (ScalarGauge.dualIntercept s) ht x
  have hmeas : Measurable (Function.uncurry fun x y : Interior n =>
      ENNReal.ofReal (determinantKernel (q t) x.val y.val)) := by
    apply measurable_interiorKMDensity
    exact ScalarGauge.continuous_density (ScalarGauge.dualSlope s (n + 1))
      (ScalarGauge.dualIntercept s) t
  obtain ⟨hint, hInt⟩ := interior_vandermonde_eigenintegral
    (ScalarGauge.primal_polynomial_moments s n) ht x
  let F (y : Interior n) := determinantKernel (ScalarGauge.primalDensity s n t) x.val y.val *
    HuaPickrell.vandermonde y.val
  have hF : 0 ≤ᵐ[InterlacingDiffusions.chamberVolume n] F := Eventually.of_forall fun y =>
    mul_nonneg (ScalarGauge.karlinMcGregor_nonneg (ScalarGauge.primalSlope s n)
      (ScalarGauge.primalIntercept s) ht x y) (vandermonde_pos_of_strictMono y.property).le
  simp only [interiorKM, hzero, ite_false, interiorKMPositive, densityKernel]
  rw [Kernel.lintegral_withDensity _ hmeas _ (lowerWeight_measurable s n)]
  simp only [Kernel.const_apply]
  calc
    _ = ∫⁻ y, ENNReal.ofReal C * ENNReal.ofReal (F y) ∂InterlacingDiffusions.chamberVolume n := by
      apply lintegral_congr
      intro y
      rw [lowerWeight, ← ENNReal.ofReal_mul (hD y), dual_density_weight s n ht x y,
        ENNReal.ofReal_mul hC]
    _ = ENNReal.ofReal (C * (Real.exp (eigenvalue s n * (t : ℝ)) * HuaPickrell.vandermonde x.val)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal hint hF,
        hInt, ENNReal.ofReal_mul hC]
    _ = _ := by
      rw [interiorEigenvalue, lowerWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [eigenvalue_succ, add_mul, Real.exp_add]
      unfold C dualVandermondeWeight
      change _ = _ * (HuaPickrell.vandermonde x.val * _)
      ring

end HuaPickrell.Multilevel
