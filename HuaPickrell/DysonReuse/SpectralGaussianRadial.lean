module

/- Radial density of the Hermitian Gaussian law.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import HuaPickrell.DysonReuse.SpectralMeasOrdered
public import CauchyMoments.HermitianSpectralFunctions

/-! The invariant Gaussian radial weight in the actual ordered eigenvalues. -/

@[expose] public section

open MeasureTheory CauchyMoments
open scoped ENNReal BigOperators

namespace HuaPickrell.DysonReuse

/-- The squared Hilbert–Schmidt size of an intrinsic Hermitian matrix,
expressed with the literal trace of its square. -/
theorem denseWegner_realTrace_square_eq_ascending_spectrum {n : ℕ} (H : HermitianMatrix n) :
    (Matrix.trace ((H : Matrix (Fin n) (Fin n) ℂ) *
      (H : Matrix (Fin n) (Fin n) ℂ))).re = ∑ i, denseWegnerAscendingSpectrum H i ^ 2 := by
  let M : Matrix (Fin n) (Fin n) ℂ := H
  have h := trace_real_cfc_of_isHermitian M H.isHermitian (fun r => r ^ 2)
  rw [cfc_pow_id M 2 H.isHermitian.isSelfAdjoint, pow_two] at h
  change (Matrix.trace (M * M)).re = _
  rw [h]
  simp only [Complex.re_sum, Complex.ofReal_re]
  symm
  exact Equiv.sum_comp (Tuple.sort H.isHermitian.eigenvalues)
    (fun i => H.isHermitian.eigenvalues i ^ 2)

/-- The invariant part of the Gaussian density, evaluated at an actual
Hermitian matrix. The source tilt is separate from this class function. -/
noncomputable def denseWegnerGaussianRadial {n : ℕ} (t : ℝ)
    (H : HermitianMatrix n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(Matrix.trace ((H : Matrix (Fin n) (Fin n) ℂ) *
    (H : Matrix (Fin n) (Fin n) ℂ))).re / (2 * t)))

theorem measurable_denseWegnerGaussianRadial {n : ℕ} (t : ℝ) :
    Measurable (@denseWegnerGaussianRadial n t) := by
  have h (H : HermitianMatrix n) : denseWegnerGaussianRadial t H =
      ENNReal.ofReal (Real.exp (-(∑ i, denseWegnerAscendingSpectrum H i ^ 2) / (2 * t))) := by
    rw [denseWegnerGaussianRadial, denseWegner_realTrace_square_eq_ascending_spectrum]
  change Measurable (fun H : HermitianMatrix n => denseWegnerGaussianRadial t H)
  simp_rw [h]
  refine (Real.continuous_exp.measurable.comp ?_).ennreal_ofReal
  exact (Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp (measurable_denseWegnerAscendingSpectrum n)).pow_const 2).neg.div_const _

theorem denseWegnerGaussianRadial_classFunction {n : ℕ} (t : ℝ) :
    HermitianClassFunction (@denseWegnerGaussianRadial n t) := by
  intro U H
  simp only [denseWegnerGaussianRadial, denseWegner_realTrace_square_eq_ascending_spectrum,
    denseWegnerAscendingSpectrum_classFunction n U H]

theorem denseWegnerGaussianRadial_diagonal {n : ℕ} (t : ℝ)
    (x : Fin n → ℝ) (hx : Monotone x) :
    denseWegnerGaussianRadial t (hermitianDiagonal x) =
      ENNReal.ofReal (∏ i, Real.exp (-(x i) ^ 2 / (2 * t))) := by
  rw [denseWegnerGaussianRadial, denseWegner_realTrace_square_eq_ascending_spectrum,
    denseWegnerAscendingSpectrum_diagonal_of_monotone x hx, ← Real.exp_sum]
  apply congrArg (ENNReal.ofReal ∘ Real.exp)
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

end HuaPickrell.DysonReuse
