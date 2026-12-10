module

/- Finite Hermitian Weyl integration identities.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import HuaPickrell.DysonReuse.SourceWeylInduction
public import HuaPickrell.DysonReuse.ExponentialBox

/-! Completion of the diagonal-source entry-volume Weyl formula.
The scalar exponential box integral is checked; no angular, spectral-law,
or matrix-to-Dyson identity is an input to this theorem. -/

@[expose] public section
open Set MeasureTheory CauchyMoments InterlacingDiffusions
open scoped ENNReal BigOperators
namespace HuaPickrell.DysonReuse
noncomputable section

theorem denseWegnerExponentialBoxInput_proved : denseWegnerExponentialBoxInput := by
  intro n b hb lam hlam
  simpa only [denseSourceScalarTilt] using lintegral_exponential_det_box b hb lam hlam

/-- Exact ordered entry-volume Weyl formula for a strict real diagonal
source and an arbitrary nonnegative measurable Hermitian class function. -/
theorem lintegral_denseSourceTilt_eq_ordered_spectral (N : ℕ)
    (b : Fin N → ℝ) (hb : StrictMono b)
    (F : HermitianMatrix N → ℝ≥0∞) (hF : Measurable F) (hclass : HermitianClassFunction F) :
    (∫⁻ H, denseSourceTilt b H*F H ∂hermitianEntryMeasure N) =
      ENNReal.ofReal (denseSourceWeylConstant N)*
        ∫⁻ x : Fin N → ℝ in ascendingChamber N,
          denseSourceWeylWeight b x*F (hermitianDiagonal x) :=
  lintegral_denseSourceTilt_eq_ordered_spectral_of_box denseWegnerExponentialBoxInput_proved
    N b hb F hF hclass

/-- The same exact formula with its literal Gaussian angular normalization
and determinant quotient displayed, including dimension zero. -/
theorem lintegral_hermitianEntryMeasure_external_source (N : ℕ)
    (b : Fin N → ℝ) (hb : StrictMono b)
    (F : HermitianMatrix N → ℝ≥0∞) (hF : Measurable F) (hclass : HermitianClassFunction F) :
    (∫⁻ H, ENNReal.ofReal (Real.exp (∑ i,b i*((H : Matrix (Fin N) (Fin N) ℂ) i i).re))*F H
      ∂hermitianEntryMeasure N) =
      ENNReal.ofReal (Real.pi^(N*(N-1)/2))*
        ∫⁻ x : Fin N → ℝ in ascendingChamber N,
          ENNReal.ofReal (eigenvalueVandermonde x*exponentialDet b x/eigenvalueVandermonde b)*
            F (hermitianDiagonal x) := by
  simpa only [denseSourceTilt,denseSourceWeylWeight,denseSourceWeylConstant_eq] using
    lintegral_denseSourceTilt_eq_ordered_spectral N b hb F hF hclass

end
end HuaPickrell.DysonReuse
