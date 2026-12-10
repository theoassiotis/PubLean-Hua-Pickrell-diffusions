module

/- Finite GUE spectral law.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import HuaPickrell.DysonReuse.SpectralGaussianLaw
public import HuaPickrell.DysonReuse.SourceWeylGaussian

/-! Identification of the actual diagonal-source GUE spectrum with the
positive-time finite Dyson transition, using the checked entry density. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal

namespace HuaPickrell.DysonReuse

/-- The spectral image of the literal time-scaled Gaussian entry law is
the finite Dyson transition, including the empty chamber. -/
theorem denseGUEEntryLaw_spectralImage {n : ℕ} (x : StrictY n) {t : ℝ} (ht : 0 < t) :
    (denseGUEEntryLaw n x.val t).map denseWegnerAscendingSpectrumSubtype =
      (gaussianDyson n t.toNNReal x).map strictChamberTuple := by
  have ht0 : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  apply denseWegnerSpectralImage_eq_gaussianDyson_of_source_density ht0 x
    (denseGUEEntryLaw n x.val t) (ENNReal.ofReal (denseSourceGaussianConstant n x.val t))
    ENNReal.ofReal_ne_top
  simpa only [Real.coe_toNNReal _ ht.le, denseWegnerGaussianRadial] using
    denseGUEEntryLaw_eq_withDensity_source n x.val ht

end HuaPickrell.DysonReuse
