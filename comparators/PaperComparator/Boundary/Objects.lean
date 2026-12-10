module

public import HuaPickrell.DysonGaussianKernels

@[expose] public section

open HuaPickrell HuaPickrell.OrbitalBoundary HuaPickrell.Dyson MeasureTheory

namespace HuaPickrellComparator.Boundary

/-- The equilibrium variance in the original physical clock. -/
noncomputable def equilibriumVariance (c : ℝ) : Time := ((2 * c)⁻¹).toNNReal

/-- The pure Gaussian boundary point, viewed as a probability law. -/
noncomputable def equilibriumBoundaryLaw (c : ℝ) : ProbabilityMeasure Boundary :=
  ⟨Measure.dirac (gaussianPoint (equilibriumVariance c)), inferInstance⟩

/-- The finite equilibrium is the spectrum of the pure Gaussian corner. -/
noncomputable def equilibriumRowLaw (k : ℕ) (q : Time) : ProbabilityMeasure (Chamber (k + 1)) :=
  ⟨(gaussianCorner k q : Measure (Hermitian (k + 1))).map orderedSpectrum, inferInstance⟩

end HuaPickrellComparator.Boundary
