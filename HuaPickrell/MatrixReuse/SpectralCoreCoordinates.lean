module


public import HuaPickrell.MatrixReuse.SpectralMatrixCoefficients

@[expose] public section

/-! Core Coordinates for Hermitian matrix diffusions.
The Hermitian carrier is CauchyMoments.HermitianMatrix.
 -/


noncomputable section

/-! Real coordinate equivalence for the Hermitian matrix state, extracted from Lemma 3.2
of arXiv:2408.00717v2. The scalar integrals in a real basis are the
localized Itô integrals of the common Brownian space. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace HuaPickrell.MatrixReuse.Finite


abbrev MatrixCoordinate (N : ℕ) := Fin (Module.finrank ℝ (Hermitian N))

abbrev MatrixCoordinates (N : ℕ) := MatrixCoordinate N → ℝ

noncomputable def matrixCoordinates (N : ℕ) : Hermitian N ≃L[ℝ] MatrixCoordinates N :=
  (Module.finBasis ℝ (Hermitian N)).equivFun.toContinuousLinearEquiv


end HuaPickrell.MatrixReuse.Finite
