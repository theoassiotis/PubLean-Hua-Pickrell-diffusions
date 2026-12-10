module


public import HuaPickrell.MatrixReuse.SpectralHermitianSimpleSpectrum
public import OrbitalBeta.Foundations.RowPolynomial

@[expose] public section

/-! Hua Pickrell Signed Row for Hermitian matrix diffusions.
The Hermitian carrier is CauchyMoments.HermitianMatrix.
 -/


noncomputable section

open OrbitalBeta.Draft
namespace HuaPickrell.MatrixReuse

/-- The actual decreasing spectrum, retaining every multiplicity. -/
noncomputable def huaPickrellMatrixRow {N : ℕ} (H : CauchyMoments.HermitianMatrix N) : Row N :=
  ⟨Finite.orderedHermitianEigenvalues H, Finite.antitone_orderedHermitianEigenvalues H⟩

theorem continuous_huaPickrellMatrixRow (N : ℕ) : Continuous (@huaPickrellMatrixRow N) :=
  Finite.continuous_orderedHermitianEigenvalues.subtype_mk _

theorem huaPickrellMatrixRow_diagonal {N : ℕ} (x : Row N) :
    huaPickrellMatrixRow (CauchyMoments.hermitianDiagonal x.val) = x :=
  Subtype.ext (Finite.orderedHermitianEigenvalues_diagonal x.val x.property)


end HuaPickrell.MatrixReuse
