module


public import HuaPickrell.MatrixReuse.SpectralCoreCoordinates
public import HuaPickrell.MatrixReuse.SpectralMatrixEigenvalueGenerator

@[expose] public section

/-! Matrix Spectral Coordinates for Hermitian matrix diffusions.
The Hermitian carrier is CauchyMoments.HermitianMatrix.
 -/


noncomputable section

/-! Transfer the checked Hermitian spectral derivatives to the real
coordinates of the actual matrix solution. -/

open Filter Finset Set Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

namespace HuaPickrell.MatrixReuse.Finite

set_option backward.isDefEq.respectTransparency false

theorem portSpectralMatrixSpectralCoordinates_fderiv_comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (S : E →L[ℝ] F) (f : F → ℝ) (z : E)
    (hf : DifferentiableAt ℝ f (S z)) :
    fderiv ℝ (f ∘ S) z = (fderiv ℝ f (S z)).comp S :=
  (hf.hasFDerivAt.comp z S.hasFDerivAt).fderiv

theorem portSpectralMatrixSpectralCoordinates_hessian_comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (S : E →L[ℝ] F) (f : F → ℝ) (z v w : E)
    (hf : ContDiffAt ℝ 2 f (S z)) :
    fderiv ℝ (fderiv ℝ (f ∘ S)) z v w =
      fderiv ℝ (fderiv ℝ f) (S z) (S v) (S w) := by
  let C : (F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E F ℝ).flip S
  have hc : ∀ᶠ u in 𝓝 z, fderiv ℝ (f ∘ S) u = C (fderiv ℝ f (S u)) := by
    filter_upwards [S.continuous.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with u hu
    exact portSpectralMatrixSpectralCoordinates_fderiv_comp_linear S f u (hu.differentiableAt (by norm_num))
  rw [Filter.EventuallyEq.fderiv_eq hc]
  have hF : DifferentiableAt ℝ (fderiv ℝ f) (S z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (C.hasFDerivAt.comp z (hF.hasFDerivAt.comp z S.hasFDerivAt)).fderiv
  change (fderiv ℝ (C ∘ fderiv ℝ f ∘ S) z) v w = _
  rw [hd]
  rfl

/-- The i-th decreasing eigenvalue as an observable of the coordinates in (74). -/
noncomputable def matrixCoordinateEigenvalue {N : ℕ} (i : Fin N) (z : MatrixCoordinates N) : ℝ :=
  orderedHermitianEigenvalues ((matrixCoordinates N).symm z) i

theorem continuous_matrixCoordinateEigenvalue {N : ℕ} (i : Fin N) :
    Continuous (matrixCoordinateEigenvalue i) :=
  ((continuous_apply i).comp continuous_orderedHermitianEigenvalues).comp (matrixCoordinates N).symm.continuous

theorem isOpen_matrixCoordinateSimple {N : ℕ} :
    IsOpen {z : MatrixCoordinates N | StrictAnti (fun i => matrixCoordinateEigenvalue i z)} := by
  rw [show {z : MatrixCoordinates N | StrictAnti (fun i => matrixCoordinateEigenvalue i z)} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i < j,
        {z : MatrixCoordinates N | matrixCoordinateEigenvalue j z < matrixCoordinateEigenvalue i z} by
    ext z
    simp [StrictAnti]]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_matrixCoordinateEigenvalue j)
      (continuous_matrixCoordinateEigenvalue i)

theorem contDiffAt_matrixCoordinateEigenvalue {N : ℕ} (z : MatrixCoordinates N)
    (hz : StrictAnti (fun i => matrixCoordinateEigenvalue i z)) (i : Fin N) :
    ContDiffAt ℝ ∞ (matrixCoordinateEigenvalue i) z := by
  change ContDiffAt ℝ ∞
    ((fun K : Hermitian N => orderedHermitianEigenvalues K i) ∘ (matrixCoordinates N).symm) z
  exact (contDiffAt_orderedHermitianEigenvalue _ hz i).comp z
    (matrixCoordinates N).symm.contDiff.contDiffAt


end HuaPickrell.MatrixReuse.Finite
