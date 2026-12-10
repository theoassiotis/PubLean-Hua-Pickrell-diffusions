module

public import HuaPickrell.DysonGaussianKernelsBasic
public import HuaPickrell.DysonBoundaryCoordinates
import Mathlib.Tactic

/-! Actual finite matrix Gaussian kernels and their ascending spectral kernels.
The Gaussian noise is the boundary Fourier law, with no entry-law substitute. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open HuaPickrell.BoundaryMatrix HuaPickrell.OrbitalBoundary HuaPickrell.MatrixProcess

namespace HuaPickrell.Dyson

/-- The rank-`k+1` Gaussian Hermitian law specified by the pure boundary point. -/
def gaussianCorner (k : ℕ) (q : Time) : ProbabilityMeasure (Hermitian (k+1)) :=
  boundaryMatrixProbability k (gaussianPoint q)

/-- The exact Gaussian Fourier transform at every Hermitian argument. -/
theorem gaussianCorner_fourier (k : ℕ) (q : Time) (T : Hermitian (k+1)) :
    (∫ H, Complex.exp (Complex.I * ((Matrix.trace (T.val * H.val)).re : ℂ))
      ∂(gaussianCorner k q : Measure (Hermitian (k+1)))) =
    ∏ i, Complex.exp (-((q : ℝ) : ℂ) * (T.property.eigenvalues i : ℂ)^2 / 2) := by
  simpa only [gaussianCorner, characteristic_gaussianPoint] using boundaryMatrixProbability_fourier k (gaussianPoint q) T

/-- The actual affine Gaussian matrix kernel. -/
def matrixGaussianKernel (k : ℕ) (a q : Time) :
    Kernel (Hermitian (k+1)) (Hermitian (k+1)) :=
  (Kernel.id ×ₖ Kernel.const _ (gaussianCorner k q : Measure (Hermitian (k+1)))).map
    (fun p => affineMatrix a p.1 p.2)

instance matrixGaussianKernel_markov (k : ℕ) (a q : Time) : IsMarkovKernel (matrixGaussianKernel k a q) := by
  unfold matrixGaussianKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_affineMatrix_fixed a)

/-- The ascending eigenvalue kernel, including all repeated-eigenvalue starts. -/
def rowGaussianKernel (k : ℕ) (a q : Time) : Kernel (Chamber (k+1)) (Chamber (k+1)) :=
  ((matrixGaussianKernel k a q).map orderedSpectrum).comap orderedDiagonal
    (continuous_orderedDiagonal _).measurable

instance rowGaussianKernel_markov (k : ℕ) (a q : Time) : IsMarkovKernel (rowGaussianKernel k a q) := by
  unfold rowGaussianKernel
  let := Kernel.IsMarkovKernel.map (matrixGaussianKernel k a q) (continuous_orderedSpectrum _).measurable
  infer_instance

/-- Fixed-start formula as an ordinary mapped Gaussian probability. -/
theorem matrixGaussianKernel_apply (k : ℕ) (a q : Time) (H : Hermitian (k+1)) :
    matrixGaussianKernel k a q H =
      (gaussianCorner k q : Measure (Hermitian (k+1))).map (affineMatrix a H) := by
  rw [matrixGaussianKernel, Kernel.map_apply _ (measurable_affineMatrix_fixed a), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hm : Measurable (Prod.mk H : Hermitian (k+1) → Hermitian (k+1) × Hermitian (k+1)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map (measurable_affineMatrix_fixed a) hm]
  rfl

theorem rowGaussianKernel_apply (k : ℕ) (a q : Time) (x : Chamber (k+1)) :
    rowGaussianKernel k a q x = (matrixGaussianKernel k a q (orderedDiagonal x)).map orderedSpectrum := by
  rw [rowGaussianKernel, Kernel.comap_apply, Kernel.map_apply _ (continuous_orderedSpectrum _).measurable]

/-- Gaussian corners are compatible with the actual principal-corner map. -/
theorem gaussianCorner_corner (k : ℕ) (q : Time) :
    ((gaussianCorner (k+1) q : Measure (Hermitian (k+2))).map
      (corner (Nat.le_succ (k+1)))) = (gaussianCorner k q : Measure (Hermitian (k+1))) :=
  boundaryMatrixProbability_corner k (gaussianPoint q)

theorem gaussianCorner_invariant (k : ℕ) (q : Time) :
    UnitarilyInvariant (gaussianCorner k q : Measure (Hermitian (k+1))) :=
  boundaryMatrixProbability_invariant k (gaussianPoint q)

/-- Exact matrix corner consistency, before taking eigenvalues. -/
theorem matrixGaussianKernel_corner (k : ℕ) (a q : Time) (H : Hermitian (k+2)) :
    (matrixGaussianKernel (k+1) a q H).map (corner (Nat.le_succ (k+1))) =
      matrixGaussianKernel k a q (corner (Nat.le_succ (k+1)) H) := by
  rw [matrixGaussianKernel_apply, matrixGaussianKernel_apply,
    Measure.map_map (measurable_corner _) (measurable_affineMatrix_right a H)]
  rw [← gaussianCorner_corner k q, Measure.map_map
    (measurable_affineMatrix_right a _)
    (measurable_corner _)]
  rfl

/-- Equivariance under deterministic unitary conjugation. -/
theorem matrixGaussianKernel_conjugate (k : ℕ) (a q : Time) (U : UnitaryMatrix (k+1))
    (H : Hermitian (k+1)) :
    (matrixGaussianKernel k a q H).map (conjugate U) = matrixGaussianKernel k a q (conjugate U H) := by
  rw [matrixGaussianKernel_apply, matrixGaussianKernel_apply,
    Measure.map_map (measurable_conjugate U) (measurable_affineMatrix_right a H)]
  have he : conjugate U ∘ affineMatrix a H = affineMatrix a (conjugate U H) ∘ conjugate U := by
    funext G
    exact conjugate_affineMatrix U a H G
  rw [he, ← Measure.map_map
    (measurable_affineMatrix_right a _)
    (measurable_conjugate U), gaussianCorner_invariant k q U]

/-- The actual matrix kernel descends to the named row kernel at every start. -/
theorem matrixGaussianKernel_spectrum (k : ℕ) (a q : Time) (H : Hermitian (k+1)) :
    (matrixGaussianKernel k a q H).map orderedSpectrum =
      rowGaussianKernel k a q (orderedSpectrum H) := by
  rw [rowGaussianKernel_apply]
  have hs : spectrum (orderedDiagonal (orderedSpectrum H)) = spectrum H :=
    (rowHomeomorph _).injective (orderedSpectrum_orderedDiagonal (orderedSpectrum H))
  obtain ⟨U, hU⟩ := (spectrum_eq_iff_conjugate _ _).mp hs
  calc
    (matrixGaussianKernel k a q H).map orderedSpectrum =
        ((matrixGaussianKernel k a q (orderedDiagonal (orderedSpectrum H))).map (conjugate U)).map orderedSpectrum := by
      rw [matrixGaussianKernel_conjugate, hU]
    _ = (matrixGaussianKernel k a q (orderedDiagonal (orderedSpectrum H))).map orderedSpectrum := by
      rw [Measure.map_map (continuous_orderedSpectrum _).measurable (measurable_conjugate U)]
      congr 1
      funext A
      change rowHomeomorph _ (spectrum (conjugate U A)) = rowHomeomorph _ (spectrum A)
      rw [spectrum_conjugate]

end HuaPickrell.Dyson
