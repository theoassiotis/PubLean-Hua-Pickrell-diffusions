module

public import HuaPickrell.DysonGaussianKernelsAdjacent
public import HuaPickrell.DysonGaussianBoundaryLaw
public import HuaPickrell.DysonBoundaryFlow
import Mathlib.Tactic

/-! Actual matrix and spectral Markov semigroups of a Gaussian clock. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open HuaPickrell.BoundaryMatrix HuaPickrell.OrbitalBoundary HuaPickrell.MatrixProcess
namespace HuaPickrell.Dyson
set_option backward.isDefEq.respectTransparency false

@[simp] theorem affineMatrix_comp {N : ℕ} (a b : Time) (H G J : Hermitian N) :
    affineMatrix b (affineMatrix a H G) J = affineMatrix (b*a) H (affineMatrix b G J) := by
  apply Subtype.ext
  simp only [affineMatrix_val, NNReal.coe_mul, smul_add, smul_smul, add_assoc]

/-- Kernel composition follows from the actual product Gaussian closure law. -/
theorem matrixGaussianKernel_comp (k : ℕ) (a q b r : Time) :
    (matrixGaussianKernel k b r).comp (matrixGaussianKernel k a q) =
      matrixGaussianKernel k (b*a) (b^2*q+r) := by
  ext H : 1
  let P := (gaussianCorner k q : Measure (Hermitian (k+1)))
  let R := (gaussianCorner k r : Measure (Hermitian (k+1)))
  let F := fun p : Hermitian (k+1) × Hermitian (k+1) => affineMatrix b (affineMatrix a H p.1) p.2
  have hF : Measurable F :=
    ((continuous_affineMatrix_fixed b).comp
      (((continuous_affineMatrix_right a H).comp continuous_fst).prodMk continuous_snd)).measurable
  have he : (P.prod R).map F = (matrixGaussianKernel k b r).comp (matrixGaussianKernel k a q) H := by
    rw [Kernel.comp_apply, matrixGaussianKernel_apply]
    ext s hs
    rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs),
      Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hs) (measurable_affineMatrix_right a H)]
    apply lintegral_congr
    intro G
    rw [matrixGaussianKernel_apply, Measure.map_apply (measurable_affineMatrix_right b _) hs]
    rfl
  rw [← he, matrixGaussianKernel_apply]
  have hfun : F = affineMatrix (b*a) H ∘ (fun p : Hermitian (k+1) × Hermitian (k+1) => affineMatrix b p.1 p.2) := by
    funext p
    exact affineMatrix_comp a b H p.1 p.2
  rw [hfun, ← Measure.map_map (measurable_affineMatrix_right (b*a) H)
    (measurable_affineMatrix_fixed b)]
  rw [gaussianCorner_affine]

/-- The actual ascending spectral kernels obey the same composition law. -/
theorem rowGaussianKernel_comp (k : ℕ) (a q b r : Time) :
    (rowGaussianKernel k b r).comp (rowGaussianKernel k a q) =
      rowGaussianKernel k (b*a) (b^2*q+r) := by
  ext x : 1
  rw [rowGaussianKernel_apply]
  rw [← matrixGaussianKernel_comp]
  change (rowGaussianKernel k b r) ∘ₘ (rowGaussianKernel k a q x) =
    ((matrixGaussianKernel k b r) ∘ₘ (matrixGaussianKernel k a q (orderedDiagonal x))).map orderedSpectrum
  rw [Measure.map_comp _ _ (continuous_orderedSpectrum _).measurable]
  have he : (matrixGaussianKernel k b r).map orderedSpectrum =
      (rowGaussianKernel k b r).comap orderedSpectrum (continuous_orderedSpectrum _).measurable := by
    ext H : 1
    rw [Kernel.map_apply _ (continuous_orderedSpectrum _).measurable, Kernel.comap_apply,
      matrixGaussianKernel_spectrum]
  rw [he, ← comp_map_eq_comap, matrixGaussianKernel_spectrum, orderedSpectrum_orderedDiagonal]

/-- Gaussian noise of variance zero yields the identity matrix kernel. -/
theorem matrixGaussianKernel_one_zero (k : ℕ) : matrixGaussianKernel k 1 0 = Kernel.id := by
  ext H : 1
  rw [matrixGaussianKernel_apply, gaussianCorner_zero,
    Measure.map_dirac' (measurable_affineMatrix_right 1 H), Kernel.id_apply]
  congr 1
  apply Subtype.ext
  simp [affineMatrix_val, BoundaryMatrix.diagonal]

/-- The row kernel is the identity at time zero, including tied rows. -/
theorem rowGaussianKernel_one_zero (k : ℕ) : rowGaussianKernel k 1 0 = Kernel.id := by
  ext x : 1
  rw [rowGaussianKernel_apply, matrixGaussianKernel_one_zero, Kernel.id_apply,
    Measure.map_dirac' (continuous_orderedSpectrum _).measurable,
    orderedSpectrum_orderedDiagonal, Kernel.id_apply]

/-- Actual finite Hermitian Gaussian-clock semigroup. -/
def GaussianClock.matrixSemigroup (C : GaussianClock) (k : ℕ) : MarkovSemigroup (Hermitian (k+1)) where
  kernel t := matrixGaussianKernel k (C.scale t) (C.variance t)
  isMarkov _ := inferInstance
  zero := by rw [C.scale_zero, C.variance_zero, matrixGaussianKernel_one_zero]
  add t u := by rw [C.scale_add, C.variance_add, matrixGaussianKernel_comp]

/-- Actual finite ascending Dyson Gaussian-clock semigroup. -/
def GaussianClock.rowSemigroup (C : GaussianClock) (k : ℕ) : MarkovSemigroup (Chamber (k+1)) where
  kernel t := rowGaussianKernel k (C.scale t) (C.variance t)
  isMarkov _ := inferInstance
  zero := by rw [C.scale_zero, C.variance_zero, rowGaussianKernel_one_zero]
  add t u := by rw [C.scale_add, C.variance_add, rowGaussianKernel_comp]

/-- The finite matrix semigroup projects to its actual row semigroup. -/
theorem GaussianClock.spectralProjection (C : GaussianClock) (k : ℕ) :
    HasSpectralProjection (C.matrixSemigroup k) (C.rowSemigroup k) :=
  fun t H => matrixGaussianKernel_spectrum k (C.scale t) (C.variance t) H

/-- Finite adjacent intertwining at every clock time. -/
theorem GaussianClock.adjacent (C : GaussianClock) (k : ℕ) (t : Time) :
    ((C.rowSemigroup k).kernel t).comp (SpectralLink.kernel k) =
      (SpectralLink.kernel k).comp ((C.rowSemigroup (k+1)).kernel t) :=
  rowGaussianKernel_adjacent k (C.scale t) (C.variance t)

/-- The same adjacent identity for the actual native orbital link family. -/
theorem GaussianClock.adjacent_orbital (C : GaussianClock) (k : ℕ) (t : Time) :
    ((C.rowSemigroup k).kernel t).comp (OrbitalBoundary.orbitalAdjacent k) =
      (OrbitalBoundary.orbitalAdjacent k).comp ((C.rowSemigroup (k+1)).kernel t) := by
  rw [OrbitalBoundary.orbitalAdjacent_eq_spectralLink]
  exact C.adjacent k t

end HuaPickrell.Dyson
