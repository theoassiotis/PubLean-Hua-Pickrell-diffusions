module

public import HuaPickrell.DysonGaussianKernels
import Mathlib.Tactic

/-! Exact adjacent intertwining of the Gaussian row kernels. The proof uses
Haar lifting, invariant matrix laws, and actual principal corners. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open HuaPickrell.BoundaryMatrix HuaPickrell.OrbitalBoundary HuaPickrell.MatrixProcess
open OrbitalBeta.Draft OrbitalBeta.Foundations
namespace HuaPickrell.Dyson
set_option backward.isDefEq.respectTransparency false

/-- Integration after a measurable input map, stated for actual kernels. -/
theorem comp_map_eq_comap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (K : Kernel B C) (μ : Measure A) (f : A → B) (hf : Measurable f) :
    K ∘ₘ (μ.map f) = (K.comap f hf) ∘ₘ μ :=
  Measure.bind_map hf.aemeasurable K.aemeasurable

/-- Haar orbit kernel with the ascending row convention. -/
def haarLift (N : ℕ) : Kernel (Chamber N) (Hermitian N) :=
  (orbitalKernel N).comap (rowHomeomorph N).symm (rowHomeomorph N).symm.continuous.measurable

instance haarLift_markov (N : ℕ) : IsMarkovKernel (haarLift N) := by
  unfold haarLift
  infer_instance

theorem haarLift_apply (N : ℕ) (x : Chamber N) :
    haarLift N x = orbitalKernel N ((rowHomeomorph N).symm x) := rfl

theorem haarLift_spectrum (N : ℕ) (x : Chamber N) :
    (haarLift N x).map orderedSpectrum = Measure.dirac x := by
  rw [haarLift_apply, orderedSpectrum_eq_spectrum, ← Measure.map_map
    (rowHomeomorph N).continuous.measurable (measurable_spectrum N), orbitalKernel_spectrum,
    Measure.map_dirac' (rowHomeomorph N).continuous.measurable, Homeomorph.apply_symm_apply]

theorem haarLift_comp_rowMap (N : ℕ) (μ : Measure (Row N)) :
    haarLift N ∘ₘ (μ.map (rowHomeomorph N)) = orbitalKernel N ∘ₘ μ := by
  rw [comp_map_eq_comap _ _ _ (rowHomeomorph N).continuous.measurable]
  have he : (haarLift N).comap (rowHomeomorph N) (rowHomeomorph N).continuous.measurable = orbitalKernel N := by
    ext x : 1
    change orbitalKernel N ((rowHomeomorph N).symm ((rowHomeomorph N) x)) = orbitalKernel N x
    rw [Homeomorph.symm_apply_apply]
  rw [he]

theorem haarLift_reconstruct {N : ℕ} (μ : Measure (Hermitian N)) [IsProbabilityMeasure μ]
    (hμ : UnitarilyInvariant μ) : haarLift N ∘ₘ (μ.map orderedSpectrum) = μ := by
  rw [orderedSpectrum_eq_spectrum, ← Measure.map_map (rowHomeomorph N).continuous.measurable
    (measurable_spectrum N), haarLift_comp_rowMap, invariant_eq_spectral_mixture μ hμ]

theorem haarLift_corner (k : ℕ) (x : Chamber (k+2)) :
    (haarLift (k+2) x).map (corner (Nat.le_succ (k+1))) =
      haarLift (k+1) ∘ₘ (SpectralLink.kernel k x) := by
  rw [SpectralLink.kernel_apply]
  change (haarLift (k+2) x).map (corner (Nat.le_succ (k+1))) =
    haarLift (k+1) ∘ₘ ((OrbitalBeta.dixonAnderson (.finite thetaOne) k
      ((rowHomeomorph (k+2)).symm x)).map (rowHomeomorph (k+1)))
  rw [haarLift_comp_rowMap, haarLift_apply,
    ← Kernel.map_apply _ (measurable_corner _),
    orbitalKernel_map_corner (haarRowDirichlet (k+1) (Fin.last (k+1)) thetaOne rfl), Kernel.comp_apply]

/-- The Gaussian evolution of a Haar orbit stays invariant. -/
theorem gaussian_haar_invariant (k : ℕ) (a q : Time) (x : Chamber (k+1)) :
    UnitarilyInvariant (matrixGaussianKernel k a q ∘ₘ (haarLift (k+1) x)) := by
  intro U
  rw [Measure.map_comp _ _ (measurable_conjugate U)]
  have he : (matrixGaussianKernel k a q).map (conjugate U) =
      (matrixGaussianKernel k a q).comap (conjugate U) (measurable_conjugate U) := by
    ext H : 1
    rw [Kernel.map_apply _ (measurable_conjugate U), Kernel.comap_apply, matrixGaussianKernel_conjugate]
  rw [he, ← comp_map_eq_comap, haarLift_apply, orbitalKernel_invariant]

theorem gaussian_haar_spectrum (k : ℕ) (a q : Time) (x : Chamber (k+1)) :
    (matrixGaussianKernel k a q ∘ₘ (haarLift (k+1) x)).map orderedSpectrum =
      rowGaussianKernel k a q x := by
  rw [Measure.map_comp _ _ (continuous_orderedSpectrum _).measurable]
  have he : (matrixGaussianKernel k a q).map orderedSpectrum =
      (rowGaussianKernel k a q).comap orderedSpectrum (continuous_orderedSpectrum _).measurable := by
    ext H : 1
    rw [Kernel.map_apply _ (continuous_orderedSpectrum _).measurable,
      Kernel.comap_apply, matrixGaussianKernel_spectrum]
  rw [he, ← comp_map_eq_comap, haarLift_spectrum]
  exact Measure.dirac_bind (Kernel.measurable _) x

/-- Integrating the matrix evolution over a Haar orbit is Haar lifting of
its actual row evolution. -/
theorem gaussian_haar_commute (k : ℕ) (a q : Time) (x : Chamber (k+1)) :
    matrixGaussianKernel k a q ∘ₘ (haarLift (k+1) x) =
      haarLift (k+1) ∘ₘ (rowGaussianKernel k a q x) := by
  rw [← gaussian_haar_spectrum k a q x]
  exact (haarLift_reconstruct _ (gaussian_haar_invariant k a q x)).symm

/-- Exact adjacent intertwining for every start and every Gaussian variance,
including zero. -/
theorem rowGaussianKernel_adjacent (k : ℕ) (a q : Time) :
    (rowGaussianKernel k a q).comp (SpectralLink.kernel k) =
      (SpectralLink.kernel k).comp (rowGaussianKernel (k+1) a q) := by
  ext x : 1
  let μ := matrixGaussianKernel (k+1) a q ∘ₘ (haarLift (k+2) x)
  have hcorner : μ.map (corner (Nat.le_succ (k+1))) =
      matrixGaussianKernel k a q ∘ₘ (haarLift (k+1) ∘ₘ (SpectralLink.kernel k x)) := by
    rw [Measure.map_comp _ _ (measurable_corner _)]
    have he : (matrixGaussianKernel (k+1) a q).map (corner (Nat.le_succ (k+1))) =
        (matrixGaussianKernel k a q).comap (corner (Nat.le_succ (k+1))) (measurable_corner _) := by
      ext H : 1
      rw [Kernel.map_apply _ (measurable_corner _), Kernel.comap_apply, matrixGaussianKernel_corner]
    rw [he, ← comp_map_eq_comap, haarLift_corner]
  have hcorner' : μ.map (corner (Nat.le_succ (k+1))) =
      haarLift (k+1) ∘ₘ ((SpectralLink.kernel k) ∘ₘ (rowGaussianKernel (k+1) a q x)) := by
    change (matrixGaussianKernel (k+1) a q ∘ₘ (haarLift (k+2) x)).map _ = _
    rw [gaussian_haar_commute, Measure.map_comp _ _ (measurable_corner _)]
    have he : (haarLift (k+2)).map (corner (Nat.le_succ (k+1))) =
        (haarLift (k+1)).comp (SpectralLink.kernel k) := by
      ext z : 1
      rw [Kernel.map_apply _ (measurable_corner _), Kernel.comp_apply, haarLift_corner]
    rw [he, ← Measure.comp_assoc]
  have hs (ν : Measure (Chamber (k+1))) :
      (haarLift (k+1) ∘ₘ ν).map orderedSpectrum = ν := by
    rw [Measure.map_comp _ _ (continuous_orderedSpectrum _).measurable]
    have he : (haarLift (k+1)).map orderedSpectrum = Kernel.id := by
      ext z : 1
      rw [Kernel.map_apply _ (continuous_orderedSpectrum _).measurable, haarLift_spectrum, Kernel.id_apply]
    rw [he, Measure.id_comp]
  have he : matrixGaussianKernel k a q ∘ₖ haarLift (k+1) =
      haarLift (k+1) ∘ₖ rowGaussianKernel k a q := by
    ext z : 1
    rw [Kernel.comp_apply, Kernel.comp_apply, gaussian_haar_commute]
  rw [Measure.comp_assoc, he, ← Measure.comp_assoc] at hcorner
  have h := congrArg (fun ν : Measure (Hermitian (k+1)) => ν.map orderedSpectrum) (hcorner.symm.trans hcorner')
  rw [hs, hs] at h
  simpa only [Kernel.comp_apply] using h

end HuaPickrell.Dyson
