module

public import HuaPickrell.DysonGaussianKernelsFeller
public import HuaPickrell.DysonBoundaryInvariant
import Mathlib.Tactic

/-! The actual finite Dyson OU semigroup has the unique Gaussian spectral
invariant law. The uniqueness proof uses common Gaussian noise and dominated
convergence from arbitrary initial row laws. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ZeroAtInfty Matrix.Norms.L2Operator
open HuaPickrell.BoundaryMatrix HuaPickrell.OrbitalBoundary HuaPickrell.MatrixProcess
namespace HuaPickrell.Dyson
set_option backward.isDefEq.respectTransparency false

/-- The actual Gaussian spectral probability law at a finite positive rank. -/
def gaussianRowLaw (k : ℕ) (q : Time) : ProbabilityMeasure (Chamber (k+1)) :=
  ⟨(gaussianCorner k q : Measure (Hermitian (k+1))).map orderedSpectrum, inferInstance⟩

/-- A fixed-variance row transition is realized using one unit Gaussian noise. -/
theorem rowGaussianKernel_commonNoise (k : ℕ) (a q : Time) (x : Chamber (k+1)) :
    rowGaussianKernel k a q x =
      (gaussianCorner k 1 : Measure (Hermitian (k+1))).map (fun G => orderedSpectrum
        (affineMatrix a (orderedDiagonal x) (affineMatrix (NNReal.sqrt q) G
          (BoundaryMatrix.diagonal (fun _ => 0))))) := by
  have hn : Measurable (fun G : Hermitian (k+1) => affineMatrix (NNReal.sqrt q) G
      (BoundaryMatrix.diagonal (fun _ => 0))) := by
    change Measurable ((fun p : Hermitian (k+1) × Hermitian (k+1) => affineMatrix (NNReal.sqrt q) p.1 p.2) ∘
      (fun G => (G, BoundaryMatrix.diagonal (fun _ => 0))))
    exact (measurable_affineMatrix_fixed _).comp (measurable_id.prodMk measurable_const)
  rw [rowGaussianKernel_apply, matrixGaussianKernel_apply, ← gaussianCorner_scale k q,
    Measure.map_map (measurable_affineMatrix_right a (orderedDiagonal x)) hn]
  rw [Measure.map_map (continuous_orderedSpectrum _).measurable
    ((measurable_affineMatrix_right a _).comp hn)]
  rfl

/-- The transition of any row law is the actual product common-noise map. -/
theorem rowGaussianKernel_comp_measure (k : ℕ) (a q : Time) (ν : ProbabilityMeasure (Chamber (k+1))) :
    rowGaussianKernel k a q ∘ₘ (ν : Measure (Chamber (k+1))) =
      ((ν : Measure (Chamber (k+1))).prod (gaussianCorner k 1 : Measure (Hermitian (k+1)))).map
        (fun p => orderedSpectrum (affineMatrix a (orderedDiagonal p.1)
          (affineMatrix (NNReal.sqrt q) p.2 (BoundaryMatrix.diagonal (fun _ => 0))))) := by
  let Φ := fun p : Chamber (k+1) × Hermitian (k+1) => orderedSpectrum
    (affineMatrix a (orderedDiagonal p.1)
      (affineMatrix (NNReal.sqrt q) p.2 (BoundaryMatrix.diagonal (fun _ => 0))))
  have hΦ : Measurable Φ := (continuous_orderedSpectrum _).measurable.comp
    ((measurable_affineMatrix_fixed a).comp
      (((continuous_orderedDiagonal _).measurable.comp measurable_fst).prodMk
        (((continuous_affineMatrix_fixed _).comp (continuous_id.prodMk continuous_const)).measurable.comp measurable_snd)))
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs)]
  apply lintegral_congr
  intro x
  rw [rowGaussianKernel_commonNoise, Measure.map_apply]
  · rfl
  · exact (continuous_orderedSpectrum _).measurable.comp
      ((measurable_affineMatrix_right a _).comp
        (((continuous_affineMatrix_fixed _).comp (continuous_id.prodMk continuous_const)).measurable))
  · exact hs

/-- The Gaussian spectral law with variance `1/(2c)` is invariant under the
actual finite OU row semigroup. -/
theorem ornsteinUhlenbeckRow_invariant {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IsInvariant ((ornsteinUhlenbeckClock c hc).rowSemigroup k)
      (gaussianRowLaw k (ouEquilibriumVariance c)) := by
  intro t
  change rowGaussianKernel k (ouScale c t) (ouVariance c t) ∘ₘ
    (gaussianCorner k (ouEquilibriumVariance c) : Measure (Hermitian (k+1))).map orderedSpectrum = _
  rw [gaussianCorner, boundaryMatrixProbability_spectrum, rowGaussianKernel_boundary]
  change orbitalLink k ((ornsteinUhlenbeckClock c hc).flow t
    (gaussianPoint (ouEquilibriumVariance c))) = _
  rw [ornsteinUhlenbeck_flow_fixed hc]
  exact (boundaryMatrixProbability_spectrum k (gaussianPoint (ouEquilibriumVariance c))).symm

/-- The stationary Gaussian spectral law is unique, without moment assumptions
on a competing probability law. -/
theorem ornsteinUhlenbeckRow_unique_invariant {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IsUniqueInvariant ((ornsteinUhlenbeckClock c hc).rowSemigroup k)
      (gaussianRowLaw k (ouEquilibriumVariance c)) := by
  refine ⟨ornsteinUhlenbeckRow_invariant hc k, ?_⟩
  intro ν hν
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let η := ouEquilibriumVariance c
  let Z : Hermitian (k+1) := BoundaryMatrix.diagonal (fun _ => 0)
  let noise (q : Time) (G : Hermitian (k+1)) := affineMatrix (NNReal.sqrt q) G Z
  let Φ (t : Time) (p : Chamber (k+1) × Hermitian (k+1)) :=
    orderedSpectrum (affineMatrix (ouScale c t) (orderedDiagonal p.1) (noise (ouVariance c t) p.2))
  let P := (ν : Measure (Chamber (k+1))).prod (gaussianCorner k 1 : Measure (Hermitian (k+1)))
  have hnoise (q : Time) : Continuous (noise q) :=
    (continuous_affineMatrix_fixed _).comp (continuous_id.prodMk continuous_const)
  have hΦ t : Continuous (Φ t) := (continuous_orderedSpectrum _).comp
    ((continuous_affineMatrix_fixed _).comp
      (((continuous_orderedDiagonal _).comp continuous_fst).prodMk ((hnoise _).comp continuous_snd)))
  have hmap (t : Time) : P.map (Φ t) = (ν : Measure (Chamber (k+1))) := by
    rw [← rowGaussianKernel_comp_measure]
    exact hν t
  have hInt (t : Time) : (∫ p, f (Φ t p) ∂P) = ∫ x, f x ∂(ν : Measure (Chamber (k+1))) := by
    rw [← integral_map (f := fun x : Chamber (k+1) => f x) (hΦ t).measurable.aemeasurable f.continuous.aestronglyMeasurable, hmap]
  have hLim : Tendsto (fun t => ∫ p, f (Φ t p) ∂P) atTop
      (𝓝 (∫ p : Chamber (k+1) × Hermitian (k+1), f (orderedSpectrum (noise η p.2)) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f.toBoundedContinuousFunction‖)
    · exact Eventually.of_forall fun t => (f.continuous.comp (hΦ t)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall fun p =>
        f.toBoundedContinuousFunction.norm_coe_le_norm _
    · exact integrable_const _
    · apply Eventually.of_forall
      intro p
      have hn := (continuous_affineMatrix (k+1)).continuousAt.tendsto.comp
        (((NNReal.continuous_sqrt.continuousAt.tendsto).comp (tendsto_ouVariance_atTop hc)).prodMk_nhds
          ((tendsto_const_nhds (x := p.2)).prodMk_nhds (tendsto_const_nhds (x := Z))))
      have h := (continuous_affineMatrix (k+1)).continuousAt.tendsto.comp
        ((tendsto_ouScale_atTop hc).prodMk_nhds
          ((tendsto_const_nhds (x := orderedDiagonal p.1)).prodMk_nhds hn))
      have hz (H G : Hermitian (k+1)) : affineMatrix 0 H G = G := by
        apply Subtype.ext
        simp [affineMatrix_val]
      simpa only [Φ, noise, hz, Function.comp_def, η, CompactlySupportedContinuousMap.coe_toContinuousMap] using
        (f.continuous.comp (continuous_orderedSpectrum _)).continuousAt.tendsto.comp h
  have hI : (∫ p : Chamber (k+1) × Hermitian (k+1), f (orderedSpectrum (noise η p.2)) ∂P) =
      ∫ x, f x ∂(gaussianRowLaw k η : Measure (Chamber (k+1))) := by
    have hi : Integrable (fun p : Chamber (k+1) × Hermitian (k+1) => f (orderedSpectrum (noise η p.2))) P :=
      (integrable_const ‖f.toBoundedContinuousFunction‖).mono'
        ((f.continuous.comp ((continuous_orderedSpectrum _).comp ((hnoise η).comp continuous_snd))).aestronglyMeasurable)
        (Eventually.of_forall fun p => f.toBoundedContinuousFunction.norm_coe_le_norm _)
    rw [integral_prod _ hi]
    simp only [integral_const, probReal_univ, one_smul]
    change _ = ∫ x, f x ∂(gaussianCorner k η : Measure (Hermitian (k+1))).map orderedSpectrum
    rw [← gaussianCorner_scale k η, Measure.map_map (continuous_orderedSpectrum _).measurable (hnoise η).measurable]
    exact (integral_map ((continuous_orderedSpectrum _).measurable.comp (hnoise η).measurable).aemeasurable
      f.continuous.aestronglyMeasurable).symm
  rw [hI] at hLim
  simp only [hInt] at hLim
  exact tendsto_nhds_unique tendsto_const_nhds hLim

end HuaPickrell.Dyson
