module

public import HuaPickrell.DysonGaussianKernelsSemigroup
public import HuaPickrell.MatrixKernelTransport
public import HuaPickrell.MatrixProcessFellerSupport
import Mathlib.Tactic

/-! Norm-C₀ Feller property of the actual finite Gaussian clock semigroups. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ZeroAtInfty Matrix.Norms.L2Operator
open HuaPickrell.BoundaryMatrix HuaPickrell.OrbitalBoundary HuaPickrell.MatrixProcess
namespace HuaPickrell.Dyson
set_option backward.isDefEq.respectTransparency false

/-- Positive scalar dilation followed by translation is a proper Hermitian map. -/
theorem isProperMap_affineMatrix_left {N : ℕ} (a : Time) (ha : 0 < a) (G : Hermitian N) :
    IsProperMap (fun H => affineMatrix a H G) := by
  let e := nativeHermitianHomeomorph N
  let A := (Homeomorph.smulOfNeZero (α := CauchyMoments.HermitianMatrix N) (a : ℝ)
      (NNReal.coe_ne_zero.mpr ha.ne')).trans (Homeomorph.addRight (e.symm G))
  let E := e.symm.trans (A.trans e)
  have he : (E : Hermitian N → Hermitian N) = (fun H => affineMatrix a H G) := by
    funext H
    apply Subtype.ext
    rfl
  rw [← he]
  exact E.isProperMap

/-- Every positive-scale Gaussian matrix kernel preserves C₀. -/
theorem matrixGaussianKernel_mapsC0 (k : ℕ) (a q : Time) (ha : 0 < a) :
    MapsC0 (matrixGaussianKernel k a q) := by
  intro f
  let P := (gaussianCorner k q : Measure (Hermitian (k+1)))
  let g (H : Hermitian (k+1)) := ∫ G, f (affineMatrix a H G) ∂P
  have hm H : AEStronglyMeasurable (fun G => f (affineMatrix a H G)) P :=
    (f.continuous.comp (continuous_affineMatrix_right a H)).aestronglyMeasurable
  have hb H : ∀ᵐ G ∂P, ‖f (affineMatrix a H G)‖ ≤ ‖f.toBCF‖ :=
    Eventually.of_forall fun G => f.toBCF.norm_coe_le_norm _
  have hc : Continuous g := by
    apply continuous_of_dominated (bound := fun _ => ‖f.toBCF‖) hm hb (integrable_const _)
    exact Eventually.of_forall fun G => f.continuous.comp (isProperMap_affineMatrix_left a ha G).continuous
  let : ProperSpace (Hermitian (k+1)) := ProperSpace.of_isClosed (isClosed_eq continuous_star continuous_id)
  have hcg : (cocompact (Hermitian (k+1))).IsCountablyGenerated := by
    rw [← comap_dist_left_atTop_eq_cocompact (BoundaryMatrix.diagonal (fun _ => 0) : Hermitian (k+1))]
    infer_instance
  let := hcg
  have hz : Tendsto g (cocompact (Hermitian (k+1))) (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (l := cocompact (Hermitian (k+1)))
        (f := fun _ => (0 : ℝ)) (fun _ => ‖f.toBCF‖) (Eventually.of_forall hm)
        (Eventually.of_forall hb) (integrable_const _)
        (Eventually.of_forall fun G => (zero_at_infty f).comp
          (isProperMap_iff_tendsto_cocompact.mp (isProperMap_affineMatrix_left a ha G)).2))
  refine ⟨⟨⟨g,hc⟩,hz⟩, fun H => ?_⟩
  rw [kernelAction, matrixGaussianKernel_apply]
  exact (integral_map (measurable_affineMatrix_right a H).aemeasurable
    f.continuous.aestronglyMeasurable).symm

/-- Norm-C₀ Feller property of the actual finite matrix semigroup. -/
theorem GaussianClock.matrixSemigroup_isFeller (C : GaussianClock) (k : ℕ) :
    IsFeller (C.matrixSemigroup k) := by
  let : LocallyCompactSpace (Hermitian (k+1)) :=
    (nativeHermitianHomeomorph (k+1)).locallyCompactSpace_iff.mp inferInstance
  apply MatrixProcessFellerSupport.PointwiseData.isFeller
  refine ⟨fun t => matrixGaussianKernel_mapsC0 k (C.scale t) (C.variance t) (C.scale_pos t), ?_⟩
  intro f H
  let Z : Hermitian (k+1) := BoundaryMatrix.diagonal (fun _ => 0)
  let noise (t : Time) (G : Hermitian (k+1)) := affineMatrix (NNReal.sqrt (C.variance t)) G Z
  let Φ (t : Time) (G : Hermitian (k+1)) := affineMatrix (C.scale t) H (noise t G)
  have hn t : Measurable (noise t) :=
    ((continuous_affineMatrix_fixed _).comp (continuous_id.prodMk continuous_const)).measurable
  have hΦ t : Measurable (Φ t) := (measurable_affineMatrix_right _ H).comp (hn t)
  have he t : kernelAction ((C.matrixSemigroup k).kernel t) f H =
      ∫ G, f (Φ t G) ∂(gaussianCorner k 1 : Measure (Hermitian (k+1))) := by
    change (∫ A, f A ∂matrixGaussianKernel k (C.scale t) (C.variance t) H) = _
    rw [matrixGaussianKernel_apply, ← gaussianCorner_scale k (C.variance t),
      Measure.map_map (measurable_affineMatrix_right _ H) (hn t)]
    exact integral_map (hΦ t).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [he]
  apply continuous_of_dominated (bound := fun _ => ‖f.toBCF‖)
    (fun t => (f.continuous.measurable.comp (hΦ t)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun G => f.toBCF.norm_coe_le_norm _) (integrable_const _)
  apply Eventually.of_forall
  intro G
  apply f.continuous.comp
  have hncont : Continuous (fun t => noise t G) :=
    (continuous_affineMatrix _).comp
      ((NNReal.continuous_sqrt.comp C.continuous_variance).prodMk (continuous_const.prodMk continuous_const))
  exact (continuous_affineMatrix _).comp
    (C.continuous_scale.prodMk (continuous_const.prodMk hncont))

/-- Norm-C₀ Feller property of the actual finite Dyson row semigroup. -/
theorem GaussianClock.rowSemigroup_isFeller (C : GaussianClock) (k : ℕ) :
    IsFeller (C.rowSemigroup k) :=
  spectralFeller_of_matrixFeller (C.matrixSemigroup k) (C.rowSemigroup k)
    (C.matrixSemigroup_isFeller k) (C.spectralProjection k)

end HuaPickrell.Dyson
