module

public import HuaPickrell.BoundaryMatrixRealisation
public import HuaPickrell.MatrixSpectralFeller
public import CauchyMoments.HermitianMeasureInvariance
import Mathlib.Tactic

/-! Affine Hermitian maps and the actual boundary corner consistency used
for the finite Gaussian Dyson kernels. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open HuaPickrell.BoundaryMatrix HuaPickrell.OrbitalBoundary
open OrbitalBeta.Draft OrbitalBeta.Foundations

namespace HuaPickrell.Dyson

/-- Nonnegative scalar dilation followed by Hermitian translation. -/
def affineMatrix {N : ℕ} (a : Time) (H G : Hermitian N) : Hermitian N :=
  ⟨(a : ℝ) • H.val + G.val, H.property.smul (isSelfAdjoint_iff.mpr rfl : IsSelfAdjoint (a : ℝ)) |>.add G.property⟩

@[simp] theorem affineMatrix_val {N : ℕ} (a : Time) (H G : Hermitian N) :
    (affineMatrix a H G).val = (a : ℝ) • H.val + G.val := rfl

theorem continuous_affineMatrix (N : ℕ) :
    Continuous (fun p : Time × Hermitian N × Hermitian N => affineMatrix p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  exact ((NNReal.continuous_coe.comp continuous_fst).smul (continuous_subtype_val.comp
    (continuous_fst.comp continuous_snd))).add
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

theorem measurable_affineMatrix (N : ℕ) :
    Measurable (fun p : Time × Hermitian N × Hermitian N => affineMatrix p.1 p.2.1 p.2.2) :=
  (continuous_affineMatrix N).measurable

theorem continuous_affineMatrix_fixed {N : ℕ} (a : Time) :
    Continuous (fun p : Hermitian N × Hermitian N => affineMatrix a p.1 p.2) :=
  (continuous_affineMatrix N).comp (continuous_const.prodMk continuous_id)

theorem measurable_affineMatrix_fixed {N : ℕ} (a : Time) :
    Measurable (fun p : Hermitian N × Hermitian N => affineMatrix a p.1 p.2) :=
  (continuous_affineMatrix_fixed a).measurable

theorem continuous_affineMatrix_right {N : ℕ} (a : Time) (H : Hermitian N) :
    Continuous (affineMatrix a H) := by
  change Continuous ((fun p : Hermitian N × Hermitian N => affineMatrix a p.1 p.2) ∘ Prod.mk H)
  exact (continuous_affineMatrix_fixed a).comp (continuous_const.prodMk continuous_id)

theorem measurable_affineMatrix_right {N : ℕ} (a : Time) (H : Hermitian N) :
    Measurable (affineMatrix a H) := (continuous_affineMatrix_right a H).measurable

@[simp] theorem corner_affineMatrix {m n : ℕ} (h : m ≤ n) (a : Time) (H G : Hermitian n) :
    corner h (affineMatrix a H G) = affineMatrix a (corner h H) (corner h G) := by
  rfl

@[simp] theorem conjugate_affineMatrix {N : ℕ} (U : UnitaryMatrix N)
    (a : Time) (H G : Hermitian N) :
    conjugate U (affineMatrix a H G) = affineMatrix a (conjugate U H) (conjugate U G) := by
  apply Subtype.ext
  simp only [conjugate, affineMatrix, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

/-- Exact corner consistency of the finite boundary matrix laws. -/
theorem boundaryMatrixProbability_corner (k : ℕ) (w : Boundary) :
    ((boundaryMatrixProbability (k + 1) w : Measure (Hermitian (k + 2))).map
      (corner (Nat.le_succ (k + 1)))) =
    (boundaryMatrixProbability k w : Measure (Hermitian (k + 1))) := by
  let omega := boundaryHomeomorph.symm w
  let M := betaBoundary.pure omega
  change ((orbitalKernel (k+2) ∘ₘ (lawRowMarginals M (k+1) : Measure (Row (k+2)))).map
      (corner (Nat.le_succ (k + 1)))) =
    orbitalKernel (k+1) ∘ₘ (lawRowMarginals M k : Measure (Row (k+1)))
  rw [Measure.map_comp _ _ (measurable_corner _),
      orbitalKernel_map_corner (haarRowDirichlet (k+1) (Fin.last (k+1)) thetaOne rfl),
      ← Measure.comp_assoc]
  have hm : (OrbitalBeta.dixonAnderson (.finite thetaOne) k) ∘ₘ
      (lawRowMarginals M (k+1) : Measure (Row (k+2))) =
      (lawRowMarginals M k : Measure (Row (k+1))) :=
    (coherent_backwardMarginals nativeAdjacent M (nativePure_coherent omega) k).symm
  rw [hm]

/-- Every finite boundary matrix law is invariant under unitary conjugation. -/
theorem boundaryMatrixProbability_invariant (k : ℕ) (w : Boundary) :
    UnitarilyInvariant (boundaryMatrixProbability k w : Measure (Hermitian (k+1))) :=
  spectral_mixture_invariant _

end HuaPickrell.Dyson
