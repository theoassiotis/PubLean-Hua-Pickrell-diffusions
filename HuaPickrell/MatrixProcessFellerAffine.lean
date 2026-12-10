module

public import HuaPickrell.MatrixProcessFellerSupport
public import MatrixBougerol.HermitianAffineExpectation
public import CauchyMoments.HermitianMeasureInvariance
import Mathlib.Tactic

/-! C₀ preservation and time continuity for the actual native Hermitian affine laws. -/
@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set Matrix CauchyMoments
open scoped NNReal ENNReal Topology ZeroAtInfty Matrix.Norms.L2Operator
open MatrixBougerol.HermitianAffineExpectation

namespace HuaPickrell.MatrixProcess
set_option backward.isDefEq.respectTransparency false

/-- Invertible conjugation followed by translation is a proper ambient map. -/
theorem nativeAffineProper (N : ℕ) (L F : Matrix (Fin N) (Fin N) ℂ)
    (hL : IsUnit L) : IsProperMap (affineValue N L F) := by
  have hd := Matrix.isUnit_iff_isUnit_det L |>.mp hL
  let E : HermitianMatrix N ≃ₜ HermitianMatrix N :=
    { toFun := conjugation N L, invFun := conjugation N L⁻¹
      left_inv := conjugation_leftInverse N L L⁻¹ (Matrix.nonsing_inv_mul _ hd)
      right_inv := conjugation_leftInverse N L⁻¹ L (Matrix.mul_nonsing_inv _ hd)
      continuous_toFun := (conjugation N L).continuous
      continuous_invFun := (conjugation N L⁻¹).continuous }
  have he : (Homeomorph.addRight (translation N F)) ∘ E = affineValue N L F := by
    funext H
    exact (affineValue_eq N L F H).symm
  rw [← he]
  exact (Homeomorph.addRight (translation N F)).isProperMap.comp E.isProperMap

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Fixed-time C₀ preservation from samplewise proper affine maps. -/
theorem mapsC0_of_native_affine_law (κ : Kernel (HermitianMatrix N) (HermitianMatrix N))
    (L F : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hm : ∀ H, AEMeasurable (fun ω => affineValue N (L ω) (F ω) H) P)
    (hmap : ∀ H, κ H = P.map (fun ω => affineValue N (L ω) (F ω) H))
    (hinv : ∀ᵐ ω ∂P, IsUnit (L ω)) : MapsC0 κ := by
  intro f
  let g (H : HermitianMatrix N) := ∫ ω, f (affineValue N (L ω) (F ω) H) ∂P
  have hmeas (H) : AEStronglyMeasurable (fun ω => f (affineValue N (L ω) (F ω) H)) P :=
    (f.continuous.measurable.comp_aemeasurable (hm H)).aestronglyMeasurable
  have hbound (H) : ∀ᵐ ω ∂P, ‖f (affineValue N (L ω) (F ω) H)‖ ≤ ‖f.toBCF‖ :=
    Eventually.of_forall fun ω => f.toBCF.norm_coe_le_norm _
  have hcont : Continuous g := by
    apply continuous_of_dominated (bound := fun _ => ‖f.toBCF‖) hmeas hbound (integrable_const _)
    exact hinv.mono fun ω hw => f.continuous.comp (nativeAffineProper N (L ω) (F ω) hw).continuous
  let : ProperSpace (HermitianMatrix N) := ProperSpace.of_isClosed (isClosed_eq continuous_star continuous_id)
  have hcg : (cocompact (HermitianMatrix N)).IsCountablyGenerated := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : HermitianMatrix N)]
    infer_instance
  let := hcg
  have hzero : Tendsto g (cocompact (HermitianMatrix N)) (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (l := cocompact (HermitianMatrix N))
        (f := fun _ => (0 : ℝ)) (fun _ => ‖f.toBCF‖) (Eventually.of_forall hmeas)
        (Eventually.of_forall hbound) (integrable_const _)
        (hinv.mono fun ω hw => (zero_at_infty f).comp
          (isProperMap_iff_tendsto_cocompact.mp (nativeAffineProper N (L ω) (F ω) hw)).2))
  refine ⟨⟨⟨g, hcont⟩, hzero⟩, fun H => ?_⟩
  rw [kernelAction, hmap]
  exact (integral_map (hm H) f.continuous.measurable.aestronglyMeasurable).symm

/-- Proper affine fixed-time laws and continuous coefficient paths give the
native sup-norm C₀ Feller property for the specified actual semigroup. -/
theorem isFeller_of_native_affine_flow (Q : MarkovSemigroup (HermitianMatrix N))
    (L F : Time → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hm : ∀ t H, AEMeasurable (fun ω => affineValue N (L t ω) (F t ω) H) P)
    (hmap : ∀ t H, Q.kernel t H = P.map (fun ω => affineValue N (L t ω) (F t ω) H))
    (hinv : ∀ t, ∀ᵐ ω ∂P, IsUnit (L t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) : IsFeller Q := by
  apply MatrixProcessFellerSupport.PointwiseData.isFeller
  refine ⟨fun t => mapsC0_of_native_affine_law (Q.kernel t) (L t) (F t) (hm t) (hmap t) (hinv t), ?_⟩
  intro f H
  have hEq (t) : kernelAction (Q.kernel t) f H =
      ∫ ω, f (affineValue N (L t ω) (F t ω) H) ∂P := by
    rw [kernelAction, hmap]
    exact integral_map (hm t H) f.continuous.measurable.aestronglyMeasurable
  simp_rw [hEq]
  apply continuous_of_dominated (bound := fun _ => ‖f.toBCF‖)
    (fun t => (f.continuous.measurable.comp_aemeasurable (hm t H)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun ω => f.toBCF.norm_coe_le_norm _) (integrable_const _)
  filter_upwards [hLc, hFc] with ω hl hf
  apply f.continuous.comp
  have hc : Continuous (fun t => conjugation N (L t ω) H + translation N (F t ω)) :=
    (((continuous_conjugation N).comp hl).clm_apply continuous_const).add ((continuous_translation N).comp hf)
  simpa only [affineValue_eq] using hc

end HuaPickrell.MatrixProcess
