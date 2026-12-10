module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallInitial
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobFiniteHorizons
import Mathlib.Tactic

/-! The coherent finite-horizon Doob laws retain the original Brownian
drivers and both actual contact pushes at a physical wall start. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "X" => halfLineBrownianCanonicalKilled
local notation "Y" => halfLineBrownianCanonicalFamilies.primal
local notation "G" => halfLineBrownianCanonicalFamilies.dual
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := 0) (c := 1) (k := 1) R (fun _ => 1)


local notation "hk₂" => (by norm_num : (0 : ℝ) < 2)
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hHb" => (((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal :
  Measurable halfLineBrownianH)

open ContinuousPathHorizon

open OneWallRegularTwoLevelStage

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin 2 ⊕ Fin 1) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : HalfLineBrownianPairWallState)

local notation "μ" => halfLineBrownianPairWallInitialFibreMeasure x
local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => ((μ).prod P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
local notation "BL" => B ∘ Sum.inr
local notation "ℱl" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration BL (fun i => hBm (.inr i)))
local notation "XB" => (fun (i : Fin 2) t (ω : Ξ) => B (.inl i) t ω.2)
local notation "K" => halfLineBrownianPairWallJointBase
local notation "hf" => (halfLineBrownianH ∘ (liveYProjection : HalfLineBrownianPairLive → HalfLineBrownianState))
local notation "η" => fellerDoobEigenvalue 0

include hB hBi in
/-- Actual coherent wall-start Doob tilts retain the independent upper
Brownian drivers and both original physical Stieltjes pushes. -/
theorem exists_halfLineBrownianPairWall_finiteHorizons :
    letI : IsProbabilityMeasure μ := isProbabilityMeasure_halfLineBrownianPairWallInitialFibreMeasure x
    letI : IsProbabilityMeasure Pj := completion_probability ((μ).prod P)
    ∃ C : PhysicalRegularUnequalCouplingBasis Pj ℱj ℱl XB halfLineBrownianA halfLineBrownianB true 0
      x (fun ω => ω.1.val) K,
      let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj (halfLineBrownianPairWallStart x)
        C.observation C.lifetime hf η T
      (Pj).map (liveCarrierPath (halfLineBrownianPairWallStart x) C.observation 0)=halfLineBrownianPairWallLink x ∧
      (∀ s T : ℝ≥0, s ≤ T → ∀ E, MeasurableSet[ℱj s] E → Q T E=Q s E) ∧
      ∀ T : ℝ≥0,
        ∃ (hQ : IsProbabilityMeasure (Q T))
          (tilt : BrownianVectorTilt Pj (Q T) XB (initialDriverInput BL) ℱj),
          letI := hQ
          (∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0)<C.lifetime ω) ∧
          iIndepFun (fun i ω t => XB i t ω) (Q T) ∧
          IndepFun (fun ω t i => XB i t ω) (fun ω t => (C.observation t ω).2) (Q T) ∧
          ∃ A : ReflectedContactHorizon (Q T) tilt.brownian ℱj tilt.adapted
            tilt.coordinate_increment_indep halfLineBrownianA halfLineBrownianB
            (oneWallLowerContactGap (InterlacingWallIndices.unequal 1) true 0)
            (oneWallUpperContactGap (InterlacingWallIndices.unequal 1) true 0) C.observation T,
            A.lowerPush=C.lowerPush ∧ A.upperPush=C.upperPush := by
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_halfLineBrownianPairWallInitialFibreMeasure x
  let _ : IsProbabilityMeasure Pj := completion_probability ((μ).prod P)
  have hy (y : HalfLineBrownianPairWallInitialFibre x) : StrictMono y.val :=
    (halfLineBrownianPairWallInitialPair x y).property.2.1
  have hY (y : HalfLineBrownianPairWallInitialFibre x) (i : Fin 1) : y.val i ∈ Ioi (0 : ℝ) :=
    (halfLineBrownianPairWallInitialPair x y).property.2.2.2 i
  have hI (y : HalfLineBrownianPairWallInitialFibre x) : unequalInterlaces x.val y.val :=
    (halfLineBrownianPairWallInitialPair x y).property.1
  obtain ⟨C⟩ := exists_physicalRegularUnequalProductCouplingBasis (n := 0) Y G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
    P B hB hBm hBi x μ (Subtype.val : HalfLineBrownianPairWallInitialFibre x → Fin 1 → ℝ)
    measurable_subtype_coe hy hY hI 0 (by simpa only [halfLineBrownian_dualDrift] using halfLineBrownian_lipschitz)
  let Z := C.observation
  let τ := C.lifetime
  let z₀ := halfLineBrownianPairWallStart x
  let Qt (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η T
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0)<τ ω} :=
    measurableSet_lt measurable_const C.lifetime_isStoppingTime.measurable'
  have hCar : MeasurableSet (HalfLineBrownianPairLive : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))) :=
    measurableSet_regularWeightedLiveCarrier measurableSet_Ioi (measurableSet_Ioi.insert 0)
      (isClosed_unequalInterlacing 1).measurableSet
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ _ (ℱj t) _ _ hCar z₀ Z t (C.adapted t).measurable
  have hInitial : (Pj).map (liveCarrierPath z₀ Z 0)=halfLineBrownianPairWallLink x := by
    have he : liveCarrierPath z₀ Z 0 = fun p : Ξ => halfLineBrownianPairWallInitialPair x p.1 := by
      funext p
      apply Subtype.ext
      have hm : Z (0 : ℝ).toNNReal p ∈ HalfLineBrownianPairLive := by
        have hz : C.observation 0 p = (x.val,p.1.val) := C.initial p
        have hm0 : C.observation 0 p ∈ HalfLineBrownianPairLive :=
          hz.symm ▸ (halfLineBrownianPairWallInitialPair x p.1).property
        simpa only [Real.toNNReal_zero,Z] using hm0
      rw [liveCarrierPath_coe_of_mem _ _ _ _ hm,Real.toNNReal_zero]
      dsimp only [Z]
      exact C.initial p
    rw [he]
    exact (HasLaw.fun_comp
      ⟨(measurableEmbedding_halfLineBrownianPairWallInitialPair x).measurable.aemeasurable,
        map_halfLineBrownianPairWallInitialFibreMeasure x⟩
      (initialProductCompleteFiltration_initial_hasLaw μ P)).map_eq
  have hh : Measurable halfLineBrownianH := hHb
  have hPosFin (y : HalfLineBrownianState) : 0<halfLineBrownianH y ∧ halfLineBrownianH y<∞ :=
    ⟨ENNReal.ofReal_pos.mpr (y.property.2 0),ENNReal.ofReal_lt_top⟩
  have hPairEigen (t : ℝ≥0) (z : HalfLineBrownianPairLive) :
      ∫⁻ z', hf z' ∂K t z = η t*hf z :=
    eigen_comp_projection measurable_liveYProjection (K t) _
      ((Y).actualOneWallUnequalSemigroupKernel_project_y G R D hNull hc₁ hk₁
        0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v q huv halfLineBrownian_upperSigma t)
      hh (halfLineBrownianPair_lowerEigen t) z
  have hK₀ := actualOneWallUnequalSemigroupKernel_zero (n := 0) Y G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v
  have hKadd := actualOneWallUnequalSemigroupKernel_add (n := 0) Y G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
  have hHm : Measurable hf := hh.comp measurable_liveYProjection
  have hHf (z : HalfLineBrownianPairLive) : 0<hf z ∧ hf z<∞ := hPosFin _
  have hCoherent := nnrealKilledRandomInitialDoobMeasure_consistent Pj z₀ Z τ ℱj hτ hAdapt
    K hf hHm hHf η (fellerDoobEigenvalue_pos_finite 0) (fellerDoobEigenvalue_add 0)
    hPairEigen (C.killed z₀)
  refine ⟨C,hInitial,hCoherent,?_⟩
  intro T
  have hProb : IsProbabilityMeasure (Qt T) :=
    (nnrealKilledRandomInitialDoobMeasure_finite_laws Pj z₀ Z τ ℱj hτ hAdapt K hK₀ hKadd
      hf hHm hHf η (fellerDoobEigenvalue_zero 0) (fellerDoobEigenvalue_pos_finite 0)
      (fellerDoobEigenvalue_add 0) hPairEigen (C.killed z₀) C.lifetime_pos T).1
  let _ : IsProbabilityMeasure (Qt T) := hProb
  have hTilt := initialProductComplete_driverTilt_randomInitialKilledDoob μ P B hB hBm hBi
    halfLineBrownianR.isOpen z₀ Z (fun t ω => (Z t ω).2) τ C.lowerLifetime
    C.lower_adapted C.lowerLifetime_isStoppingTime C.lifetime_eq_lower C.lifetime_pos C.live
    (Eventually.of_forall fun _ _ _ => rfl) halfLineBrownianH hh η T hProb
  have hUpperIndependent := hTilt.iIndepFun_paths
    (initialProductComplete_iIndepFun_paths μ P (B ∘ Sum.inl)
      (fun i => hBm (.inl i)) (hBi.precomp Sum.inl_injective))
  have hLowerIndependent := hTilt.indep_autonomous_path (fun t ω => (Z t ω).2)
    (fun t => (C.lower_adapted t).measurable)
    (initialProductComplete_driverFiltration_le_input μ P BL (fun i => hBm (.inr i)))
  have hSurv : ∀ᵐ ω ∂Qt T, (T : WithTop ℝ≥0)<τ ω :=
    (ae_survives_under_nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η T (hτ T)).mono
      fun _ h => h T le_rfl
  exact ⟨hProb,hTilt,hSurv,hUpperIndependent,hLowerIndependent,
    C.reflected (Qt T) hTilt.brownian hTilt.adapted hTilt.coordinate_increment_indep
      hTilt.absolutelyContinuous T hSurv⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
