module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallPositions
import Mathlib.Tactic

/-! The actual physical upper Markov readout of the continuous wall-start
joint position law. No Brownian/regulator lift is claimed here. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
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
local notation "Q" => actualAbsorbingLeftEqualJointDoobKernel (n := 0) X Y G R R D hNull hc₁ hk₁
  0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v 0 (fun _ => 1)

local notation "hk₂" => (by norm_num : (0 : ℝ) < 2)
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hHb" => (((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal :
  Measurable halfLineBrownianH)

open ContinuousPathHorizon

private theorem halfLineBrownianPairWallState_measurable :
    MeasurableSet (HalfLineBrownianPairWallState : Set (Fin 2 → ℝ)) :=
  (measurableSet_strictChamber 2).inter (measurableSet_scalarInteriorProduct (measurableSet_Ioi.insert 0) 2)

/-- The measurable physical upper observation, with a fixed strict fallback. -/
def halfLineBrownianPairWallUpperObservation (x₀ : HalfLineBrownianPairWallState)
    (z : HalfLineBrownianPairLive) : HalfLineBrownianPairWallState := observationIn x₀ id z.val.1

theorem measurable_halfLineBrownianPairWallUpperObservation (x₀ : HalfLineBrownianPairWallState) :
    Measurable (halfLineBrownianPairWallUpperObservation x₀) :=
  (measurable_observationIn halfLineBrownianPairWallState_measurable x₀ measurable_id).comp
    (measurable_fst.comp measurable_subtype_coe)

/-- The actual normalized fibre retains its prescribed upper coordinate. -/
theorem halfLineBrownianPairWallLink_upper (x : HalfLineBrownianPairWallState) :
    ∀ᵐ z ∂halfLineBrownianPairWallLink x, z.val.1 = x.val := by
  have hLift : Measurable (Prod.mk x.val : (Fin 1 → ℝ) → _) := measurable_const.prodMk measurable_id
  have hMap : ∀ᵐ z ∂Measure.map (Subtype.val : HalfLineBrownianPairLive → _)
      (halfLineBrownianPairWallFibreKernel x), z.1 = x.val := by
    change ∀ᵐ z ∂Measure.map Subtype.val
      (regularWeightedFibreKernel halfLineBrownianR.isOpen (measurableSet_Ioi.insert 0)
        (isClosed_unequalInterlacing 1)
        (actualPhysicalDualSpeed (Ioi 0) halfLineBrownianA halfLineBrownianB 1 1) x), z.1=x.val
    rw [map_regularWeightedFibreKernel halfLineBrownianR.isOpen (measurableSet_Ioi.insert 0)
      (isClosed_unequalInterlacing 1)
      (measurable_actualPhysicalDualSpeed R hc₁ 1) actualPhysicalDualSpeed_ne_top x]
    exact (ae_map_iff hLift.aemeasurable (p := fun z => z.1=x.val)
      (measurableSet_eq_fun measurable_fst measurable_const)).mpr (ae_of_all _ (fun _ => rfl))
  have hBase : ∀ᵐ z ∂halfLineBrownianPairWallFibreKernel x, z.val.1=x.val :=
    ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hMap
  have hh : Measurable (halfLineBrownianH ∘ (liveYProjection : HalfLineBrownianPairLive → HalfLineBrownianState)) :=
    (hHb).comp measurable_liveYProjection
  rw [halfLineBrownianPairWallLink,normalizedLink_apply _ hh]
  exact hBase.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- Actual source-fibre support for the physical upper observation. -/
theorem halfLineBrownianPairWallLink_projection (x₀ x : HalfLineBrownianPairWallState) :
    ∀ᵐ z ∂halfLineBrownianPairWallLink x, halfLineBrownianPairWallUpperObservation x₀ z=x := by
  filter_upwards [halfLineBrownianPairWallLink_upper x] with z hz
  apply Subtype.ext
  change (observationIn x₀ id z.val.1).val=x.val
  rw [hz]
  exact observationIn_coe_of_mem x₀ id x.val x.property

/-- The physical upper conditioned semigroup as a transition family. -/
def halfLineBrownianPairWallTransitions : MarkovTransitionFamily HalfLineBrownianPairWallState :=
  OneWallRegularTwoLevelStage.elapsedTransitionFamily halfLineBrownianPairWallKernel halfLineBrownianPairWallKernel_semigroup

/-- Natural-filtration upper Doob law derived from the actual joint FDDs
and normalized physical fibre. -/
theorem halfLineBrownianPairWall_upperMarkov
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x : HalfLineBrownianPairWallState)
    (Z : ℝ≥0 → Ω → HalfLineBrownianPairLive) (hZ : ∀ t, Measurable (Z t))
    (M : MarkovTransitionFamily HalfLineBrownianPairLive)
    (hMK : ∀ s t, M.kernel s t=halfLineBrownianPairWallJoint (t-s))
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z (halfLineBrownianPairWallLink x) M) :
    ν.map (fun ω => halfLineBrownianPairWallUpperObservation x (Z 0 ω))=Measure.dirac x ∧
    HasNaturalMarkovProperty ν (fun t ω => halfLineBrownianPairWallUpperObservation x (Z t ω))
      (fun t => ((measurable_halfLineBrownianPairWallUpperObservation x).comp (hZ t)).stronglyMeasurable)
      halfLineBrownianPairWallTransitions := by
  let _ : IsMarkovKernel halfLineBrownianPairWallLink := halfLineBrownianPairWallLink_isMarkov
  have hInit : HasMarkovFiniteDimensionalLaws ν Z (halfLineBrownianPairWallLink ∘ₘ Measure.dirac x) M := by
    rw [Measure.dirac_bind halfLineBrownianPairWallLink.measurable]
    exact hFDD
  exact markovFunctions_process ν (Measure.dirac x) halfLineBrownianPairWallTransitions M
    halfLineBrownianPairWallLink (halfLineBrownianPairWallUpperObservation x)
    (measurable_halfLineBrownianPairWallUpperObservation x) (halfLineBrownianPairWallLink_projection x)
    (fun s t _ => by
      change halfLineBrownianPairWallLink ∘ₖ halfLineBrownianPairWallKernel (t-s) = _
      rw [hMK]
      exact halfLineBrownianPairWall_normalizedIntertwining (t-s))
    Z hZ (fun t => ((measurable_halfLineBrownianPairWallUpperObservation x).comp (hZ t)).stronglyMeasurable) hInit

/-- Positive-time terminals are strictly interior even from physical-wall starts. -/
theorem halfLineBrownianPairWallJoint_ae_upper {t : ℝ≥0} (ht : 0<t) (z : HalfLineBrownianPairLive) :
    ∀ᵐ z' ∂halfLineBrownianPairWallJoint t z, z'.val.1 ∈ HalfLineBrownianPairState := by
  have h := (Y).actualOneWallUnequalYDoobKernel_ae_upper_strictInterior (n := 0) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
    ht 0 halfLineBrownianH hHb z
  simpa only [halfLineBrownianPairWallJoint,halfLineBrownianPairWallJointBase,
    OneWallLifetimeKernelFamily.actualOneWallUnequalYDoobKernel,fellerDoobEigenvalue,
    zero_mul,Real.exp_zero,ENNReal.ofReal_one] using h

/-- The upper observation agrees with the actual physical coordinate at
each fixed time, including the initial reflecting-wall start. -/
theorem halfLineBrownianPairWall_ae_upper_at
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x : HalfLineBrownianPairWallState)
    (Z : ℝ≥0 → Ω → HalfLineBrownianPairLive) (hZ : ∀ t, Measurable (Z t))
    (M : MarkovTransitionFamily HalfLineBrownianPairLive)
    (hMK : ∀ s t, M.kernel s t=halfLineBrownianPairWallJoint (t-s))
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z (halfLineBrownianPairWallLink x) M)
    (t : ℝ≥0) : ∀ᵐ ω ∂ν, (Z t ω).val.1 ∈ HalfLineBrownianPairWallState := by
  let _ : IsMarkovKernel halfLineBrownianPairWallLink := halfLineBrownianPairWallLink_isMarkov
  have hEvent : MeasurableSet {z : HalfLineBrownianPairLive | z.val.1 ∈ HalfLineBrownianPairWallState} :=
    (measurable_fst.comp measurable_subtype_coe) halfLineBrownianPairWallState_measurable
  apply (ae_map_iff (hZ t).aemeasurable hEvent).mp
  rcases eq_zero_or_pos t with rfl | ht
  · rw [hFDD.initial]
    filter_upwards [halfLineBrownianPairWallLink_upper x] with z hz
    exact hz ▸ x.property
  · have hAt : ν.map (Z t) = halfLineBrownianPairWallJoint t ∘ₘ halfLineBrownianPairWallLink x := by
      have he := hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
      simpa [markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,
        observedChain,hMK] using he
    rw [hAt,ae_iff]
    change ((halfLineBrownianPairWallLink x).bind (halfLineBrownianPairWallJoint t))
      {z : HalfLineBrownianPairLive | z.val.1 ∈ HalfLineBrownianPairWallState}ᶜ=0
    rw [Measure.bind_apply hEvent.compl (halfLineBrownianPairWallJoint t).aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro z
    apply ae_iff.mp
    filter_upwards [halfLineBrownianPairWallJoint_ae_upper ht z] with z' hz'
    exact ⟨hz'.1,fun i => mem_insert_of_mem 0 (hz'.2 i)⟩

/-- Continuous wall-start joint positions with the actual upper Doob law.
A regulator-bearing Brownian lift is deliberately not asserted. -/
theorem exists_halfLineBrownianPairWall_upperPositionLaw (x : HalfLineBrownianPairWallState) :
    ∃ (ν : Measure HalfLineBrownianPairWallPositionPath) (hν : IsProbabilityMeasure ν),
      letI := hν
      let Z (t : ℝ≥0) (f : HalfLineBrownianPairWallPositionPath) :=
        observationIn (halfLineBrownianPairWallStart x) id (f t)
      let U (t : ℝ≥0) (f : HalfLineBrownianPairWallPositionPath) := halfLineBrownianPairWallUpperObservation x (Z t f)
      ∃ hU : ∀ t, StronglyMeasurable (U t),
        (∀ᵐ f ∂ν, ∀ t : ℝ≥0, f t ∈ HalfLineBrownianPairLive) ∧
        ν.map (U 0)=Measure.dirac x ∧
        HasNaturalMarkovProperty ν U hU halfLineBrownianPairWallTransitions ∧
        ∀ t, ∀ᵐ f ∂ν, (U t f).val=(f t).1 := by
  obtain ⟨ν,M,hν,hMK,hPhys,hFDD⟩ := exists_halfLineBrownianPairWall_positionLaw x
  let _ : IsProbabilityMeasure ν := hν
  let Z (t : ℝ≥0) (f : HalfLineBrownianPairWallPositionPath) := observationIn (halfLineBrownianPairWallStart x) id (f t)
  have hS : MeasurableSet (HalfLineBrownianPairLive : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))) :=
    measurableSet_regularWeightedLiveCarrier measurableSet_Ioi (measurableSet_Ioi.insert 0)
      (isClosed_unequalInterlacing 1).measurableSet
  have hZ (t : ℝ≥0) : Measurable (Z t) :=
    (measurable_observationIn hS (halfLineBrownianPairWallStart x) measurable_id).comp (ContinuousMap.measurable_eval t)
  have hU (t : ℝ≥0) : StronglyMeasurable (fun f => halfLineBrownianPairWallUpperObservation x (Z t f)) :=
    ((measurable_halfLineBrownianPairWallUpperObservation x).comp (hZ t)).stronglyMeasurable
  obtain ⟨hInit,hMark⟩ := halfLineBrownianPairWall_upperMarkov ν x Z hZ M hMK hFDD
  refine ⟨ν,hν,hU,hPhys,hInit,hMark,?_⟩
  intro t
  filter_upwards [halfLineBrownianPairWall_ae_upper_at ν x Z hZ M hMK hFDD t,hPhys] with f hxt hft
  change (observationIn x id (Z t f).val.1).val=(f t).1
  exact (observationIn_coe_of_mem x id _ hxt).trans
    (congrArg Prod.fst (observationIn_coe_of_mem (halfLineBrownianPairWallStart x) id (f t) (hft t)))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
