module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BesselThreeSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobConstructedCoupling
import Mathlib.Tactic

/-! The actual rank-(1,1) continuous reflected Brownian coupling in Proposition 3.5. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {E : ScalarInteriorExhaustion (Ioi 0) 1} {W : ScalarOneWallExhaustion (Ioi 0) true 0}
  (X : LifetimeScalarKernelFamily halfLineBrownianA halfLineBrownianB E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily halfLineBrownianA halfLineBrownianB W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily halfLineBrownianA
    (fun z => deriv halfLineBrownianA z-halfLineBrownianB z) E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)

local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "hk₂" => (by norm_num : (0 : ℝ) < 2)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "hd" => (fun x (_hx : x ∈ Ioi (0 : ℝ)) => (congrFun halfLineBrownian_dualDrift x).symm)

abbrev HalfLineBrownianPath := C(ℝ≥0,ReflectedPathValues (Fin 1) (Fin 1))

local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := 0) (c := 1) (k := 1) R (fun _ => 1)
local notation "Q" => actualAbsorbingLeftEqualJointDoobKernel (n := 0) X Y G R R D hNull hc₁ hk₁
  0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v 0 (fun _ => 1)

attribute [local instance] constructedBrownianDriverMeasure_probability

/-- The printed two-particle dynamics and the BES(3) upper transition
on the same continuous probability space; no eigenrelation is postulated. -/
theorem exists_besselThree_reflectedCoupling (x : HalfLineBrownianState) :
    ∃ (ν : Measure HalfLineBrownianPath) (hν : IsProbabilityMeasure ν) (z₀ : HalfLineBrownianLive),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν halfLineBrownianA halfLineBrownianB (Ioi 0)
        (InterlacingWallIndices.equal 1) true 0 ∧
      IndepFun (fun f : HalfLineBrownianPath => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0,
        (f t).1 ∈ interlacingLiveSet {z | equalInterlaces z.1 z.2}
          (insert 0 (Ioi 0)) (insert 0 (Ioi 0)) ∧ (f t).1.1 ∈ HalfLineBrownianState) ∧
      HasCanonicalEqualInteriorCouplingLaws ν z₀ x Λ Q
        (besselThreeKernel X hNull) (halfLineBrownianReflectedKernel Y G hNull) := by
  let J := Fin 1 ⊕ Fin 1
  obtain ⟨ν,hν,z₀,hSDER,_hV,_hD,hFresh,hPhysical,hLaws⟩ :=
    actualAbsorbingLeftEqualContinuousCoupling (n := 0) X Y G R R D D hd hNull hc₁ hk₁
      0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv
      (constructedBrownianDriverMeasure J) (constructedBrownianDriver J)
      (constructedBrownianDrivers_contract J).1 (constructedCouplingDriver_measurable J)
      (constructedBrownianDrivers_iIndepFun_paths J) halfLineBrownian_upperSigma
      0 halfLineBrownian_lipschitz x 0 (fun _ => 1) measurable_const
      (fun _ => by norm_num) (halfLineBrownian_unitEigen_for_coupling Y G hNull)
      halfLineBrownian_normalizer_pos_finite
  refine ⟨ν,hν,z₀,hSDER,hFresh,hPhysical,?_⟩
  have hUpper : besselThreeKernel X hNull =
      actualAbsorbingLeftEqualUpperDoobKernel (n := 0) X R hNull hc₁ hk₁ 0 (fun _ => 1) :=
    funext (besselThreeKernel_eq_source X hNull)
  have hLower : actualAbsorbingLeftEqualLowerDoobKernel (n := 0) Y G R R D hd hNull hc₁ hk₁
      0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
      0 (fun _ => 1) = halfLineBrownianReflectedKernel Y G hNull :=
    funext (halfLineBrownianReflectedKernel_eq_source Y G hNull)
  rw [← hUpper,hLower] at hLaws
  exact hLaws

/-- The initial physical pair has the literal delta-times-uniform law. -/
theorem halfLineBrownian_initialPair {ν : Measure HalfLineBrownianPath} [IsProbabilityMeasure ν]
    {z₀ : HalfLineBrownianLive} {x : HalfLineBrownianState}
    {joint : ℝ≥0 → Kernel HalfLineBrownianLive HalfLineBrownianLive}
    {upper lower : ℝ≥0 → Kernel HalfLineBrownianState HalfLineBrownianState}
    (h : HasCanonicalEqualInteriorCouplingLaws ν z₀ x Λ joint upper lower) :
    ν.map (fun f => ((f 0).1.1 0,(f 0).1.2 0)) =
      (((halfLineBrownianH x)⁻¹ • (volume : Measure ℝ).restrict (Icc 0 (x.val 0))).map
        (Prod.mk (x.val 0))) := by
  obtain ⟨_M,hY,_hYM,_hMarkovY⟩ := h.lower_markov
  have hEval : Measurable (fun y : HalfLineBrownianState => y.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hRawY : Measurable (fun f : HalfLineBrownianPath => (f 0).1.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp (measurable_fst.comp (ContinuousMap.measurable_eval 0)))
  have hRawX : Measurable (fun f : HalfLineBrownianPath => (f 0).1.1) :=
    measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  have hm := congrArg (Measure.map (fun y : HalfLineBrownianState => y.val 0)) h.lower_initial
  rw [Measure.map_map hEval (hY 0).measurable,
    Measure.map_map hEval measurable_liveYProjection] at hm
  change ν.map (fun f => (liveYProjection (observationIn z₀ (fun z => z.1) (f 0))).val 0) =
    Measure.map (fun z : HalfLineBrownianLive => z.val.2 0) (Λ x) at hm
  have hObs : (fun f : HalfLineBrownianPath =>
      (liveYProjection (observationIn z₀ (fun z => z.1) (f 0))).val 0) =ᵐ[ν]
      (fun f => (f 0).1.2 0) :=
    (h.lower_observation 0).mono (fun f hf => congrFun hf 0)
  rw [Measure.map_congr hObs,halfLineBrownian_normalizedLink_map] at hm
  have hX : ∀ᵐ f ∂ν, (f 0).1.1 = x.val := by
    apply (ae_map_iff hRawX.aemeasurable (measurableSet_singleton x.val)).mp
    rw [h.upper_initial]
    exact (ae_dirac_iff (measurableSet_singleton x.val)).mpr (Set.mem_singleton x.val)
  calc
    _ = ν.map (fun f : HalfLineBrownianPath => (x.val 0,(f 0).1.2 0)) := by
      apply Measure.map_congr
      filter_upwards [hX] with f hf
      rw [hf]
    _ = (ν.map (fun f : HalfLineBrownianPath => (f 0).1.2 0)).map (Prod.mk (x.val 0)) :=
      (Measure.map_map (show Measurable (Prod.mk (x.val 0) : ℝ → ℝ × ℝ) from
        measurable_const.prodMk measurable_id) hRawY).symm
    _ = _ := by rw [hm]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
