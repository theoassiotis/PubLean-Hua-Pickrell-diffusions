module

public import InterlacingDiffusions.Stochastic.ContinuousPathLawMeasurableRaw
public import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Kernel.MarkovInitialMixture
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageMarkovTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedDoobContinuousCoupling

/-! The actual finite-mixed equal-size normalized joint position rows
form a Borel restart kernel indexed by the initial upper point. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u}
  {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "Row" => Fin (n+1) → ℝ
local notation "Pair" => Row × Row
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "Physical" => interlacingLiveSet weak (Icc l u) (Ico l u)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xphysical" => interiorStrictChamber (Ioc l u) (n+1)
local notation "Values" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1) Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "U" => actualFiniteMixedEqualUpperDoobKernel (n := n) X hlu Dᵤ hNull R L hb hρ hNoise X₀
local notation "D" => actualFiniteMixedEqualLowerDoobKernel (n := n)
  Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise

private theorem transitions_eq {S : Type*} [MeasurableSpace S] {K N : MarkovTransitionFamily S}
    (h : ∀ s t, K.kernel s t = N.kernel s t) : K = N := by
  cases K with | mk k _ _ _ =>
  cases N with | mk j _ _ _ =>
  have he : k = j := funext fun s => funext fun t => h s t
  cases he
  rfl

include F in
/-- Every actual normalized strict upper start supplies a continuous
finite-mixed position restart. The typed joint and upper observations
agree with the raw positions at each deterministic observation time. -/
theorem exists_actualFiniteMixedEqualDoobPositionRestartKernel
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    (xRef : Xi) (zRef : Live) :
    let JObs (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn zRef id (p t)
    let XObs (x : Xi) (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn x Prod.fst (p t)
    ∃ (κ : Kernel Xi C(ℝ≥0,Pair)) (M : MarkovTransitionFamily Live) (N : MarkovTransitionFamily Xi),
      IsMarkovKernel κ ∧
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      (∀ s t, N.kernel s t = U rate h (t-s)) ∧
      ∀ x : Xi,
        (∀ᵐ p ∂κ x, ∀ t, p t ∈ Physical ∧ (p t).1 ∈ Xphysical) ∧
        (∀ t, (fun p => (JObs t p).val) =ᵐ[κ x] fun p => p t) ∧
        HasMarkovFiniteDimensionalLaws (κ x) JObs (Λ h x) M ∧
        (∀ t, (fun p => (XObs x t p).val) =ᵐ[κ x] fun p => (p t).1) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (XObs x) (Measure.dirac x) N := by
  intro JObs XObs
  let Ids := Fin (n+1) ⊕ Fin (n+1)
  let Pdrv := constructedBrownianDriverMeasure Ids
  let Bdrv := constructedBrownianDriver Ids
  let : IsProbabilityMeasure Pdrv := constructedBrownianDriverMeasure_probability _
  have hExists (x : Xi) : ∃ ν : Measure C(ℝ≥0,Values), IsProbabilityMeasure ν ∧ ∃ z : Live,
      (∀ᵐ p ∂ν, ∀ t, (p t).1 ∈ Physical ∧ (p t).1.1 ∈ Xphysical) ∧
      HasCanonicalEqualInteriorCouplingLaws ν z x (Λ h) (J rate h) (U rate h) (D rate h) := by
    obtain ⟨ν,hν,z,_,_,_,_,hGeom,hLaw⟩ := F.actualFiniteMixedEqualContinuousCoupling
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ Pdrv Bdrv
      (constructedBrownianDrivers_contract Ids).1 (constructedCouplingDriver_measurable Ids)
      (constructedBrownianDrivers_iIndepFun_paths Ids) x rate h hh hPos hEigen hH
    exact ⟨ν,hν,z,hGeom,hLaw⟩
  choose ν hν z hGeo hLaw using hExists
  let (x : Xi) : IsProbabilityMeasure (ν x) := hν x
  choose M hMK hMJ using fun x => (hLaw x).joint_markov
  choose N hNX hNK hNI hNN hNR using fun x => (hLaw x).upper_markov
  have hMEq (x : Xi) : M x = M xRef :=
    transitions_eq fun s t => (hMK x s t).trans (hMK xRef s t).symm
  have hNEq (x : Xi) : N x = N xRef :=
    transitions_eq fun s t => (hNK x s t).trans (hNK xRef s t).symm
  let proj : C(Values,Pair) := ⟨Prod.fst,continuous_fst⟩
  let T (p : C(ℝ≥0,Values)) := proj.comp p
  have hTm : Measurable T := (proj.continuous_postcomp (X := ℝ≥0)).measurable
  let μ (x : Xi) := (ν x).map T
  let (x : Xi) : IsProbabilityMeasure (μ x) :=
    (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 (hν x)
  have hLiveM : MeasurableSet (Live : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
      isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hXM : MeasurableSet (Xi : Set Row) := (isOpen_interiorStrictChamber isOpen_Ioo _).measurableSet
  have hJm (t : ℝ≥0) : Measurable (JObs t) :=
    (measurable_observationIn hLiveM zRef measurable_id).comp (ContinuousMap.measurable_eval t)
  have hXObsM (x : Xi) (t : ℝ≥0) : Measurable (XObs x t) :=
    (measurable_observationIn hXM x measurable_fst).comp (ContinuousMap.measurable_eval t)
  have hFix (x : Xi) (t : ℝ≥0) : ∀ᵐ f ∂ν x, (f t).1 ∈ Live := by
    filter_upwards [hGeo x,(hLaw x).upper_fixedTime t,(hLaw x).lower_observation t] with f hf hu hl
    let old := observationIn (z x) (fun q : Values => q.1) (f t)
    exact ⟨(hf t).1.1,hl ▸ (liveYProjection old).property.1,hu.2,
      hl ▸ (liveYProjection old).property.2⟩
  have hRaw (x : Xi) (t : ℝ≥0) : (fun p => (JObs t p).val) =ᵐ[μ x] fun p => p t := by
    apply (ae_map_iff hTm.aemeasurable
      (measurableSet_eq_fun (measurable_subtype_coe.comp (hJm t)) (ContinuousMap.measurable_eval t))).2
    exact (hFix x t).mono fun f hf => observationIn_coe_of_mem zRef id (f t).1 hf
  have hXF (x : Xi) (t : ℝ≥0) : (fun p => (XObs x t p).val) =ᵐ[μ x] fun p => (p t).1 := by
    apply (ae_map_iff hTm.aemeasurable (measurableSet_eq_fun
      (measurable_subtype_coe.comp (hXObsM x t))
      (measurable_fst.comp (ContinuousMap.measurable_eval t)))).2
    exact ((hLaw x).upper_fixedTime t).mono fun f hf => observationIn_coe_of_mem x Prod.fst (f t).1 hf
  have hJoint (x : Xi) : HasMarkovFiniteDimensionalLaws (μ x) JObs (Λ h x) (M xRef) := by
    let Obs (t : ℝ≥0) (f : C(ℝ≥0,Values)) := observationIn zRef (fun q : Values => q.1) (f t)
    have hObs (t : ℝ≥0) :
        (fun f : C(ℝ≥0,Values) => observationIn (z x) (fun q : Values => q.1) (f t)) =ᵐ[ν x] Obs t := by
      filter_upwards [hFix x t] with f hf
      apply Subtype.ext
      exact (observationIn_coe_of_mem (z x) (fun q : Values => q.1) (f t) hf).trans
        (observationIn_coe_of_mem zRef (fun q : Values => q.1) (f t) hf).symm
    have h := (hMJ x).congr_observations hObs
    rw [hMEq x] at h
    exact h.map_base T hTm (fun t => (hJm t).comp hTm) hJm (fun _ _ => rfl)
  have hUpper (x : Xi) : HasMarkovFiniteDimensionalLaws (μ x) (XObs x) (Measure.dirac x) (N xRef) := by
    have h := hasMarkovFiniteDimensionalLaws_of_natural_markov (ν x) _ (hNX x) (N x) (hNN x)
    rw [hNI x,hNEq x] at h
    have he (t : ℝ≥0) :
        (fun f : C(ℝ≥0,Values) => physicalUpperProjection x
          (observationIn (z x) (fun q : Values => q.1) (f t))) =ᵐ[ν x] XObs x t ∘ T := by
      filter_upwards [hNR x t,(hLaw x).upper_fixedTime t] with f hf hg
      apply Subtype.ext
      exact hf.trans (observationIn_coe_of_mem x Prod.fst (f t).1 hg).symm
    exact (h.congr_observations he).map_base T hTm (fun t => (hXObsM x t).comp hTm) (hXObsM x)
      (fun _ _ => rfl)
  have hMeas : Measurable μ := measurable_continuousPathLaw_of_markovFDD_observation_ae
    μ (Λ h) (M xRef) Subtype.val measurable_subtype_coe (fun _ => JObs)
    (fun _ => hJm) hRaw hJoint
  let κ : Kernel Xi C(ℝ≥0,Pair) := ⟨μ,hMeas⟩
  refine ⟨κ,M xRef,N xRef,⟨fun x => inferInstanceAs (IsProbabilityMeasure (μ x))⟩,
    hMK xRef,hNK xRef,fun x => ⟨?_,hRaw x,hJoint x,hXF x,hUpper x⟩⟩
  have h1 : IsLocallyClosed (Physical : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_equalInterlacing (n+1))
      isClosed_Icc.isLocallyClosed (isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed)
  have hClosed : IsClosed (scalarInteriorProduct (Iic u) (n+1)) := by
    simp only [scalarInteriorProduct,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Iic.preimage (continuous_apply i)
  have hEq : scalarInteriorProduct (Ioc l u) (n+1) =
      scalarInteriorProduct (Ioi l) (n+1) ∩ scalarInteriorProduct (Iic u) (n+1) := by
    ext z
    simp only [scalarInteriorProduct,mem_ofPred_eq,mem_inter_iff,mem_Ioc,mem_Ioi,mem_Iic,forall_and]
  have h2 : IsLocallyClosed (Xphysical : Set Row) := by
    unfold interiorStrictChamber
    rw [hEq]
    exact (isOpen_strictChamber (n+1)).isLocallyClosed.inter
      ((isOpen_scalarInteriorProduct isOpen_Ioi _).isLocallyClosed.inter hClosed.isLocallyClosed)
  have hS : IsLocallyClosed ((Physical : Set Pair) ∩ Prod.fst ⁻¹' (Xphysical : Set Row)) :=
    h1.inter (h2.preimage continuous_fst)
  exact (ae_map_iff hTm.aemeasurable
    (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hS)).2 (hGeo x)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
