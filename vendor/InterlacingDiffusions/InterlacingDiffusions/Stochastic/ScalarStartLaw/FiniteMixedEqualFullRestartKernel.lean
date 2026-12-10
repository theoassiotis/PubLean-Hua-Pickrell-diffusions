module

public import InterlacingDiffusions.Stochastic.FiniteMixedEqualCanonicalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentPositionRestarts
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualJointStateSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel

/-! The normalized finite mixed equal-size restarts give a Borel law of
the original upper stochastic equations and both physical pushes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw

/-- A normalized strict upper restart retains the actual equal-size joint
laws, upper equation, separate pushes and original Brownian vector. -/
structure FiniteMixedEqualRestartRow {l u : ℝ} {m : ℕ} (a b : ℝ → ℝ)
    (zRef : EqualInitialLive (Ioo l u) m) (x : interiorStrictChamber (Ioo l u) m)
    (Λ : Kernel (interiorStrictChamber (Ioo l u) m) (EqualInitialLive (Ioo l u) m))
    (M : MarkovTransitionFamily (EqualInitialLive (Ioo l u) m))
    (ν : Measure C(ℝ≥0,ReflectedPathValues (Fin m) (Fin m))) : Prop where
  probability : IsProbabilityMeasure ν
  continuation : letI := probability
    FiniteMixedEqualCanonicalContinuation ν a b l u
  vectorIndependent : ∀ s t : ℝ≥0, s ≤ t → Indep
    (MeasurableSpace.comap (fun p : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin m)) =>
      (p t).2.2.2-(p s).2.2.2) inferInstance) (canonicalFiltration s) ν
  driversIndependent : iIndepFun (fun (i : Fin m)
    (p : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin m))) => (canonicalReflectedDriver i).comp p) ν
  lowerIndependent : IndepFun (fun p : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin m)) =>
    canonicalReflectedDriverVector.comp p) (fun p => canonicalReflectedLowerRow.comp p) ν
  physical : ∀ᵐ p ∂ν, ∀ t : ℝ≥0,
    (p t).1 ∈ interlacingLiveSet (equalInitialWeak m) (Icc l u) (Ico l u) ∧
      (p t).1.1 ∈ interiorStrictChamber (Ioc l u) m
  fixedTime : ∀ t : ℝ≥0, ∀ᵐ p ∂ν,
    (p t).1 ∈ interlacingLiveSet (equalInitialWeak m) (Ioo l u) (Ioo l u)
  upperInitial : ν.map (fun p => (p 0).1.1) = Measure.dirac x.val
  jointFDD : HasMarkovFiniteDimensionalLaws ν
    (fun t p => observationIn zRef (fun q : ReflectedPathValues (Fin m) (Fin m) => q.1) (p t)) (Λ x) M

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

local notation "Path" => C(ℝ≥0,Values)
local notation "PositionPath" => C(ℝ≥0,Pair)
local notation "read" => canonicalReflectedPositions (ι := Fin (n+1)) (κ := Fin (n+1))

include F in
/-- Lift any checked literal finite mixed position-restart kernel to its
original full path law. The lift preserves the supplied kernel exactly. -/
theorem exists_actualFiniteMixedEqualDoobFullRestartKernel_of_positions
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    (zRef : Live) (κ : Kernel Xi PositionPath) [IsMarkovKernel κ] (M : MarkovTransitionFamily Live)
    (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (hKRaw : ∀ x t, (fun p => (observationIn zRef id (p t)).val) =ᵐ[κ x] fun p => p t)
    (hKFDD : ∀ x : Xi, HasMarkovFiniteDimensionalLaws (κ x)
      (fun t p => observationIn zRef id (p t)) (Λ h x) M) :
    ∃ Q : Kernel Xi Path, IsMarkovKernel Q ∧
      Q.map read = κ ∧ ∀ x, FiniteMixedEqualRestartRow a b zRef x (Λ h) M (Q x) := by
  let Ids := Fin (n+1) ⊕ Fin (n+1)
  let Pdrv := constructedBrownianDriverMeasure Ids
  let Bdrv := constructedBrownianDriver Ids
  let : IsProbabilityMeasure Pdrv := constructedBrownianDriverMeasure_probability _
  let FullObs (t : ℝ≥0) (p : Path) := observationIn zRef (fun q : Values => q.1) (p t)
  let PosObs (t : ℝ≥0) (p : PositionPath) := observationIn zRef id (p t)
  have hLiveM : MeasurableSet (Live : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
      isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hFullObs (t : ℝ≥0) : Measurable (FullObs t) :=
    (measurable_observationIn hLiveM zRef measurable_fst).comp (ContinuousMap.measurable_eval t)
  have hPosObs (t : ℝ≥0) : Measurable (PosObs t) :=
    (measurable_observationIn hLiveM zRef measurable_id).comp (ContinuousMap.measurable_eval t)
  have hInter (t : ℝ≥0) := actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀
    hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH t
  have hRows (x : Xi) : ∃ ν : Measure Path, FiniteMixedEqualRestartRow a b zRef x (Λ h) M ν := by
    obtain ⟨ν,hν,z,hSDER,hVec,hDriver,hInd,hGeo,hLaw⟩ := F.actualFiniteMixedEqualContinuousCoupling
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ Pdrv Bdrv
      (constructedBrownianDrivers_contract Ids).1 (constructedCouplingDriver_measurable Ids)
      (constructedBrownianDrivers_iIndepFun_paths Ids) x rate h hh hPos hEigen hH
    let := hν
    obtain ⟨M',hM',hFDD⟩ := hLaw.joint_markov
    have hM₀ : M' = M := by
      have he : M'.kernel = M.kernel := funext fun s => funext fun t => (hM' s t).trans (hM s t).symm
      cases M'
      cases M
      cases he
      rfl
    subst M'
    have hFix (t : ℝ≥0) : ∀ᵐ p ∂ν, (p t).1 ∈ Live := by
      filter_upwards [hGeo,hLaw.upper_fixedTime t,hLaw.lower_observation t] with p hp hx hy
      let old := observationIn z (fun q : Values => q.1) (p t)
      exact ⟨(hp t).1.1,hy ▸ (liveYProjection old).property.1,hx.2,
        hy ▸ (liveYProjection old).property.2⟩
    have hOld (t : ℝ≥0) :
        (fun p : Path => observationIn z (fun q : Values => q.1) (p t)) =ᵐ[ν] FullObs t := by
      filter_upwards [hFix t] with p hp
      apply Subtype.ext
      exact (observationIn_coe_of_mem z (fun q : Values => q.1) (p t) hp).trans
        (observationIn_coe_of_mem zRef (fun q : Values => q.1) (p t) hp).symm
    have hFDD' := hFDD.congr_observations hOld
    refine ⟨ν,hν,⟨hSDER,?_,?_,?_⟩,hVec,hDriver,hInd,hGeo,hFix,hLaw.upper_initial,hFDD'⟩
    · filter_upwards [hGeo] with p hp t
      exact ⟨(hp t).1.2.1,fun j => ((hp t).1.2.2.2 j).2⟩
    · intro t ht i j
      have hEval : ν.map (FullObs t) = J rate h t ∘ₘ (Λ h x) := by
        have he := hFDD' [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
        simpa [markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,
          observedChain,hM] using he
      let _ : IsMarkovKernel (Λ h) := (hInter t).1
      let _ : IsMarkovKernel (U rate h t) := (hInter t).2.1
      let _ : IsMarkovKernel (J rate h t) := (hInter t).2.2.1
      rw [← Kernel.comp_apply,← (hInter t).2.2.2,Kernel.comp_apply] at hEval
      have hSet : MeasurableSet {z : Live | z.val.1 i ≠ z.val.2 j} :=
        (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_fst.comp measurable_subtype_coe))
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_subtype_coe))).compl
      have hN : ∀ᵐ z ∂Λ h ∘ₘ (U rate h t x), z.val.1 i ≠ z.val.2 j :=
        Measure.ae_comp_of_ae_ae hSet (ae_of_all _ fun y => (ae_finiteMixedEqualNormalizedLink_strict R h y).mono fun _ hy => hy.2 i j)
      filter_upwards [ae_of_ae_map (hFullObs t).aemeasurable (hEval.symm ▸ hN),hFix t] with p hn hp
      change (observationIn zRef (fun q : Values => q.1) (p t)).val.1 i ≠ _ at hn
      rwa [observationIn_coe_of_mem zRef (fun q : Values => q.1) (p t) hp] at hn
    · intro t _ i
      exact (hFix t).mono fun _ hp => (hp.2.2.1 i).2.ne
  choose ν hν using hRows
  let (x : Xi) : IsProbabilityMeasure (ν x) := (hν x).probability
  have hRead : Measurable read := measurable_canonicalReflectedPositions
  have hPosition (x : Xi) : (ν x).map read = κ x := by
    let μ := (ν x).map read
    let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
    have hRaw (t : ℝ≥0) : (fun p => (PosObs t p).val) =ᵐ[μ] fun p => p t := by
      have hPhys : ∀ᵐ p ∂μ, p t ∈ Live :=
        (ae_map_iff hRead.aemeasurable ((ContinuousMap.measurable_eval t) hLiveM)).2 ((hν x).fixedTime t)
      exact hPhys.mono fun p hp => observationIn_coe_of_mem zRef id (p t) hp
    have hLaw : HasMarkovFiniteDimensionalLaws μ PosObs (Λ h x) M :=
      (hν x).jointFDD.map_base read hRead hFullObs hPosObs (fun _ _ => rfl)
    exact measure_eq_of_common_markovFDD_readout μ (κ x) PosObs PosObs hPosObs hPosObs
      Subtype.val measurable_subtype_coe hRaw (hKRaw x) (Λ h x) M hLaw (hKFDD x)
  have hPosMeas : Measurable (fun x => (ν x).map read) := by
    rw [funext hPosition]
    exact κ.measurable
  let Q : Kernel Xi Path := ⟨ν,measurable_finiteMixedEqualCanonicalReflectedLaw_of_position_law
    A ν (fun x => (hν x).continuation) hPosMeas⟩
  refine ⟨Q,⟨fun x => (hν x).probability⟩,?_,hν⟩
  ext x S hS
  rw [Kernel.map_apply Q hRead]
  exact congrArg (fun μ : Measure PositionPath => μ S) (hPosition x)

include F in
/-- Construct the full finite mixed equal-size Borel restart kernel
together with its checked joint position projection. -/
theorem exists_actualFiniteMixedEqualDoobFullRestartKernel
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    (xRef : Xi) (zRef : Live) :
    ∃ (Q : Kernel Xi Path) (κ : Kernel Xi PositionPath) (M : MarkovTransitionFamily Live),
      IsMarkovKernel Q ∧ IsMarkovKernel κ ∧ Q.map read = κ ∧ (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      (∀ x, FiniteMixedEqualRestartRow a b zRef x (Λ h) M (Q x)) := by
  obtain ⟨κ,M,_,hκ,hM,_,hK⟩ := F.exists_actualFiniteMixedEqualDoobPositionRestartKernel
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH xRef zRef
  let := hκ
  obtain ⟨Q,hQ,hMap,hRow⟩ := F.exists_actualFiniteMixedEqualDoobFullRestartKernel_of_positions
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH
    zRef κ M hM (fun x => (hK x).2.1) (fun x => (hK x).2.2.1)
  exact ⟨Q,κ,M,hQ,hκ,hMap,hM,hRow⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
