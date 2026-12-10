module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentFullPath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualJointStartFullKernel
public import InterlacingDiffusions.Stochastic.CanonicalCoincidenceStoppedRestartTransport

/-! Condition the actual finite mixed positive-time entrance on its
earlier joint position history. Both separate physical pushes restart
with the exact canonical paths of the current strict joint state. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {a b : ℝ → ℝ} {l u : ℝ} {m : ℕ}

local notation "Pair" => (Fin m → ℝ) × (Fin m → ℝ)
local notation "Xi" => interiorStrictChamber (Ioo l u) m
local notation "Live" => EqualInitialLive (Ioo l u) m
local notation "V" => ReflectedPathValues (Fin m) (Fin m)
local notation "Path" => C(ℝ≥0,V)
local notation "PositionTail" => C(PositiveTime,Pair)
local notation "FullTail" => C(PositiveTime,V)

/-- The typed joint position readout on the continuous full entrance. -/
def finiteMixedEqualPositiveTimeJointObservation (z₀ : Live) (t : ℝ≥0) (p : FullTail) : Live :=
  observe (observationIn z₀ id) z₀ t (canonicalReflectedPair.comp p)

/-- Transfer the exact typed entrance laws from joint positions to the
same full positive-time path record. -/
theorem finiteMixedEqualPositiveTimeJointObservation_fdd
    (z₀ : Live) (P : Measure PositionTail) (N : Measure FullTail)
    (hView : N.map (fun p : FullTail => canonicalReflectedPair.comp p) = P)
    (β : ℝ≥0 → Measure Live) (M : MarkovTransitionFamily Live)
    (hLaw : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) β M) :
    (∀ t, StronglyMeasurable (finiteMixedEqualPositiveTimeJointObservation z₀ t)) ∧
      HasEntranceFiniteDimensionalLaws N (finiteMixedEqualPositiveTimeJointObservation z₀) β M := by
  let Z := finiteMixedEqualPositiveTimeJointObservation z₀
  let O := observe (observationIn z₀ id) z₀
  let view (p : FullTail) : PositionTail := canonicalReflectedPair.comp p
  have hMeas : Measurable view := canonicalReflectedPair.continuous_postcomp.measurable
  have hS : MeasurableSet (interlacingLiveSet (equalInitialWeak m) (Ioo l u) (Ioo l u)) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing m)
      isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hO (t : ℝ≥0) : Measurable (O t) :=
    measurable_observe _ (measurable_observationIn hS z₀ measurable_id) z₀ t
  have hZ (t : ℝ≥0) : Measurable (Z t) := (hO t).comp hMeas
  refine ⟨fun t => (hZ t).stronglyMeasurable,?_⟩
  intro s hs
  let Hist (p : PositionTail) (t : ℝ≥0) := O (s+t) p
  have hHist : Measurable Hist := Measurable.of_eval fun t => hO (s+t)
  have hI : IdentDistrib (Hist ∘ view) Hist N P :=
    ⟨(hHist.comp hMeas).aemeasurable,hHist.aemeasurable,
      by rw [← hView,Measure.map_map hHist hMeas]⟩
  exact hasMarkovFiniteDimensionalLaws_of_identDistrib
    (fun t => hZ (s+t)) (fun t => hO (s+t)) hI (hLaw s hs)

/-- The earlier typed joint position history gives the exact restarted
law of the future positions and both centered physical pushes. The two
regular endpoints have their finite mixed roles throughout. -/
theorem finiteMixedEqualPositiveTimeFull_map_positionPush_restart
    (E : ScalarTwoRegularExtension a b l u) (z₀ : Live)
    (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (hβStrict : ∀ t > 0, ∀ᵐ z ∂β t, z ∈ finiteMixedEqualStrictStates l u m)
    (P : Measure PositionTail) (N : Measure FullTail) [IsProbabilityMeasure N]
    (hView : N.map (fun p : FullTail => canonicalReflectedPair.comp p) = P)
    (hRaw : ∀ t : PositiveTime, (fun p => (observationIn z₀ id (p t)).val) =ᵐ[P] fun p => p t)
    (M : MarkovTransitionFamily Live) (hShift : ∀ t, entranceShiftTransitions M t = M)
    (hLaw : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) β M)
    (J : Kernel Live Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ finiteMixedEqualStrictStates l u m,
      FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac z) M (J z))
    (hTotal : ∀ z, ∃ y : ↥(finiteMixedEqualStrictStates l u m),
      FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac y.val) M (J z))
    (Q : Kernel Xi Path) [IsMarkovKernel Q]
    (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hQ : ∀ x, FiniteMixedEqualCanonicalContinuation (Q x) a b l u)
    (hTails : ∀ s : PositiveTime, N.map (restrictCentered s) = Q ∘ₘ μ s.val)
    (s : PositiveTime) (D : Set FullTail)
    (hD : MeasurableSet[entranceHistorySpace (finiteMixedEqualPositiveTimeJointObservation z₀) s.val] D) :
    ((N.restrict D).map (restrictCentered s)).map canonicalReflectedPositionPushPaths =
      (J ∘ₘ ((N.restrict D).map (finiteMixedEqualPositiveTimeJointObservation z₀ s.val))).map
        canonicalReflectedPositionPushPaths := by
  let Z := finiteMixedEqualPositiveTimeJointObservation z₀
  let C : FullTail → Path := restrictCentered s
  let O (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hC : Measurable C := measurable_restrictCentered s
  let : IsProbabilityMeasure (N.map C) := (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).2 inferInstance
  obtain ⟨hZ,hFDD⟩ := finiteMixedEqualPositiveTimeJointObservation_fdd z₀ P N hView β M hLaw
  let : IsProbabilityMeasure (N.map (Z s.val)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ s.val).aemeasurable).2 inferInstance
  have hInit : N.map (Z s.val) = β s.val := by simpa only [add_zero] using (hFDD s.val s.property).initial
  have hCut : ∀ᵐ z ∂N.map (Z s.val), z ∈ finiteMixedEqualStrictStates l u m :=
    hInit.symm ▸ hβStrict s.val s.property
  have hS : MeasurableSet (interlacingLiveSet (equalInitialWeak m) (Ioo l u) (Ioo l u)) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing m)
      isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hRecon (t : ℝ≥0) :
      Z (s.val+t) =ᵐ[N] O t ∘ canonicalReflectedPositions ∘ C := by
    apply ae_of_all
    intro p
    let st : PositiveTime := ⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩
    exact observe_pos (observationIn z₀ id) z₀ st (canonicalReflectedPair.comp p)
  have hRead (t : ℝ≥0) : (fun p => (O t (canonicalReflectedPositions (C p))).val) =ᵐ[N]
      fun p => (C p t).1 := by
    let v (p : FullTail) : PositionTail := canonicalReflectedPair.comp p
    have hv : Measurable v := canonicalReflectedPair.continuous_postcomp.measurable
    let st : PositiveTime := ⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩
    have hs := hRaw st
    rw [← hView] at hs
    exact ae_of_ae_map hv.aemeasurable hs
  have hFRows : ∀ᵐ z ∂N.map (Z s.val), HasMarkovFiniteDimensionalLaws (J z)
      (fun t => O t ∘ canonicalReflectedPositions) (Measure.dirac z) (entranceShiftTransitions M s.val) := by
    rw [hShift]
    exact hCut.mono fun z hz => (hRows z hz).jointFDD
  have hFRead : ∀ᵐ z ∂N.map (Z s.val), ∀ t,
      (fun p => (O t (canonicalReflectedPositions p)).val) =ᵐ[J z] fun p => (p t).1 :=
    hCut.mono fun z hz t => ((hRows z hz).fixedTime t).mono fun p hp =>
      observationIn_coe_of_mem z₀ id _ hp
  let : IsProbabilityMeasure (μ s.val) := hμ s.val s.property
  have hLeftAux (ν : Measure Path) (hν : IsProbabilityMeasure ν) (he : ν = Q ∘ₘ μ s.val) :
      letI := hν
      FiniteMixedEqualCanonicalContinuation ν a b l u := by
    subst ν
    exact FiniteMixedEqualCanonicalContinuation.mixture E (μ s.val) Q hQ
  have hLeft : FiniteMixedEqualCanonicalContinuation (N.map C) a b l u :=
    hLeftAux _ inferInstance (hTails s)
  have hRight : FiniteMixedEqualCanonicalContinuation (J ∘ₘ N.map (Z s.val)) a b l u :=
    FiniteMixedEqualCanonicalContinuation.mixture E (N.map (Z s.val)) J
      (fun z => (hTotal z).choose_spec.continuation)
  exact map_canonicalPositionPushPaths_restrict_of_entranceFDD N Z hZ β hβ M hFDD
    s.val s.property D hD C hC J O hO Subtype.val measurable_subtype_coe hRecon hRead hFRows hFRead
    (exists_common_measurable_finiteMixedEqualCanonicalPushPaths_readout E (N.map C) (J ∘ₘ N.map (Z s.val))
      hLeft hRight)

/-- The normalized restart is exactly the mixture of the deterministic
joint restarts over its strict lower fibre, including the original
drivers and both physical push paths. -/
theorem finiteMixedEqualNormalizedFullRestart_eq_jointMixture
    (E : ScalarTwoRegularExtension a b l u) (z₀ : Live) (M : MarkovTransitionFamily Live)
    (J : Kernel Live Path) [IsMarkovKernel J] (Q : Kernel Xi Path) [IsMarkovKernel Q]
    (Λ : Kernel Xi Live) [IsMarkovKernel Λ]
    (hStrict : ∀ x, ∀ᵐ z ∂Λ x, z ∈ finiteMixedEqualStrictStates l u m)
    (hRows : ∀ z ∈ finiteMixedEqualStrictStates l u m,
      FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac z) M (J z))
    (hTotal : ∀ z, ∃ y : ↥(finiteMixedEqualStrictStates l u m),
      FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac y.val) M (J z))
    (hNormalized : ∀ x, FiniteMixedEqualRestartRow a b z₀ x Λ M (Q x)) :
    J ∘ₖ Λ = Q := by
  have hS : MeasurableSet (interlacingLiveSet (equalInitialWeak m) (Ioo l u) (Ioo l u)) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing m)
      isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  let FullObs (t : ℝ≥0) (p : Path) := observationIn z₀ (fun q : V => q.1) (p t)
  let PosObs (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hFullObs (t : ℝ≥0) : Measurable (FullObs t) :=
    (measurable_observationIn hS z₀ measurable_fst).comp (ContinuousMap.measurable_eval t)
  have hPosObs (t : ℝ≥0) : Measurable (PosObs t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  let read : Path → C(ℝ≥0,Pair) := canonicalReflectedPositions
  have hRead : Measurable read := measurable_canonicalReflectedPositions
  apply Kernel.ext
  intro x
  rw [Kernel.comp_apply]
  let μ := J ∘ₘ Λ x
  let ν := Q x
  have hmFDD : HasMarkovFiniteDimensionalLaws μ FullObs (Λ x) M := by
    have h := hasMarkovFiniteDimensionalLaws_initialMixture (Λ x) J Kernel.id
      FullObs hFullObs M ((hStrict x).mono fun z hz => by
        simpa only [Kernel.id_apply] using (hRows z hz).jointFDD)
    simpa only [Measure.id_comp] using h
  have hνFDD : HasMarkovFiniteDimensionalLaws ν FullObs (Λ x) M := (hNormalized x).jointFDD
  let : IsProbabilityMeasure (μ.map read) :=
    (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν.map read) :=
    (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
  have hMuFixed (t : ℝ≥0) : ∀ᵐ p ∂μ, (p t).1 ∈ interlacingLiveSet (equalInitialWeak m) (Ioo l u) (Ioo l u) :=
    Measure.ae_comp_of_ae_ae ((ContinuousMap.measurable_eval t).fst hS)
      (ae_of_all _ fun z => (hTotal z).choose_spec.fixedTime t)
  have hRaw (ξ : Measure Path)
      (hFixed : ∀ t : ℝ≥0, ∀ᵐ p ∂ξ, (p t).1 ∈ interlacingLiveSet (equalInitialWeak m) (Ioo l u) (Ioo l u))
      (t : ℝ≥0) : (fun p => (PosObs t p).val) =ᵐ[ξ.map read] fun p => p t := by
    apply (ae_map_iff hRead.aemeasurable (measurableSet_eq_fun
      (measurable_subtype_coe.comp (hPosObs t)) (ContinuousMap.measurable_eval t))).mpr
    exact (hFixed t).mono fun p hp => observationIn_coe_of_mem z₀ id (p t).1 hp
  have hEq : μ.map read = ν.map read :=
    measure_eq_of_common_markovFDD_readout _ _ PosObs PosObs hPosObs hPosObs
      Subtype.val measurable_subtype_coe (hRaw μ hMuFixed) (hRaw ν (hNormalized x).fixedTime) (Λ x) M
      (hmFDD.map_base read hRead hFullObs hPosObs (fun _ _ => rfl))
      (hνFDD.map_base read hRead hFullObs hPosObs (fun _ _ => rfl))
  exact finiteMixedEqualCanonicalReflectedLaw_eq_of_position_law E μ ν
    (FiniteMixedEqualCanonicalContinuation.mixture E (Λ x) J (fun z => (hTotal z).choose_spec.continuation))
    (hNormalized x).continuation hEq

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
