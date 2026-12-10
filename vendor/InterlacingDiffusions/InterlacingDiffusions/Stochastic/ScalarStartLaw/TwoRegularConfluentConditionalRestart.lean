module

public import InterlacingDiffusions.Stochastic.CanonicalCoincidenceStoppedRestartTransport
public import InterlacingDiffusions.Stochastic.TwoRegularPositiveTimeCanonicalLaw
public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentRestartMixture

/-! Conditional joint-state restart of the original two-wall positions
and individual regulators, including restriction to earlier events. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw ScalarTwoRegularSiegmundFamily ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_tendsto)
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}

local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "PPath" => C(PositiveTime,Pair)
local notation "NPath" => C(PositiveTime,V)
local notation "w" => InterlacingWallIndices.unequal (n+1)

/-- Read the genuine positive-time observation from the full canonical record. -/
def twoRegularPositiveTimeJointObservation (z₀ : Live) (t : ℝ≥0) (p : NPath) : Live :=
  observe (observationIn z₀ id) z₀ t (canonicalReflectedPair.comp p)

/-- The typed readout agrees with the physical pair at every positive time. -/
theorem twoRegularPositiveTimeJointObservation_ae_physical
    (z₀ : Live) (P : Measure PPath) (N : Measure NPath)
    (hView : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (hPhys : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Live) :
    ∀ᵐ p ∂N, ∀ t : PositiveTime,
      (p t).1 ∈ Live ∧ (twoRegularPositiveTimeJointObservation z₀ t.val p).val = (p t).1 := by
  let view (p : NPath) : PPath := canonicalReflectedPair.comp p
  have hMeas : Measurable view := canonicalReflectedPair.continuous_postcomp.measurable
  rw [← hView] at hPhys
  filter_upwards [ae_of_ae_map hMeas.aemeasurable hPhys] with p hp t
  exact ⟨hp t,by
    unfold twoRegularPositiveTimeJointObservation
    rw [observe_pos]
    exact observationIn_coe_of_mem z₀ id _ (hp t)⟩

/-- Transfer exact joint entrance distributions from the canonical position readout. -/
theorem twoRegularPositiveTimeJointObservation_fdd
    (z₀ : Live) (P : Measure PPath) (N : Measure NPath)
    (hView : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (β : ℝ≥0 → Measure Live) (M : MarkovTransitionFamily Live)
    (hLaw : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) β M) :
    (∀ t, StronglyMeasurable (twoRegularPositiveTimeJointObservation z₀ t)) ∧
      HasEntranceFiniteDimensionalLaws N (twoRegularPositiveTimeJointObservation z₀) β M := by
  let Z := twoRegularPositiveTimeJointObservation z₀
  let O := observe (observationIn z₀ id) z₀
  let view (p : NPath) : PPath := canonicalReflectedPair.comp p
  have hMeas : Measurable view := canonicalReflectedPair.continuous_postcomp.measurable
  have hS : MeasurableSet (Live : Set Pair) :=
    measurableSet_twoRegularBlockLiveCarrier (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  have hO (t : ℝ≥0) : Measurable (O t) :=
    measurable_observe _ (measurable_observationIn hS z₀ measurable_id) z₀ t
  have hZ (t : ℝ≥0) : Measurable (Z t) := (hO t).comp hMeas
  refine ⟨fun t => (hZ t).stronglyMeasurable,?_⟩
  intro e he
  let Hist (p : PPath) (t : ℝ≥0) := O (e+t) p
  have hHist : Measurable Hist := Measurable.of_eval fun t => hO (e+t)
  have hI : IdentDistrib (Hist ∘ view) Hist N P :=
    ⟨(hHist.comp hMeas).aemeasurable,hHist.aemeasurable,
      by rw [← hView,Measure.map_map hHist hMeas]⟩
  exact hasMarkovFiniteDimensionalLaws_of_identDistrib
    (fun t => hZ (e+t)) (fun t => hO (e+t)) hI (hLaw e he)

/-- Given the actual anchored full law, restricting to any event in the
earlier joint position history gives the exact mixture of its original
two-wall position and individual push paths. -/
theorem twoRegularPositiveTimeFull_map_positionPush_restart
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) (z₀ : Live)
    (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (hβStrict : ∀ t > 0, ∀ᵐ z ∂β t, z ∈ twoRegularUnequalStrictStates l u n)
    (P : Measure PPath) (N : Measure NPath) [IsProbabilityMeasure N]
    (hView : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (hPhys : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Live)
    (M : MarkovTransitionFamily Live) (hShift : ∀ t, entranceShiftTransitions M t = M)
    (hLaw : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) β M)
    (J : Kernel Live Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ twoRegularUnequalStrictStates l u n, TwoRegularUnequalJointRestartRow a b z₀ z M (J z))
    (hTotal : ∀ z, ∃ q : ↥(twoRegularUnequalStrictStates l u n),
      TwoRegularUnequalJointRestartRow a b z₀ q.val M (J z))
    (hTails : ∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
      J ∘ₘ β (initialContactTime j))
    (s : PositiveTime) (D : Set NPath)
    (hD : MeasurableSet[entranceHistorySpace (twoRegularPositiveTimeJointObservation z₀) s.val] D) :
    ((N.restrict D).map (restrictCentered s)).map canonicalReflectedPositionPushPaths =
      (J ∘ₘ ((N.restrict D).map (twoRegularPositiveTimeJointObservation z₀ s.val))).map
        canonicalReflectedPositionPushPaths := by
  let Z := twoRegularPositiveTimeJointObservation z₀
  let F : NPath → Path := restrictCentered s
  let O (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hF : Measurable F := measurable_restrictCentered s
  let : IsProbabilityMeasure (N.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  obtain ⟨hZ,hFDD⟩ := twoRegularPositiveTimeJointObservation_fdd z₀ P N hView β M hLaw
  let : IsProbabilityMeasure (N.map (Z s.val)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ s.val).aemeasurable).2 inferInstance
  have hInit : N.map (Z s.val) = β s.val := by simpa only [add_zero] using (hFDD s.val s.property).initial
  have hCut : ∀ᵐ z ∂N.map (Z s.val), z ∈ twoRegularUnequalStrictStates l u n :=
    hInit.symm ▸ hβStrict s.val s.property
  have hS : MeasurableSet (Live : Set Pair) :=
    measurableSet_twoRegularBlockLiveCarrier (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hRecon (t : ℝ≥0) :
      Z (s.val+t) =ᵐ[N] O t ∘ canonicalReflectedPositions ∘ F := by
    apply ae_of_all
    intro p
    let st : PositiveTime := ⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩
    exact observe_pos (observationIn z₀ id) z₀ st (canonicalReflectedPair.comp p)
  have hRead (t : ℝ≥0) : (fun p => (O t (canonicalReflectedPositions (F p))).val) =ᵐ[N]
      fun p => (F p t).1 := by
    filter_upwards [twoRegularPositiveTimeJointObservation_ae_physical z₀ P N hView hPhys] with p hp
    let st : PositiveTime := ⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩
    exact observationIn_coe_of_mem z₀ id _ (hp st).1
  have hFRows : ∀ᵐ z ∂N.map (Z s.val), HasMarkovFiniteDimensionalLaws (J z)
      (fun t => O t ∘ canonicalReflectedPositions) (Measure.dirac z) (entranceShiftTransitions M s.val) := by
    rw [hShift]
    exact hCut.mono fun z hz => (hRows z hz).jointFDD
  have hFRead : ∀ᵐ z ∂N.map (Z s.val), ∀ t,
      (fun p => (O t (canonicalReflectedPositions p)).val) =ᵐ[J z] fun p => (p t).1 :=
    hCut.mono fun z hz t => (hRows z hz).physical.mono fun p hp =>
      observationIn_coe_of_mem z₀ id _ (hp t)
  let Q (j : ℕ) := J ∘ₘ β (initialContactTime j)
  let (j : ℕ) : IsProbabilityMeasure (β (initialContactTime j)) := hβ _ (initialContactTime_pos j)
  let (j : ℕ) : IsProbabilityMeasure (Q j) := inferInstanceAs (IsProbabilityMeasure (J ∘ₘ β (initialContactTime j)))
  have hCont (j : ℕ) : TwoRegularCanonicalContinuation (Q j) a b l u w := by
    have H := twoRegularUnequal_restartMixture_properties E z₀ M J hRows hTotal
      (β (initialContactTime j)) (hβStrict _ (initialContactTime_pos j))
    exact ⟨H.sder,H.physical.mono (fun p hp t => ⟨(hp t).2.1,(hp t).2.2.2⟩),H.noContact,H.noWall⟩
  have hLeft : TwoRegularCanonicalContinuation (N.map F) a b l u w :=
    twoRegularCanonicalContinuation_of_anchoredTails E w initialContactTime
      initialContactTime_pos initialContactTime_tendsto N Q hCont hTails s inferInstance
  have H := twoRegularUnequal_restartMixture_properties E z₀ M J hRows hTotal (N.map (Z s.val)) hCut
  have hRight : TwoRegularCanonicalContinuation (J ∘ₘ N.map (Z s.val)) a b l u w :=
    ⟨H.sder,H.physical.mono (fun p hp t => ⟨(hp t).2.1,(hp t).2.2.2⟩),H.noContact,H.noWall⟩
  exact map_canonicalPositionPushPaths_restrict_of_entranceFDD N Z hZ β hβ M hFDD
    s.val s.property D hD F hF J O hO Subtype.val measurable_subtype_coe hRecon hRead hFRows hFRead
    (exists_common_measurable_twoRegularCanonicalPushPaths_readout E hlu w (N.map F) (J ∘ₘ N.map (Z s.val))
      hLeft.sder hRight.sder hLeft.strictLower hRight.strictLower hLeft.noContact hRight.noContact
      hLeft.noWall hRight.noWall)

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
