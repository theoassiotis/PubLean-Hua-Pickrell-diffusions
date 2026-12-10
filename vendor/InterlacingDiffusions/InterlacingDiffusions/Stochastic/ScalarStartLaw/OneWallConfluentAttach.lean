module

public import InterlacingDiffusions.Stochastic.OneWallInitialContactReflectedAttachment
public import InterlacingDiffusions.Stochastic.InitialContactCanonicalVectorDrivers
public import InterlacingDiffusions.Stochastic.InitialContactDriverLowerIndependence
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartLowerChart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallConfluentConditionalRestart

/-! Attach the one-wall entrance at zero once each original regulator
has a finite accumulation bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_tendsto initialContactTime_antitone)
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {a b : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {isLower : Bool} {n : ℕ}

local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "NPath" => C(PositiveTime,V)
local notation "w" => InterlacingWallIndices.unequal (n+1)

/-- Bounds on both separately centered pushes of the actual restart laws
give the original one-wall equation through the common initial point. -/
theorem exists_oneWallUnequalFullLaw_of_uniform_pushBounds
    (R : ScalarDiffusionRegularOn a b I) (Dwall : ScalarRegularEndpointLimits a b I wall)
    (hLoc : IsLocallyClosed (insert wall I)) (z₀ : Live)
    (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (hβStrict : ∀ t > 0, ∀ᵐ z ∂β t, z ∈ oneWallUnequalStrictStates I wall n)
    (Q : Measure C(ℝ≥0,Pair)) (N : Measure NPath) [IsProbabilityMeasure N]
    (hView : N.map positiveTimeReflectedPositions = Q.map puncture)
    (hPhys : ∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Live)
    (M : MarkovTransitionFamily Live)
    (hLaw : HasEntranceFiniteDimensionalLaws (Q.map puncture) (observe (observationIn z₀ id) z₀) β M)
    (J : Kernel Live Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ oneWallUnequalStrictStates I wall n, OneWallUnequalJointRestartRow a b isLower z₀ z M (J z))
    (hTotal : ∀ z, ∃ q : ↥(oneWallUnequalStrictStates I wall n),
      OneWallUnequalJointRestartRow a b isLower z₀ q.val M (J z))
    (hAnchor : ∀ᵐ p ∂N, (p ⟨initialContactTime 0,initialContactTime_pos 0⟩).2 = 0)
    (hTails : ∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
      J ∘ₘ β (initialContactTime j))
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (hInit : ∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀)))
    (terminalL terminalU : Fin (n+2) → NPath → ℝ)
    (hTerminalL : ∀ i, Measurable (terminalL i)) (hTerminalU : ∀ i, Measurable (terminalU i))
    (K : Fin (n+2) → ℝ≥0∞) (hK : ∀ i, K i < ∞)
    (hBoundL : ∀ i j,
      (∫⁻ p, ENNReal.ofReal (terminalL i p-(p ⟨initialContactTime j,initialContactTime_pos j⟩).2.1 i) ∂N) ≤ K i)
    (hBoundU : ∀ i j,
      (∫⁻ p, ENNReal.ofReal (terminalU i p-(p ⟨initialContactTime j,initialContactTime_pos j⟩).2.2.1 i) ∂N) ≤ K i) :
    ∃ (P : Measure Path) (hP : IsProbabilityMeasure P),
      letI := hP
      HasCanonicalOneWallReflectedSDER P a b I w isLower wall ∧
      (∀ᵐ p ∂P, p 0 = (((fun _ => x₀),(fun _ => x₀)),0)) ∧
      iIndepFun (fun i (p : Path) => (canonicalReflectedDriver i).comp p) P ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration s) P) ∧
      IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
        (fun p => canonicalReflectedLowerRow.comp p) P ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, (p t.val).1 ∈ Live) ∧
      HasEntranceFiniteDimensionalLaws
        (P.map (fun p : Path => puncture (canonicalReflectedPair.comp p)))
        (observe (observationIn z₀ id) z₀) β M ∧
      (∀ j, P.map (shiftCentered (initialContactTime j)) = J ∘ₘ β (initialContactTime j)) := by
  let x : Pair := ((fun _ => x₀),(fun _ => x₀))
  obtain ⟨A,_,hA0,hA⟩ := exists_measurable_attach_positiveTimeReflectedPositions N Q x hView hInit
  have hLimit : ∀ᵐ p ∂N, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 x) := by
    filter_upwards [hA] with p hp
    have h := ((A p).continuous.continuousAt (x := 0)).tendsto.comp
      (tendsto_comap : Tendsto (fun t : PositiveTime => t.val) zeroGerm (𝓝 (0 : ℝ≥0)))
    rw [hA0] at h
    exact h.congr (fun t => hp t)
  have hBRow z i : IsBrownianReal (fun (t : ℝ≥0) (p : Path) => canonicalReflectedDriver i (p t)) (J z) :=
    ((hTotal z).choose_spec.sder i).choose
  have hIRow (z : Live) := (hTotal z).choose_spec.driversIndependent
  obtain ⟨μ,hμ,hB0,hBrown,hDriverRows,hAll,hStationary⟩ :=
    exists_canonicalReflectedDriverVector_mixture_law_of_brownian J z₀ hBRow hIRow
  let d := initialContactTime
  have hNoise (j : ℕ) :
      (N.map (restrictCentered ⟨d j,initialContactTime_pos j⟩)).map
        (fun p : Path => canonicalReflectedDriverVector.comp p) = μ.map (elapsedAdditive (d j)) := by
    rw [hTails,hStationary]
    exact hAll _ (hβ _ (initialContactTime_pos j))
  have hSD (j : ℕ) :
      let J := N.map (restrictCentered ⟨d j,initialContactTime_pos j⟩)
      letI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered ⟨d j,initialContactTime_pos j⟩).aemeasurable).2 inferInstance
      HasCanonicalOneWallReflectedSDER J a b I w isLower wall := by
    let : IsProbabilityMeasure (β (d j)) := hβ _ (initialContactTime_pos j)
    simpa only [d,hTails] using
      (oneWallUnequal_restartMixture_properties R Dwall hLoc z₀ M J hRows hTotal (β (d j))
        (hβStrict _ (initialContactTime_pos j))).sder
  obtain ⟨F,hF,hSDER,hInitF,hDriver,hFR⟩ :=
    exists_canonicalOneWallReflectedSDER_of_bounded_restart_pushes R w Dwall N x
      (fun _ => subset_insert wall I hx₀) hLimit d initialContactTime_antitone initialContactTime_pos
      initialContactTime_tendsto hAnchor μ hB0 hBrown hNoise hSD terminalL terminalU
      hTerminalL hTerminalU K hK hBoundL hBoundU
  let P := N.map F
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure P := hP
  have hFullInit : ∀ᵐ p ∂P, p 0 = (x,0) :=
    (ae_map_iff hF.aemeasurable (measurableSet_eq_fun
      (ContinuousMap.measurable_eval 0) measurable_const)).2 (hInitF.mono fun _ hp => hp.1)
  have hRest (j : ℕ) : P.map (shiftCentered (d j)) = J ∘ₘ β (d j) := (hFR j).trans (hTails j)
  have hVec := canonicalReflectedDriverVector_indep_of_centered_restarts P x hFullInit d
    initialContactTime_antitone initialContactTime_tendsto (by
      intro j
      let : IsProbabilityMeasure (β (d j)) := hβ _ (initialContactTime_pos j)
      rw [hRest j]
      exact (oneWallUnequal_restartMixture_properties R Dwall hLoc z₀ M J hRows hTotal (β (d j))
        (hβStrict _ (initialContactTime_pos j))).vectorIndependent)
  have hZ : ∀ᵐ p ∂P, (p 0).2.2.2 = 0 :=
    hFullInit.mono fun p hp => congrArg (fun v : V => v.2.2.2) hp
  have hLower := canonicalReflectedDriver_indep_lowerPath_of_centered_restarts P hZ d
    initialContactTime_tendsto (by
      intro j
      let : IsProbabilityMeasure (β (d j)) := hβ _ (initialContactTime_pos j)
      rw [hRest j]
      exact (oneWallUnequal_restartMixture_properties R Dwall hLoc z₀ M J hRows hTotal (β (d j))
        (hβStrict _ (initialContactTime_pos j))).lowerIndependent)
  let B (p : Path) := canonicalReflectedDriverVector.comp p
  have hBm : Measurable B := (canonicalReflectedDriverVector.continuous_postcomp (X := ℝ≥0)).measurable
  have hSame : P.map B = (J z₀).map B := hDriver.trans (hDriverRows z₀).symm
  have hInd : iIndepFun (fun i => brownianVectorCoordinate i ∘ B) P := by
    let join (p : C(ℝ≥0,Fin (n+2) → ℝ)) (i : Fin (n+2)) := brownianVectorCoordinate i p
    have hJoin : Measurable join := Measurable.of_eval measurable_brownianVectorCoordinate
    have hEach (i : Fin (n+2)) := (measurable_brownianVectorCoordinate i).comp hBm
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hEach i).aemeasurable)).mpr
    have hSource := (hIRow z₀).map_fun_eq_pi_map (fun i => (hEach i).aemeasurable)
    change P.map (join ∘ B) = _
    change (J z₀).map (join ∘ B) = _ at hSource
    rw [← Measure.map_map hJoin hBm,hSame,Measure.map_map hJoin hBm,hSource]
    congr 1
    funext i
    rw [← Measure.map_map (measurable_brownianVectorCoordinate i) hBm,← hSame,
      Measure.map_map (measurable_brownianVectorCoordinate i) hBm]
  let Read (p : Path) := puncture (canonicalReflectedPair.comp p)
  have hRead : Measurable Read := measurable_puncture.comp measurable_canonicalReflectedPositions
  have hPView : P.map Read = Q.map puncture := by
    rw [show P = N.map F from rfl,Measure.map_map hRead hF,← hView]
    apply Measure.map_congr
    filter_upwards [hInitF] with p hp
    apply ContinuousMap.ext
    intro t
    exact hp.2 t
  refine ⟨P,hP,hSDER,hFullInit,hInd,hVec,hLower,?_,?_,hRest⟩
  · exact ae_of_ae_map hRead.aemeasurable (hPView.symm ▸ hPhys)
  · change HasEntranceFiniteDimensionalLaws (P.map Read) _ _ _
    rwa [hPView]

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
