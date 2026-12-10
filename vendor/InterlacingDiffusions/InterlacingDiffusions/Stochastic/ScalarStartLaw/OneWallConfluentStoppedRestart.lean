module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallConfluentConditionalRestart
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartEstimate

/-! Uniform individual push bounds on the same stopped one-wall entrance. -/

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

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_tendsto)
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {a b : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {isLower : Bool} {n : ℕ}

local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "PPath" => C(PositiveTime,Pair)
local notation "NPath" => C(PositiveTime,V)
local notation "w" => InterlacingWallIndices.unequal (n+1)

/-- The stopped excess of one physical push is bounded by its statewise
restart estimate and the accumulated cost in the same chart. -/
theorem oneWallPositiveTimeFull_chartTerminal_pushBound
    (R : ScalarDiffusionRegularOn a b I) (Dwall : ScalarRegularEndpointLimits a b I wall)
    (hLoc : IsLocallyClosed (insert wall I)) (z₀ : Live)
    (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (hβStrict : ∀ t > 0, ∀ᵐ z ∂β t, z ∈ oneWallUnequalStrictStates I wall n)
    (P : Measure PPath) (N : Measure NPath) [IsProbabilityMeasure N]
    (hView : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (hPhys : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Live)
    (M : MarkovTransitionFamily Live) (hShift : ∀ t, entranceShiftTransitions M t = M)
    (hLaw : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) β M)
    (J : Kernel Live Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ oneWallUnequalStrictStates I wall n, OneWallUnequalJointRestartRow a b isLower z₀ z M (J z))
    (hTotal : ∀ z, ∃ q : ↥(oneWallUnequalStrictStates I wall n),
      OneWallUnequalJointRestartRow a b isLower z₀ q.val M (J z))
    (hTails : ∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
      J ∘ₘ β (initialContactTime j))
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : NPath → C(ℝ≥0,Pair))
    (hF : Measurable F) (hInit : ∀ p, 0 < sensor (F p 0))
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (s : PositiveTime) (lower : Bool) (i : Fin (n+2))
    (Bnd : ℝ≥0∞) (cost : Pair → ℝ≥0∞) (hCost : Measurable cost)
    (G : ℝ × NPath → ℝ≥0∞)
    (hG : AEMeasurable G ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N))
    (hMajor : ∀ᵐ q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N),
      q.1.toNNReal < continuousChartExit sensor T (F q.2) → cost ((q.2 (positiveTimeOfReal q.1)).1) ≤ G q)
    (hBound : ∀ z ∈ oneWallUnequalStrictStates I wall n, 0 < sensor z.val →
      (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-s.val) lower i (canonicalReflectedPositionPushPaths p)
        ∂J z) ≤ Bnd + ∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-s.val) cost
          (canonicalReflectedPositionPushPaths p) ∂J z) :
    let terminal := coincidenceChartTerminalTime sensor T hT F hInit
    (∫⁻ p, ENNReal.ofReal (physicalPushValue lower i (p (terminal p)) - physicalPushValue lower i (p s)) ∂N) ≤
      Bnd + ∫⁻ q, G q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N) := by
  intro terminal
  let Z := oneWallPositiveTimeJointObservation z₀
  let D : Set NPath := {p | s.val < (terminal p).val}
  have hRaw := oneWallPositiveTimeJointObservation_ae_physical z₀ P N hView hPhys
  obtain ⟨C,hC,hCD⟩ := exists_entranceHistory_event_ae_eq_coincidenceChartSurvival N Z
    Subtype.val measurable_subtype_coe sensor T hT F hInit hPhysical s
    (hRaw.mono fun _ hp t _ => (hp t).2)
  have hRestart := oneWallPositiveTimeFull_map_positionPush_restart R Dwall hLoc z₀ β hβ
    hβStrict P N hView hPhys M hShift hLaw J hRows hTotal hTails s C hC
  have hEq : N.restrict C = N.restrict D := Measure.restrict_congr_set hCD
  rw [hEq] at hRestart
  obtain ⟨hZm,hFDD⟩ := oneWallPositiveTimeJointObservation_fdd R.isOpen hLoc z₀ P N hView β M hLaw
  have hMarg : N.map (Z s.val) = β s.val := by simpa only [add_zero] using (hFDD s.val s.property).initial
  have hCut := hMarg.symm ▸ hβStrict s.val s.property
  have hZ : Measurable (Z s.val) := (hZm s.val).measurable
  let ν := (N.restrict D).map (Z s.val)
  have hν : ν ≤ N.map (Z s.val) := Measure.map_mono Measure.restrict_le_self hZ
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    ((measurable_continuousChartExit sensor T).comp hF)
  have hChart : ∀ᵐ z ∂ν, 0 < sensor z.val := by
    have hM : MeasurableSet {z : Live | 0 < sensor z.val} :=
      measurableSet_lt measurable_const (sensor.continuous.measurable.comp measurable_subtype_coe)
    apply (ae_map_iff hZ.aemeasurable hM).2
    filter_upwards [ae_restrict_mem hD,ae_restrict_of_ae hPhysical,ae_restrict_of_ae hRaw]
      with p hp hFp hZp
    have hSurv : s.val < continuousChartExit sensor T (F p) := hp
    have hsT : s.val < T := hSurv.trans_le (continuousChartExit_le sensor T (F p))
    have hEq := (hZp s).2.trans (hFp s).symm
    change 0 < sensor ((Z s.val p).val)
    rw [hEq]
    exact (continuousChartExit_survives_iff sensor hsT (F p)).mp hSurv s.val le_rfl
  have hMonotone (j : ℕ) (i : Fin (n+2)) :
      ∀ᵐ p ∂N, Monotone (fun t => (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩ p t).2.1 i) ∧
        Monotone (fun t => (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩ p t).2.2.1 i) := by
    let e : PositiveTime := ⟨initialContactTime j,initialContactTime_pos j⟩
    let : IsProbabilityMeasure (β e.val) := hβ e.val e.property
    have hm := oneWallUnequal_restartMixture_properties R Dwall hLoc z₀ M J hRows hTotal
      (β e.val) (hβStrict e.val e.property)
    obtain ⟨_,_,_,_,_,_,hL,hU⟩ := hm.sder i
    have he : N.map (restrictCentered e) = J ∘ₘ β e.val := hTails j
    have hh := he.symm ▸ (hL.and hU)
    exact (ae_of_ae_map (measurable_restrictCentered e).aemeasurable hh).mono
      fun _ hp => ⟨hp.1.1,hp.2.1⟩
  have hMono := (ae_monotone_punctured_push_of_centered_monotone
    N initialContactTime initialContactTime_pos initialContactTime_tendsto hMonotone).mono
      fun _ hp => hp lower i
  have hRowsBound : ∀ᵐ z ∂ν,
      (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-s.val) lower i (canonicalReflectedPositionPushPaths p) ∂J z) ≤
        Bnd + ∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-s.val) cost
          (canonicalReflectedPositionPushPaths p) ∂J z := by
    filter_upwards [hCut.filter_mono (ae_mono hν),hChart] with z hz hInside
    exact hBound z hz hInside
  exact lintegral_chartTerminal_push_excess_le_const_add_killed N sensor T hT F hF hInit hPhysical
    s J (Z s.val) hZ lower i hMono Bnd cost hCost G hG hMajor hRestart hRowsBound

/-- A common positive chart endpoint bounds both original individual pushes
uniformly along the entrance restarts. -/
theorem oneWallPositiveTimeFull_chartTerminal_uniform_pushBounds
    (R : ScalarDiffusionRegularOn a b I) (Dwall : ScalarRegularEndpointLimits a b I wall)
    (hLoc : IsLocallyClosed (insert wall I)) (z₀ : Live)
    (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (hβStrict : ∀ t > 0, ∀ᵐ z ∂β t, z ∈ oneWallUnequalStrictStates I wall n)
    (P : Measure PPath) (N : Measure NPath) [IsProbabilityMeasure N]
    (hView : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (hPhys : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Live)
    (M : MarkovTransitionFamily Live) (hShift : ∀ t, entranceShiftTransitions M t = M)
    (hLaw : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) β M)
    (J : Kernel Live Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ oneWallUnequalStrictStates I wall n, OneWallUnequalJointRestartRow a b isLower z₀ z M (J z))
    (hTotal : ∀ z, ∃ q : ↥(oneWallUnequalStrictStates I wall n),
      OneWallUnequalJointRestartRow a b isLower z₀ q.val M (J z))
    (hTails : ∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
      J ∘ₘ β (initialContactTime j))
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : NPath → C(ℝ≥0,Pair))
    (hF : Measurable F) (hInit : ∀ p, 0 < sensor (F p 0))
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (Bnd : Bool → Fin (n+2) → ℝ≥0∞) (hBnd : ∀ lower i, Bnd lower i < ∞)
    (cost : Bool → Fin (n+2) → Pair → ℝ≥0∞) (hCost : ∀ lower i, Measurable (cost lower i))
    (G : Bool → Fin (n+2) → ℝ × NPath → ℝ≥0∞)
    (hG : ∀ lower i, AEMeasurable (G lower i) ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N))
    (hGF : ∀ lower i, (∫⁻ q, G lower i q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N)) < ∞)
    (hMajor : ∀ lower i, ∀ᵐ q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N),
      q.1.toNNReal < continuousChartExit sensor T (F q.2) →
        cost lower i ((q.2 (positiveTimeOfReal q.1)).1) ≤ G lower i q)
    (hBound : ∀ lower i j, ∀ z ∈ oneWallUnequalStrictStates I wall n, 0 < sensor z.val →
      (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-initialContactTime j) lower i
        (canonicalReflectedPositionPushPaths p) ∂J z) ≤ Bnd lower i +
        ∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-initialContactTime j) (cost lower i)
          (canonicalReflectedPositionPushPaths p) ∂J z) :
    ∃ (terminalL terminalU : Fin (n+2) → NPath → ℝ) (C : Fin (n+2) → ℝ≥0∞),
      (∀ i, Measurable (terminalL i)) ∧ (∀ i, Measurable (terminalU i)) ∧ (∀ i, C i < ∞) ∧
      (∀ i j, (∫⁻ p, ENNReal.ofReal
        (terminalL i p-(p ⟨initialContactTime j,initialContactTime_pos j⟩).2.1 i) ∂N) ≤ C i) ∧
      (∀ i j, (∫⁻ p, ENNReal.ofReal
        (terminalU i p-(p ⟨initialContactTime j,initialContactTime_pos j⟩).2.2.1 i) ∂N) ≤ C i) := by
  let terminal := coincidenceChartTerminalTime sensor T hT F hInit
  let Vterm (lower : Bool) (i : Fin (n+2)) (p : NPath) := physicalPushValue lower i (p (terminal p))
  let B := (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N
  let bd (lower : Bool) (i : Fin (n+2)) := Bnd lower i + ∫⁻ q, G lower i q ∂B
  have hbd (lower : Bool) (i : Fin (n+2)) : bd lower i < ∞ := ENNReal.add_lt_top.mpr ⟨hBnd lower i,hGF lower i⟩
  let C (i : Fin (n+2)) := max (bd true i) (bd false i)
  have hTermMeas (lower : Bool) (i : Fin (n+2)) : Measurable (Vterm lower i) :=
    measurable_physicalPush_coincidenceChartTerminal sensor T hT F hF hInit lower i
  have hUniform (lower : Bool) (i : Fin (n+2)) (j : ℕ) :
      (∫⁻ p, ENNReal.ofReal (Vterm lower i p-
        physicalPushValue lower i (p ⟨initialContactTime j,initialContactTime_pos j⟩)) ∂N) ≤ bd lower i :=
    oneWallPositiveTimeFull_chartTerminal_pushBound R Dwall hLoc z₀ β hβ hβStrict P N hView
      hPhys M hShift hLaw J hRows hTotal hTails sensor T hT F hF hInit hPhysical
      ⟨initialContactTime j,initialContactTime_pos j⟩
      lower i (Bnd lower i) (cost lower i) (hCost lower i) (G lower i) (hG lower i)
      (hMajor lower i) (hBound lower i j)
  refine ⟨Vterm true,Vterm false,C,hTermMeas true,hTermMeas false,
    fun i => max_lt (hbd true i) (hbd false i),?_,?_⟩
  · intro i j
    exact (hUniform true i j).trans (le_max_left _ _)
  · intro i j
    exact (hUniform false i j).trans (le_max_right _ _)

/-- Each edge regulator admits the same interior estimate, including
the degenerate elapsed horizon. -/
theorem oneWallJointRestartRow_lintegral_stoppedEdgePush_le
    {z₀ z : Live} {M : MarkovTransitionFamily Live} {ν : Measure Path}
    (hRow : OneWallUnequalJointRestartRow a b isLower z₀ z M ν)
    (T : ℝ≥0) (l u : ℝ) (hSeg : Icc l u ⊆ I)
    (D : ℝ≥0) (hD : ∀ r ∈ Icc l u, ‖b r‖ ≤ (D : ℝ))
    (hInit : 0 < jointIntervalChartSensor l u z.val)
    (i : Fin (n+2)) (hEdge : (w).lower i = none ∨ (w).upper i = none)
    (lower : Bool) :
    (∫⁻ p, coincidenceStoppedPushPayoff (jointIntervalChartSensor l u) T lower i
      (canonicalReflectedPositionPushPaths p) ∂ν) ≤ ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ)) := by
  by_cases hT : 0 < T
  · exact hRow.edgeBound hSeg ((jointIntervalChartSensor_pos_iff l u z.val).mp hInit).1
      hT D hD i hEdge lower
  have hT₀ : T = 0 := le_antisymm (le_of_not_gt hT) bot_le
  let := hRow.probability
  obtain ⟨_,_,_,_,_,_,hL,hU⟩ := hRow.sder i
  have hZero : ∀ᵐ p ∂ν, physicalPushValue lower i (p 0) = 0 := by
    filter_upwards [hL,hU] with p hpL hpU
    cases lower
    · exact hpU.2.1
    · exact hpL.2.1
  have hLaw : ∀ᵐ p ∂ν, coincidenceStoppedPushPayoff (jointIntervalChartSensor l u) T lower i
      (canonicalReflectedPositionPushPaths p) = 0 := by
    filter_upwards [hZero] with p hp
    have hExit := continuousChartExit_le (jointIntervalChartSensor l u) T (canonicalReflectedPositions p)
    have he : continuousChartExit (jointIntervalChartSensor l u) T (canonicalReflectedPositions p) = 0 :=
      le_antisymm (hT₀ ▸ hExit) bot_le
    rw [coincidenceStoppedPushPayoff_canonicalReflectedPositionPushPaths,he,hp,ENNReal.ofReal_zero]
  rw [lintegral_congr_ae hLaw,lintegral_zero]
  exact bot_le

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
