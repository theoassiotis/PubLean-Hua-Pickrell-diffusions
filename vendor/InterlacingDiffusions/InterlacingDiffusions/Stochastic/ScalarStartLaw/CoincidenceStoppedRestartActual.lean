module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointStateRestartTransport
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartEstimate

/-! At a positive cut of the actual nonregular entrance, the terminal
push bound uses only rows started in the physical survived chart and
one globally integrable killed running cost. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_tendsto)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Sset" => interlacingLiveSet (unequalInitialWeak (n+1)) I I
local notation "S" => UnequalInitialLive I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → ↥Y)
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xi) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair

variable {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
  (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
  (hEigen : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y = fellerDoobEigenvalue rate t * h y)
  (hNorm : ∀ x : interiorStrictChamber I (n+2),
    0 < kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x ∧
    kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x < ∞)

local notation "M" =>
  actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen


local notation "Path" => C(ℝ≥0,V)
local notation "PPath" => C(PositiveTime,Pair)
local notation "NPath" => C(PositiveTime,V)

include hNorm in
/-- A bounded stopped-push estimate on the actual deterministic rows of
the nonregular determinant entrance gives the same estimate for delayed
regulator increments from coincidence. The surviving states are the
literal joint states at the delay and the occupation cost uses the same
absolute chart exit. -/
theorem nonregularPositiveTimeFull_chartTerminal_pushBound
    (z₀ : S) (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (Q : Kernel Xi Path) [IsMarkovKernel Q]
    (P : Measure PPath) (N : Measure NPath) [IsProbabilityMeasure N]
    (hQSDER : ∀ x, HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1)))
    (hTails : ∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
      Q ∘ₘ μ (initialContactTime j))
    (hProject : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (hFDD : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ μ t) M)
    (hPPhys : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Sset)
    (J : Kernel S Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ nonregularUnequalStrictStates I (n+1), NonregularJointRestartRow a b z₀ z M (J z))
    (hAllRows : ∀ z, ∃ w : NonregularUnequalStrictState I (n+1), NonregularJointRestartRow a b z₀ w.val M (J z))
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : NPath → C(ℝ≥0,Pair))
    (hF : Measurable F) (hInit : ∀ p, 0 < sensor (F p 0))
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (s : PositiveTime) (lower : Bool) (i : Fin (n+2))
    (Bnd : ℝ≥0∞) (cost : Pair → ℝ≥0∞) (hCost : Measurable cost)
    (G : ℝ × NPath → ℝ≥0∞)
    (hG : AEMeasurable G ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N))
    (hMajor : ∀ᵐ q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N),
      q.1.toNNReal < continuousChartExit sensor T (F q.2) → cost ((q.2 (positiveTimeOfReal q.1)).1) ≤ G q)
    (hBound : ∀ z ∈ nonregularUnequalStrictStates I (n+1), 0 < sensor z.val →
      (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-s.val) lower i (canonicalReflectedPositionPushPaths p)
        ∂J z) ≤ Bnd + ∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-s.val) cost
          (canonicalReflectedPositionPushPaths p) ∂J z) :
    let terminal := coincidenceChartTerminalTime sensor T hT F hInit
    (∫⁻ p, ENNReal.ofReal (physicalPushValue lower i (p (terminal p)) - physicalPushValue lower i (p s)) ∂N) ≤
      Bnd + ∫⁻ q, G q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N) := by
  intro terminal
  let Z := nonregularPositiveTimeJointObservation z₀
  let D : Set NPath := {p | s.val < (terminal p).val}
  have hRaw := nonregularPositiveTimeJointObservation_ae_physical R.isOpen z₀ P N hProject hPPhys
  obtain ⟨C,hC,hCD⟩ := exists_entranceHistory_event_ae_eq_coincidenceChartSurvival N Z
    Subtype.val measurable_subtype_coe sensor T hT F hInit hPhysical s
    (hRaw.mono fun _ hp t _ => (hp t).2)
  have hLaw := nonregularPositiveTimeFull_map_positionPush_restart F₀ G₀ R hNull hc hk rate h
    hv hLower hUpper Lb K hb hρ hNoise hh hPos hEigen hNorm z₀ μ hμ Q P N hQSDER hTails hProject
    hFDD hPPhys J hRows hAllRows s C hC
  have hEq : N.restrict C = N.restrict D := Measure.restrict_congr_set hCD
  rw [hEq] at hLaw
  obtain ⟨_,hZm,_,_,_,_,_,_,_,hCut⟩ :=
    nonregularPositiveTimeFull_restartInputs F₀ G₀ R hNull hc hk rate h hv hLower hUpper
      Lb K hb hρ hNoise hh hPos hEigen hNorm z₀ μ hμ Q P N hQSDER hTails hProject hFDD hPPhys s
  have hZ : Measurable (Z s.val) := (hZm s.val).measurable
  let ν := (N.restrict D).map (Z s.val)
  have hν : ν ≤ N.map (Z s.val) := Measure.map_mono Measure.restrict_le_self hZ
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    ((measurable_continuousChartExit sensor T).comp hF)
  have hChart : ∀ᵐ z ∂ν, 0 < sensor z.val := by
    have hM : MeasurableSet {z : S | 0 < sensor z.val} :=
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
  have hRest (j : ℕ) :
      let e : PositiveTime := ⟨initialContactTime j,initialContactTime_pos j⟩
      letI : IsProbabilityMeasure (N.map (restrictCentered e)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_restrictCentered e).aemeasurable).2 inferInstance
      HasCanonicalReflectedSDER (N.map (restrictCentered e)) a b I (InterlacingWallIndices.unequal (n+1)) := by
    let : IsProbabilityMeasure (μ (initialContactTime j)) := hμ _ (initialContactTime_pos j)
    simpa only [hTails j] using hasCanonicalReflectedSDER_mixture R
      (InterlacingWallIndices.unequal (n+1)) (μ (initialContactTime j)) Q hQSDER
  have hMono := (ae_monotone_punctured_push_of_sder_restarts (InterlacingWallIndices.unequal (n+1))
    N initialContactTime initialContactTime_pos initialContactTime_tendsto hRest).mono
      fun _ hp => hp lower i
  have hRowsBound : ∀ᵐ z ∂ν,
      (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-s.val) lower i (canonicalReflectedPositionPushPaths p) ∂J z) ≤
        Bnd + ∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-s.val) cost
          (canonicalReflectedPositionPushPaths p) ∂J z := by
    filter_upwards [hCut.filter_mono (ae_mono hν),hChart] with z hz hInside
    exact hBound z hz hInside
  exact lintegral_chartTerminal_push_excess_le_const_add_killed N sensor T hT F hF hInit hPhysical
    s J (Z s.val) hZ lower i hMono Bnd cost hCost G hG hMajor hLaw hRowsBound

include hNorm in
/-- The same positive physical chart endpoint supplies both terminal
regulator functions and the finite uniform bounds required by canonical
attachment from coincidence. -/
theorem nonregularPositiveTimeFull_chartTerminal_uniform_pushBounds
    (z₀ : S) (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (Q : Kernel Xi Path) [IsMarkovKernel Q]
    (P : Measure PPath) (N : Measure NPath) [IsProbabilityMeasure N]
    (hQSDER : ∀ x, HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1)))
    (hTails : ∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
      Q ∘ₘ μ (initialContactTime j))
    (hProject : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (hFDD : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ μ t) M)
    (hPPhys : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Sset)
    (J : Kernel S Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ nonregularUnequalStrictStates I (n+1), NonregularJointRestartRow a b z₀ z M (J z))
    (hAllRows : ∀ z, ∃ w : NonregularUnequalStrictState I (n+1), NonregularJointRestartRow a b z₀ w.val M (J z))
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
    (hBound : ∀ lower i j, ∀ z ∈ nonregularUnequalStrictStates I (n+1), 0 < sensor z.val →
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
    nonregularPositiveTimeFull_chartTerminal_pushBound F₀ G₀ R hNull hc hk rate h hv
      hLower hUpper Lb K hb hρ hNoise hh hPos hEigen hNorm z₀ μ hμ Q P N hQSDER hTails hProject
      hFDD hPPhys J hRows hAllRows sensor T hT F hF hInit hPhysical ⟨initialContactTime j,initialContactTime_pos j⟩
      lower i (Bnd lower i) (cost lower i) (hCost lower i) (G lower i) (hG lower i)
      (hMajor lower i) (hBound lower i j)
  refine ⟨Vterm true,Vterm false,C,hTermMeas true,hTermMeas false,
    fun i => max_lt (hbd true i) (hbd false i),?_,?_⟩
  · intro i j
    exact (hUniform true i j).trans (le_max_left _ _)
  · intro i j
    exact (hUniform false i j).trans (le_max_right _ _)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
