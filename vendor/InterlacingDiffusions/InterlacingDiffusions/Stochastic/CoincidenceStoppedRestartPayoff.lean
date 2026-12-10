module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartClock
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartPushReadout
public import InterlacingDiffusions.Stochastic.PositiveTimeCenteredPathLaw

/-! The common physical chart endpoint gives a measurable terminal
regulator. Its excess above a deterministic restart is exactly a stopped
elapsed push, and vanishes when the chart has already been left. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 420000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "PP" => C(ℝ≥0,Pair)
local notation "Path" => C(ℝ≥0,V)
local notation "Tail" => C(PositiveTime,V)
local notation "PushPair" => (ι → ℝ) × (ι → ℝ)
local notation "PushPath" => C(ℝ≥0,PushPair)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- Select the specified lower or upper regulator coordinate. -/
def physicalPushCoordinate (lower : Bool) (i : ι) : C(PushPair,ℝ) :=
  if lower then ⟨fun x => x.1 i,(continuous_apply i).comp continuous_fst⟩
  else ⟨fun x => x.2 i,(continuous_apply i).comp continuous_snd⟩

omit [Fintype ι] [Fintype κ] [Preorder κ] in
theorem physicalPushCoordinate_sub (lower : Bool) (i : ι) (x y : PushPair) :
    physicalPushCoordinate lower i (x-y) = physicalPushCoordinate lower i x-physicalPushCoordinate lower i y := by
  cases lower <;> rfl

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- The push coordinate of a full, uncentered physical record. -/
def physicalPushValue (lower : Bool) (i : ι) (v : V) : ℝ :=
  physicalPushCoordinate lower i (v.2.1,v.2.2.1)

omit [Fintype κ] [Preorder κ] in
/-- Monotonicity of each actual centered tail implies monotonicity of
the corresponding uncentered regulator on the whole punctured record. -/
theorem ae_monotone_punctured_push_of_centered_monotone
    (N : Measure Tail) (d : ℕ → ℝ≥0) (hd : ∀ j, 0 < d j)
    (hLim : Tendsto d atTop (𝓝 0))
    (hMono : ∀ j (i : ι), ∀ᵐ p ∂N,
      Monotone (fun t => (restrictCentered ⟨d j,hd j⟩ p t).2.1 i) ∧
      Monotone (fun t => (restrictCentered ⟨d j,hd j⟩ p t).2.2.1 i)) :
    ∀ᵐ p ∂N, ∀ lower i, Monotone (fun t : PositiveTime => physicalPushValue lower i (p t)) := by
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hMono j)] with p hp lower i s t hst
  obtain ⟨j,hj⟩ := (hLim.eventually (Iio_mem_nhds s.property)).exists
  let e : PositiveTime := ⟨d j,hd j⟩
  have hst' : s.val ≤ t.val := hst
  have hq : s.val-d j ≤ t.val-d j := tsub_le_tsub_right hst' _
  have hRead (r : PositiveTime) (hr : d j ≤ r.val) :
      physicalPushValue lower i (restrictCentered e p (r.val-d j)) =
        physicalPushValue lower i (p r)-physicalPushValue lower i (p e) := by
    have hTime : (⟨d j+(r.val-d j),(hd j).trans_le le_self_add⟩ : PositiveTime) = r :=
      Subtype.ext (add_tsub_cancel_of_le hr)
    cases lower <;> simp [physicalPushValue,physicalPushCoordinate,e,restrictCentered,hTime]
  have h' : physicalPushValue lower i (restrictCentered e p (s.val-d j)) ≤
      physicalPushValue lower i (restrictCentered e p (t.val-d j)) := by
    cases lower
    · exact (hp j i).2 hq
    · exact (hp j i).1 hq
  rw [hRead s hj.le,hRead t (hj.le.trans hst')] at h'
  linarith only [h']

/-- Genuine SDER restarts at delays converging to zero give monotone
individual regulators throughout the entire punctured path. -/
theorem ae_monotone_punctured_push_of_sder_restarts
    {a b : ℝ → ℝ} {I : Set ℝ} (w : InterlacingWallIndices ι κ)
    (N : Measure Tail) [IsProbabilityMeasure N]
    (d : ℕ → ℝ≥0) (hd : ∀ j, 0 < d j) (hLim : Tendsto d atTop (𝓝 0))
    (hSDER : ∀ j, letI : IsProbabilityMeasure (N.map (restrictCentered ⟨d j,hd j⟩)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_restrictCentered ⟨d j,hd j⟩).aemeasurable).2 inferInstance
      HasCanonicalReflectedSDER (N.map (restrictCentered ⟨d j,hd j⟩)) a b I w) :
    ∀ᵐ p ∂N, ∀ lower i, Monotone (fun t : PositiveTime => physicalPushValue lower i (p t)) := by
  have hMono (j : ℕ) (i : ι) : ∀ᵐ (p : Tail) ∂N,
      Monotone (fun t => (restrictCentered ⟨d j,hd j⟩ p t).2.1 i) ∧
      Monotone (fun t => (restrictCentered ⟨d j,hd j⟩ p t).2.2.1 i) := by
    obtain ⟨_,_,_,_,_,_,hL,hU⟩ := hSDER j i
    exact ((ae_of_ae_map (measurable_restrictCentered ⟨d j,hd j⟩).aemeasurable hL).and
      (ae_of_ae_map (measurable_restrictCentered ⟨d j,hd j⟩).aemeasurable hU)).mono
      fun _ hp => ⟨hp.1.1,hp.2.1⟩
  exact ae_monotone_punctured_push_of_centered_monotone N d hd hLim hMono

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- The common original-coordinate chart exit, used as a positive time
on the punctured path after attaching its position at zero. -/
def coincidenceChartTerminalTime
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : Tail → PP)
    (hInit : ∀ p, 0 < sensor (F p 0)) (p : Tail) : PositiveTime :=
  ⟨continuousChartExit sensor T (F p),continuousChartExit_pos sensor (F p) hT (hInit p)⟩

omit [Preorder κ] in
theorem measurable_coincidenceChartTerminalTime
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : Tail → PP)
    (hF : Measurable F) (hInit : ∀ p, 0 < sensor (F p 0)) :
    Measurable (coincidenceChartTerminalTime sensor T hT F hInit) :=
  ((measurable_continuousChartExit sensor T).comp hF).subtype_mk

omit [Preorder κ] in
/-- The event of reaching the restart before the common absolute chart
exit has an exact representative in the full positive joint past. -/
theorem exists_entranceHistory_event_ae_eq_coincidenceChartSurvival
    {A : Type*} [MeasurableSpace A] (N : Measure Tail) (Z : ℝ≥0 → Tail → A)
    (decode : A → Pair) (hDecode : Measurable decode)
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : Tail → PP)
    (hInit : ∀ p, 0 < sensor (F p 0))
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (s : PositiveTime) (hRead : ∀ᵐ p ∂N, ∀ t : PositiveTime, t.val ≤ s.val → decode (Z t.val p) = (p t).1) :
    ∃ C : Set Tail, MeasurableSet[entranceHistorySpace Z s.val] C ∧
      C =ᵐ[N] {p | s.val < (coincidenceChartTerminalTime sensor T hT F hInit p).val} := by
  by_cases hs : s.val < T
  · let raw (p : Tail) : C(PositiveTime,Pair) := canonicalReflectedPair.comp p
    obtain ⟨C,hC,hEq⟩ := exists_entranceHistory_event_ae_eq_puncturedChartSurvival N Z raw
      decode hDecode sensor (isOpen_Ioi (a := (0 : ℝ))) s hRead
    refine ⟨C,hC, hEq.trans ?_⟩
    filter_upwards [hPhysical] with p hp
    have hRaw : raw p = puncture (F p) := by
      apply ContinuousMap.ext
      intro t
      exact (hp t).symm
    change (raw p ∈ puncturedChartSurvival sensor (Ioi (0 : ℝ)) s) =
      (s.val < continuousChartExit sensor T (F p))
    rw [hRaw,puncturedChartSurvival_iff_lt_continuousChartExit sensor (F p) (hInit p) s hs]
  · refine ⟨∅,@MeasurableSet.empty Tail (entranceHistorySpace Z s.val),Eventually.of_forall fun p => ?_⟩
    exact propext (iff_false_intro ((continuousChartExit_le sensor T (F p)).trans (le_of_not_gt hs)).not_gt).symm

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- Nonnegative stopped readout of one individual push, with the exit
determined from the same continuous elapsed position record. -/
def coincidenceStoppedPushPayoff (sensor : C(Pair,ℝ)) (T : ℝ≥0)
    (lower : Bool) (i : ι) (p : PP × PushPath) : ℝ≥0∞ :=
  ENNReal.ofReal (physicalPushCoordinate lower i (p.2 (continuousChartExit sensor T p.1)))

omit [Preorder κ] in
@[simp] theorem coincidenceStoppedPushPayoff_canonicalReflectedPositionPushPaths
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (lower : Bool) (i : ι) (p : Path) :
    coincidenceStoppedPushPayoff sensor T lower i (Read p) = ENNReal.ofReal
      (physicalPushValue lower i (p (continuousChartExit sensor T (canonicalReflectedPositions p)))) := rfl

omit [Preorder κ] in
theorem measurable_coincidenceStoppedPushPayoff (sensor : C(Pair,ℝ)) (T : ℝ≥0)
    (lower : Bool) (i : ι) : Measurable (coincidenceStoppedPushPayoff sensor T lower i) := by
  have hEval : Measurable (fun p : PP × PushPath => p.2 (continuousChartExit sensor T p.1)) :=
    continuous_eval.measurable.comp (measurable_snd.prodMk
      ((measurable_continuousChartExit sensor T).comp measurable_fst))
  exact ENNReal.measurable_ofReal.comp ((physicalPushCoordinate lower i).continuous.measurable.comp hEval)

omit [Preorder κ] in
/-- A uniform terminal regulator is a measurable physical observation on
the original punctured law. Its values can appear in the attachment criterion. -/
theorem measurable_physicalPush_coincidenceChartTerminal
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : Tail → PP)
    (hF : Measurable F) (hInit : ∀ p, 0 < sensor (F p 0)) (lower : Bool) (i : ι) :
    Measurable (fun p : Tail => physicalPushValue lower i (p (coincidenceChartTerminalTime sensor T hT F hInit p))) := by
  have hEval := measurable_positiveTime_eval.comp
    ((measurable_coincidenceChartTerminalTime sensor T hT F hF hInit).prodMk measurable_id)
  exact ((physicalPushCoordinate lower i).continuous.measurable.comp
    (measurable_snd.fst.prodMk measurable_snd.snd.fst)).comp hEval

omit [Preorder κ] in
/-- The uniform terminal regulator excess is the stopped elapsed push
mixed against the joint restart states of paths still in the chart.
The same terminal observation works across all restart times. -/
theorem lintegral_chartTerminal_push_excess_eq_restart_mixture
    {A : Type*} [MeasurableSpace A] (N : Measure Tail)
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : Tail → PP)
    (hF : Measurable F) (hInit : ∀ p, 0 < sensor (F p 0))
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (s : PositiveTime) (J : Kernel A Path) (Z : Tail → A)
    (lower : Bool) (i : ι) (hMono : ∀ᵐ p ∂N, Monotone (fun t : PositiveTime => physicalPushValue lower i (p t))) :
    let terminal := coincidenceChartTerminalTime sensor T hT F hInit
    let D : Set Tail := {p | s.val < (terminal p).val}
    (((N.restrict D).map (restrictCentered s)).map Read =
      (J ∘ₘ ((N.restrict D).map Z)).map Read) →
    (∫⁻ p, ENNReal.ofReal (physicalPushValue lower i (p (terminal p)) - physicalPushValue lower i (p s)) ∂N) =
      ∫⁻ z, (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-s.val) lower i (Read p) ∂J z)
        ∂(N.restrict D).map Z := by
  intro terminal D hLaw
  let excess (p : Tail) := ENNReal.ofReal (physicalPushValue lower i (p (terminal p)) - physicalPushValue lower i (p s))
  let payoff := coincidenceStoppedPushPayoff sensor (T-s.val) lower i
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    ((measurable_continuousChartExit sensor T).comp hF)
  have hZero : excess =ᵐ[N.restrict Dᶜ] fun _ => 0 := by
    filter_upwards [ae_restrict_mem hD.compl,ae_restrict_of_ae hMono] with p hp hpm
    exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (hpm (le_of_not_gt hp)))
  have hTrue : excess =ᵐ[N.restrict D] fun p => payoff (Read (restrictCentered s p)) := by
    filter_upwards [ae_restrict_mem hD,ae_restrict_of_ae hPhysical] with p hp hP
    have hSurv : s.val < continuousChartExit sensor T (F p) := hp
    have hObs : canonicalReflectedPositions (restrictCentered s p) = shift s.val (F p) := by
      apply ContinuousMap.ext
      intro t
      exact (hP ⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩).symm
    have hExit := continuousChartExit_shift_eq sensor (F p) hSurv
    have hTime : (⟨s.val+(continuousChartExit sensor T (F p)-s.val),
        s.property.trans_le (show s.val ≤ s.val+(continuousChartExit sensor T (F p)-s.val) from le_self_add)⟩ :
        PositiveTime) = terminal p :=
      Subtype.ext (add_tsub_cancel_of_le hSurv.le)
    change ENNReal.ofReal (physicalPushValue lower i (p (terminal p)) - physicalPushValue lower i (p s)) =
      ENNReal.ofReal (physicalPushValue lower i (restrictCentered s p
        (continuousChartExit sensor (T-s.val) (canonicalReflectedPositions (restrictCentered s p)))))
    apply congrArg ENNReal.ofReal
    rw [hObs,hExit]
    cases lower <;> simp [physicalPushValue,physicalPushCoordinate,restrictCentered,hTime]
  calc
    (∫⁻ p, excess p ∂N) = (∫⁻ p, excess p ∂N.restrict D) + ∫⁻ p, excess p ∂N.restrict Dᶜ := by
      rw [← lintegral_add_measure,Measure.restrict_add_restrict_compl hD]
    _ = ∫⁻ p, excess p ∂N.restrict D := by rw [lintegral_congr_ae hZero,lintegral_zero,add_zero]
    _ = ∫⁻ p, payoff (Read (restrictCentered s p)) ∂N.restrict D := lintegral_congr_ae hTrue
    _ = ∫⁻ z, (∫⁻ p, payoff (Read p) ∂J z) ∂(N.restrict D).map Z :=
      lintegral_canonicalReflectedPositionPushPaths_of_map_eq (N.restrict D) (restrictCentered s)
        (measurable_restrictCentered s) _ J hLaw payoff (measurable_coincidenceStoppedPushPayoff _ _ _ _)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
