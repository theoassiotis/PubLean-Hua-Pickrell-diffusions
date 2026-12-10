module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomStageConsistency
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularFellerMean

/-! The only extra compact joint cutoff is an artificial last-X upper cutoff.
The primal Feller condition eliminates it from the limit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ ℱY : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ s) P}
  {hYL : ∀ i, StronglyAdapted ℱY (YB i)}
  {hindL : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱY s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)

set_option quotPrecheck false
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "τY" => C.lowerStageClock
local notation "gapsJ" => C.gaps.enlargeFiltration C.lower_le
local notation "lo" => (fun j => (gapsJ).stoppedWall (S j).lower.raw j (C.charts.lower.cutoff j)
  (scalarInteriorHorizon j) (S j).lower.raw_continuous)
local notation "hi" => (fun j => randomUpperWall (S j).lower gapsJ j (C.charts.outer.cutoff j))

/-- The increasing limit of the genuine compact joint stages. -/
def jointLifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ j, (κ j ω : WithTop ℝ≥0)

theorem lt_jointLifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < C.jointLifetime ω ↔ ∃ j, t < κ j ω :=
  lt_iSup_iff.trans (exists_congr fun _ => WithTop.coe_lt_coe)

theorem jointLifetime_isStoppingTime : IsStoppingTime ℱ C.jointLifetime := by
  intro t
  have hset : {ω | C.jointLifetime ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (κ j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [jointLifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [hset]
  exact MeasurableSet.iInter fun j => (S j).cutoff_isStoppingTime t

theorem jointLifetime_pos (ω : Ω) : 0 < C.jointLifetime ω := by
  change ((0 : ℝ≥0) : WithTop ℝ≥0) < C.jointLifetime ω
  exact (C.lt_jointLifetime_iff ω 0).2 ⟨0,(S 0).cutoff_pos ω⟩

theorem jointLifetime_le_lower :
    ∀ᵐ ω ∂P, C.jointLifetime ω ≤ RandomLowerFamily.lifetime C.lower C.gaps ω := by
  filter_upwards [C.lower_comparison] with ω h
  apply iSup_le
  intro j
  have ht : κ j ω ≤ RandomLowerFamily.stageClock C.lower (C.gaps.scale j ω) j ω :=
    (C.cutoff_le_lowerStage j ω).trans_eq (h j).1
  exact (WithTop.coe_le_coe.mpr ht).trans
    (le_iSup (fun k => (RandomLowerFamily.stageClock C.lower (C.gaps.scale k ω) k ω : WithTop ℝ≥0)) j)

private theorem exists_barrier_clearance (R : ScalarDiffusionRegularOn a b I) (j : ℕ) :
    ∃ p q : ℝ, p ∈ I ∧ q ∈ I ∧ p < q ∧ C.charts.lower.cutoff j < p := by
  let z := C.charts.lower.cutoff j
  obtain ⟨l,q,hl,hq,hI⟩ := scalar_open_interval_margin R.isOpen (C.charts.lower.cutoff_mem j)
  let p := (z+q)/2
  have hzp : z < p := by dsimp [p,z]; linarith
  have hpq : p < q := by dsimp [p,z]; linarith
  exact ⟨p,q,hI ⟨(hl.trans hzp).le,hpq.le⟩,hI ⟨(hl.trans hq).le,le_rfl⟩,hpq,hzp⟩

private theorem bounded_mean_last_upper (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) {k v p q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (j : ℕ) (hclear : C.charts.lower.cutoff j < p) :
    let f := fellerCutoffTest a b c k v p q false
    let Z (m : ℕ) (ω : Ω) := (S m).rawX (min (κ m ω) (τY j ω)) ω (Fin.last n)
    ∃ M : ℝ, ∀ m, Integrable (fun ω => f (Z m ω)) P ∧ (∫ ω, f (Z m ω) ∂P) ≤ M := by
  let qY (t : ℝ≥0) (ω : Ω) :=
    lowerSensor (S j).lower.raw (C.gaps.scale j ω) (C.charts.lower.cutoff j) t ω
  have hqYa : StronglyAdapted ℱ qY := by
    intro t
    exact (adapted_initial_nat_select (gapsJ).index (gapsJ).measurable_index
      (fun q => lowerSensor (S j).lower.raw (initialGapScale (q+j)) (C.charts.lower.cutoff j))
      (fun q => (lowerSensor_adapted (S j).lower.raw (initialGapScale (q+j))
        (C.charts.lower.cutoff j) ℱ (S j).lower.raw_adapted).adapted) t).stronglyMeasurable
  let Q (m : ℕ) (t : ℝ≥0) (ω : Ω) := min ((S m).sensor t ω) (qY t ω)
  let T (m : ℕ) := min (scalarInteriorHorizon m) (scalarInteriorHorizon j)
  have hClock (m : ℕ) (ω : Ω) : boundedClosedExitTime (Q m) (T m) ω = min (κ m ω) (τY j ω) := by
    exact (boundedClosedExitTime_min_sensor_horizon (S m).sensor qY _ _ ω).trans
      (congrArg (fun z => min z (τY j ω)) (congrFun (S m).cutoff_eq_closedExit ω).symm)
  have hEval (m : ℕ) (ω : Ω) :
      min (T m) (boundedClosedExitTime (Q m) (T m) ω) = min (κ m ω) (τY j ω) :=
    (min_eq_right (boundedClosedExitTime_le (Q m) (T m) ω)).trans (hClock m ω)
  have hQa (m : ℕ) : StronglyAdapted ℱ (Q m) := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((S m).sensor_adapted t).prodMk (hqYa t))
  have hQc (m : ℕ) (ω : Ω) : Continuous (fun t => Q m t ω) :=
    ((S m).sensor_continuous ω).min (lowerSensor_continuous (S j).lower.raw (C.gaps.scale j ω)
      (C.charts.lower.cutoff j) (S j).lower.raw_continuous ω)
  have hClear (m : ℕ) : ∀ᵐ ω ∂P, ∀ s ≤ min (T m) (boundedClosedExitTime (Q m) (T m) ω),
      ((S m).rawX s ω (Fin.last n) = lo m (Fin.last n) ω s ∨
        (S m).rawX s ω (Fin.last n) = hi m (Fin.last n) ω s) → (S m).rawX s ω (Fin.last n) < p := by
    filter_upwards [C.lowerWalls_eq_path] with ω hRaw s hs hh
    rw [hEval] at hs
    have hsκ := hs.trans (min_le_left _ _)
    have hsj := hs.trans (min_le_right _ _)
    have hsm := hsκ.trans (C.cutoff_le_lowerStage m ω)
    rcases hh with hh | hh
    · rw [hh,hRaw m s hsm (Fin.last n),← hRaw j s hsj (Fin.last n)]
      exact ((randomLowerWall_domain (S j).lower gapsJ j (Fin.last n) ω s).2.trans_lt hclear)
    · change (S m).rawX s ω (Fin.last n) =
        randomUpperWall (S m).lower gapsJ m (C.charts.outer.cutoff m) (Fin.last n) ω s at hh
      rw [randomUpperWall_last,ContinuousMap.const_apply] at hh
      have hIn := ((S m).upper_mem_closedChart ω hsκ (Fin.last n)).2
      rw [hh] at hIn
      exact (not_le_of_gt (C.charts.inner_lt_outer m) hIn).elim
  have hStart (m : ℕ) : x (Fin.last n) ∈ Icc (C.charts.outer.lower m) (C.charts.outer.upper m) := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    change x (Fin.last n) ∈ Icc wall (C.charts.outer.cutoff m)
    simpa only [(S m).upper.initial] using (S m).upper.domain (Fin.last n) ω 0
  have hBound := exists_uniform_fellerCutoffTest_mean_on_regularWall_charts
    (fun m => (S m).upper.equation (Fin.last n)) C.charts.outer R D hc hk hv hp hq hpq
    ((C.charts.lower.wall_gap j).trans hclear) hStart
    (fun m => Eventually.of_forall ((S m).upper.initial (Fin.last n)))
    Q hQa (fun m => Eventually.of_forall (hQc m)) T T (fun _ => le_rfl)
    (scalarInteriorHorizon j) (fun _ => min_le_right _ _)
    (fun m => Eventually.of_forall fun ω => (hEval m ω).trans_le
      ((min_le_left _ _).trans ((S m).cutoff_le_horizon ω)))
    (fun m => Eventually.of_forall fun ω s _ => (S m).upper.domain (Fin.last n) ω s)
    hClear
  simpa only [hEval,RandomCompactStage.rawX,Bool.not_true] using hBound

/-- The primal inaccessible right endpoint prevents an earlier upper
death. The exact common joint lifetime is the lower collision or
physical absorption lifetime. -/
theorem jointLifetime_eq_lower_of_feller (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) {k v : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k v = ⊤) :
    C.jointLifetime =ᵐ[P] RandomLowerFamily.lifetime C.lower C.gaps := by
  choose p q hp hq hpq hclear using fun j => C.exists_barrier_clearance R j
  let Z (j m : ℕ) (ω : Ω) := (S m).rawX (min (κ m ω) (τY j ω)) ω (Fin.last n)
  let test (j : ℕ) := fellerCutoffTest a b c k v (p j) (q j) false
  have hMean (j : ℕ) : ∃ M : ℝ, ∀ m,
      Integrable (fun ω => test j (Z j m ω)) P ∧ (∫ ω, test j (Z j m ω) ∂P) ≤ M :=
    C.bounded_mean_last_upper R D hc hk hv (hp j) (hq j) (hpq j) j (hclear j)
  have hDiverge (j : ℕ) : Tendsto (fun m => test j (C.charts.inner.cutoff m)) atTop atTop :=
    fellerCutoffTest_tendsto C.charts.innerInterior R hc hk hv (hp j) (hq j) (hpq j) false hSigma
  have hPos (j m : ℕ) : 0 ≤ᵐ[P] fun ω => test j (Z j m ω) :=
    Eventually.of_forall fun ω => fellerCutoffTest_nonneg_on_regularWall_state (reflectLower := true)
      R hc hk hv (hpq j) ((C.charts.lower.wall_gap j).trans (hclear j))
      (C.charts.outer.chart_subset_state m ((S m).upper.domain (Fin.last n) ω _))
  have hNo (j : ℕ) := ae_not_eventually_one_cutoff_of_bounded_test_means
    (fun (_ : Unit) m ω => test j (Z j m ω))
    (fun (_ : Unit) m => test j (C.charts.inner.cutoff m))
    (fun _ => hMean j) (fun _ => hPos j) (fun _ => hDiverge j)
  filter_upwards [ae_all_iff.mpr hNo,C.lowerStageClock_ae_monotone,C.lower_comparison,
    C.jointLifetime_le_lower] with ω hNoω hLower hCompare hLe
  refine le_antisymm hLe ?_
  apply iSup_le
  intro j
  by_contra! hEarly
  rw [← (hCompare j).1] at hEarly
  apply hNoω j
  filter_upwards [eventually_ge_atTop j] with m hm
  have hPast : κ m ω < τY j ω :=
    WithTop.coe_lt_coe.mp ((le_iSup (fun n => (κ n ω : WithTop ℝ≥0)) m).trans_lt hEarly)
  have hExit := hPast.trans_le (hLower hm)
  have hHit := C.upper_hit_at_early_cutoff m ω hExit
  have he : Z j m ω = C.charts.inner.cutoff m := by
    change (S m).rawX (min (κ m ω) (τY j ω)) ω (Fin.last n) = _
    rw [min_eq_left hPast.le,hHit]
  exact ⟨(),(congrArg (test j) he).ge⟩

/-- Exact live event, including killing on collision or absorbing
right exit at the observation time itself. -/
theorem lt_jointLifetime_iff_no_collision
    (hLife : C.jointLifetime =ᵐ[P] RandomLowerFamily.lifetime C.lower C.gaps) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.jointLifetime ω ↔
      ω ∉ collisionEvent (RandomLowerFamily.path C.lower) t ∧
      ∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω := by
  filter_upwards [hLife,RandomLowerFamily.lt_lifetime_iff_no_collision C.lower C.gaps] with ω h he t
  rw [h]
  exact he t

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence
