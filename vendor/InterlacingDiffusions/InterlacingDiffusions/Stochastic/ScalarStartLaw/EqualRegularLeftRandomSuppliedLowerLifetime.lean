module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomSuppliedLowerStage

/-! The supplied reflected lower predeath equations identify the exact
collision-or-right-absorption lifetime and the full surviving lower path. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence

open ScalarStartLaw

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
local notation "τ" => C.jointLifetime
local notation "Y" => RandomLowerFamily.path C.lower

local notation "GJ" => C.gaps.enlargeFiltration C.lower_le

local notation "σ" => (fun z => Real.sqrt (2*a z))

variable (Yₛ : ℝ≥0 → Ω → Fin (n+1) → ℝ) (ζ : Ω → WithTop ℝ≥0)

private theorem lower_supplied_compact_time_coverage (ω : Ω) (T : ℝ≥0)
    (hLive : ∀ t ≤ T, (∀ i, Yₛ t ω i ∈ insert wall I) ∧ StrictMono (Yₛ t ω) ∧ ContinuousAt (Yₛ · ω) t) :
    ∀ᶠ j : ℕ in atTop, T < scalarInteriorHorizon j ∧ ∀ t ≤ T,
      0 < lowerSensor Yₛ (C.gaps.scale j ω) (C.charts.lower.cutoff j) t ω := by
  have hCont : ContinuousOn (Yₛ · ω) (Icc 0 T) := fun s hs => (hLive s hs.2).2.2.continuousWithinAt
  have hPhysical : ∀ᶠ j : ℕ in atTop, ∀ i : Fin (n+1), ∀ s ≤ T, Yₛ s ω i < C.charts.lower.cutoff j := by
    apply Filter.eventually_all.mpr
    intro i
    let f (s : ℝ≥0) := Yₛ s ω i
    have hf : ContinuousOn f (Icc (0 : ℝ≥0) T) := (continuous_apply i).comp_continuousOn hCont
    obtain ⟨s,hs,hMax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_isMaxOn
      (nonempty_Icc.mpr zero_le) hf
    have hCut : ∀ᶠ j : ℕ in atTop, f s < C.charts.lower.cutoff j := by
      rcases (hLive s hs.2).1 i with he | hi
      · exact Eventually.of_forall fun j => he.symm ▸ C.charts.lower.wall_gap j
      obtain ⟨m,hm⟩ := C.charts.lower.covers (Yₛ s ω i) hi
      exact (eventually_ge_atTop m).mono fun j hj => hm.trans_le (C.charts.lower.ordered m j hj)
    filter_upwards [hCut] with j hj r hr
    exact (hMax ⟨zero_le,hr⟩).trans_lt hj
  have hGaps : ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ T,
      2*C.gaps.scale j ω ≤ Yₛ s ω i.succ-Yₛ s ω i.castSucc := by
    apply Filter.eventually_all.mpr
    intro i
    let gap (s : ℝ≥0) := Yₛ s ω i.succ-Yₛ s ω i.castSucc
    have hg : ContinuousOn gap (Icc 0 T) :=
      ((continuous_apply i.succ).comp_continuousOn hCont).sub
        ((continuous_apply i.castSucc).comp_continuousOn hCont)
    obtain ⟨s,hs,hMin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_isMinOn
      (nonempty_Icc.mpr zero_le) hg
    have hPos : 0 < gap s := sub_pos.mpr ((hLive s hs.2).2.1 i.castSucc_lt_succ)
    have hGap := (C.gaps.tends_zero ω).eventually (Iio_mem_nhds (show 0 < gap s/2 by positivity))
    filter_upwards [hGap] with j hj r hr
    exact (show 2*C.gaps.scale j ω ≤ gap s by linarith).trans (hMin ⟨zero_le,hr⟩)
  obtain ⟨M,hM⟩ := scalarInteriorHorizon_covers T
  have hCap : ∀ᶠ j : ℕ in atTop, T < scalarInteriorHorizon j :=
    (eventually_ge_atTop M).mono fun _ h => hM.trans_le (scalarInteriorHorizon_monotone h)
  filter_upwards [hPhysical,hGaps,hCap] with j hP hG hT
  refine ⟨hT,fun t ht => ?_⟩
  change 0 < min _ (1-adjacentGapControl (C.gaps.scale j ω) (Yₛ t ω))
  rw [(adjacentGapControl_properties (C.gaps.scale j ω) (C.gaps.positive j ω) _).2.1 (fun i => hG i t ht),sub_zero]
  exact lt_min ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => sub_pos.mpr (hP i t ht)) zero_lt_one

/-- Matching the closed compact stages identifies the physical lower
lifetime and the supplied positions strictly before it. -/
theorem supplied_predeathLower_lifetime_eq_of_stages
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i, Yₛ t ω i ∈ insert wall I) ∧ StrictMono (Yₛ t ω) ∧ ContinuousAt (Yₛ · ω) t)
    (hStages : ∀ j, ∀ᵐ ω ∂P, ((S j).lowerCutoff ω : WithTop ℝ≥0) < ζ ω ∧
      ∀ t ≤ (S j).lowerCutoff ω, Yₛ t ω = (S j).lower.raw t ω) :
    ∀ᵐ ω ∂P, ζ ω = C.lowerLifetime ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → Yₛ t ω = Y t ω := by
  filter_upwards [hLive,ae_all_iff.mpr hStages,C.lower_comparison] with ω hL hC hCompare
  have hCover (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < ζ ω) : ∃ j, t < (S j).lowerCutoff ω := by
    obtain ⟨j,hT,hSafe⟩ := (C.lower_supplied_compact_time_coverage Yₛ ω t
      (fun s hs => hL s ((WithTop.coe_le_coe.mpr hs).trans_lt ht))).exists
    refine ⟨j,?_⟩
    by_contra! hBad
    let r := (S j).lowerCutoff ω
    let q := lowerSensor (S j).lower.raw (C.gaps.scale j ω) (C.charts.lower.cutoff j)
    have hTouch : q r ω ≤ 0 := boundedClosedExitTime_touch q (scalarInteriorHorizon j) ω
      (lowerSensor_continuous (S j).lower.raw _ _ (S j).lower.raw_continuous ω) (hBad.trans_lt hT)
    have hSame := (hC j).2 r le_rfl
    have hPositive := hSafe r hBad
    change 0 < min (Finset.univ.inf' Finset.univ_nonempty (fun i => C.charts.lower.cutoff j-Yₛ r ω i))
      (1-adjacentGapControl (C.gaps.scale j ω) (Yₛ r ω)) at hPositive
    rw [hSame] at hPositive
    exact (not_le_of_gt hPositive) hTouch
  have hSum : C.lowerLifetime ω = ⨆ j, ((S j).lowerCutoff ω : WithTop ℝ≥0) := by
    unfold lowerLifetime RandomLowerFamily.lifetime
    apply congrArg iSup
    funext j
    rw [(hCompare j).1]
  have hEq : ζ ω = C.lowerLifetime ω := by
    apply le_antisymm
    · by_contra! hShort
      obtain ⟨e,he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hShort)
      obtain ⟨j,hj⟩ := hCover e (he.trans_lt hShort)
      have hLt := (WithTop.coe_lt_coe.mpr hj).trans_le
        (le_iSup (fun k => ((S k).lowerCutoff ω : WithTop ℝ≥0)) j)
      exact (lt_irrefl (e : WithTop ℝ≥0)) ((hLt.trans_eq hSum.symm).trans_le he.symm.le)
    · rw [hSum]
      exact iSup_le fun j => (hC j).1.le
  refine ⟨hEq,fun t ht => ?_⟩
  obtain ⟨j,hj⟩ := hCover t ht
  have hClock := hj.le.trans_eq (hCompare j).1
  exact ((hC j).2 t hj.le).trans (((hCompare j).2 t
    (hClock.trans (RandomLowerFamily.stageClock_le_physical C.lower _ j ω))).1)

/-- The supplied local lower equations and their finite death trace
identify all compact lower cutoffs and the true autonomous lower clock. -/
theorem supplied_predeathLower_lifetime_eq
    (R : ScalarDiffusionRegularOn a d I) (D : ScalarRegularEndpointLimits a d I wall)
    (L : ℝ≥0) (hd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hζ : IsStoppingTime ℱ ζ) (hYa : StronglyAdapted ℱ Yₛ) (hY₀ : Yₛ 0 =ᵐ[P] y)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i, Yₛ t ω i ∈ insert wall I) ∧ StrictMono (Yₛ t ω) ∧ ContinuousAt (Yₛ · ω) t)
    (hDeath : ∀ᵐ ω ∂P, ∀ e : ℝ≥0, ζ ω = (e : WithTop ℝ≥0) →
      0 < e ∧ IsAbsorbingLeftLowerDeathTrace (I := I) Yₛ e ω)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hEq : ∀ (T : ℝ≥0) (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      ∃ U : ∀ i, OneWallPrefixEquation P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
        σ d true (fun _ => ContinuousMap.const _ wall) r,
        ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = Yₛ t ω i) :
    ∀ᵐ ω ∂P, ζ ω = C.lowerLifetime ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → Yₛ t ω = Y t ω :=
  C.supplied_predeathLower_lifetime_eq_of_stages Yₛ ζ hLive fun j =>
    C.supplied_predeathLower_stage_eq Yₛ ζ R D L hd hρ hNoise hζ hYa hY₀ hLive hDeath hNull j
      (hEq (scalarInteriorHorizon j))

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence
