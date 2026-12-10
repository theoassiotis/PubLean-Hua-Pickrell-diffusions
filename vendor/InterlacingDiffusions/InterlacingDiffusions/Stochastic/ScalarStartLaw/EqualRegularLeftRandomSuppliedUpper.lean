module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomSuppliedComparison

/-! Same-basis comparison of a supplied upper prefix with the actual
moving-wall equations on the random compact stages. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence

open OneWallRegularTwoLevelStage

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
local notation "lo" => (fun j => (GJ).stoppedWall (S j).lower.raw j (C.charts.lower.cutoff j)
  (scalarInteriorHorizon j) (S j).lower.raw_continuous)
local notation "upWall" => (fun j => randomUpperWall (S j).lower GJ j (C.charts.outer.cutoff j))
local notation "w" => InterlacingWallIndices.equal (n+1)


/-- The closed cutoff itself is strictly before the true killing time. -/
theorem Glued.cutoff_strict_lt_lifetime (A : Glued C) :
    ∀ᵐ ω ∂P, ∀ j, (κ j ω : WithTop ℝ≥0) < τ ω := by
  filter_upwards [C.cutoff_lt_lower_coordinate_lifetime,
    C.lt_jointLifetime_iff_no_collision A.lifetime_eq,C.rawY_eq_path]
    with ω hL hAt hP j
  apply (hAt (κ j ω)).mpr
  refine ⟨?_,hL j⟩
  rintro ⟨t,ht,hn⟩
  exact hn ((hP j t ht) ▸ ((S j).lower_strict ω ht).injective)

variable (X : ℝ≥0 → Ω → Fin (n+1) → ℝ)

/-- The supplied path and its two original regulators agree through a
closed common reference chart whenever the lower input already agrees. -/
theorem Glued.supplied_upper_compare_stage (A : Glued C)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hInit : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hInc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → equalInterlaces (X t ω) (Y t ω))
    (j : ℕ) (U : SuppliedOneWallRankedReflectedPrefix P XB hXB ℱ hXBa hindX
      (fun z => Real.sqrt (2*a z)) b w true wall X Y (κ j)) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
      X t ω i = C.upperPath t ω i ∧
        (U.equation i).lowerPush ω t = C.upperLowerPush t ω i ∧
        (U.equation i).upperPush ω t = C.upperUpperPush t ω i := by
  let T := scalarInteriorHorizon j
  let l := C.charts.lower.cutoff j
  let r := C.charts.inner.cutoff j
  let u := C.charts.outer.cutoff j
  let S₀ := S j
  let Q (t : ℝ≥0) (ω : Ω) := r-(U.equation (Fin.last n)).path t ω
  let sensor (t : ℝ≥0) (ω : Ω) := min (S₀.sensor t ω) (Q t ω)
  let β := boundedClosedExitTime Q T
  let η := boundedClosedExitTime sensor T
  have hη (ω : Ω) : η ω = min (κ j ω) (β ω) := by
    simpa only [η,sensor,β,(S j).cutoff_eq_closedExit,min_self,S₀,T] using
      boundedClosedExitTime_min_sensor_horizon (S j).sensor Q T T ω
  have hηRef (ω : Ω) : η ω ≤ κ j ω := (hη ω).trans_le (min_le_left _ _)
  have hηSup (ω : Ω) : η ω ≤ β ω := (hη ω).trans_le (min_le_right _ _)
  have hQa : StronglyAdapted ℱ Q := fun t =>
    stronglyMeasurable_const.sub ((U.equation (Fin.last n)).adapted t)
  have hQc : ∀ᵐ ω ∂P, Continuous (Q · ω) :=
    ((U.equation (Fin.last n)).continuous_path).mono fun _ h => continuous_const.sub h
  have hSa : StronglyAdapted ℱ sensor := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((S₀.sensor_adapted t).prodMk (hQa t))
  have hSc : ∀ᵐ ω ∂P, Continuous (sensor · ω) :=
    hQc.mono fun ω h => (S₀.sensor_continuous ω).min h
  have hQ₀ : ∀ᵐ ω ∂P, 0 ≤ Q 0 ω := by
    filter_upwards [U.path_eq,hInit] with ω hp hx
    change 0 ≤ r-(U.equation (Fin.last n)).path 0 ω
    rw [hp 0 bot_le,hx]
    exact sub_nonneg.mpr (S₀.upper_init_inside _).le
  have hIncη : ∀ᵐ ω ∂P, ∀ t ≤ η ω, equalInterlaces (X t ω) (Y t ω) := by
    filter_upwards [hInc,A.cutoff_strict_lt_lifetime (C := C)] with ω h hc t ht
    exact h t ((WithTop.coe_le_coe.mpr (ht.trans (hηRef ω))).trans_lt (hc j))
  have hL (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, lo j i ω t ≤ (U.equation i).path t ω := by
    filter_upwards [hIncη,C.lowerWalls_eq_path,U.path_eq] with ω h hLo hp t ht
    have hT := ht.trans (hηRef ω)
    rw [hLo j t (hT.trans (C.cutoff_le_lowerStage j ω)) i,hp t hT i]
    exact (h t ht).1 i
  have hU (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, (U.equation i).path t ω ≤ upWall j i ω t := by
    filter_upwards [hQc,hQ₀,hIncη,C.lowerWalls_eq_path,U.path_eq] with ω hQc hQ₀ h hLo hp t ht
    change (U.equation i).path t ω ≤ randomUpperWall (S j).lower GJ j u i ω t
    by_cases hi : i = Fin.last n
    · subst i
      rw [randomUpperWall_last,ContinuousMap.const_apply]
      have hpos := closedExit_sensor_nonneg_through Q T ω hQc hQ₀ t (ht.trans (hηSup ω))
      exact (sub_nonneg.mp hpos).trans (C.charts.inner_lt_outer j).le
    obtain ⟨k,hk⟩ := all_ranked_except_last i hi
    have hT := ht.trans (hηRef ω)
    rw [randomUpperWall_of_rank _ _ _ _ hk,hLo j t (hT.trans (C.cutoff_le_lowerStage j ω)) k,hp t hT i]
    exact (InterlacingWallIndices.equal_weak_incidence (h t ht)).2 i k hk
  have hLsup (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).lowerPush ω).measure.restrict (Iic (η ω)),
      (U.equation i).path t ω = lo j i ω t := by
    filter_upwards [U.lower_support i,U.path_eq,C.lowerWalls_eq_path] with ω h hp hLo
    have h' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hηRef ω)) h
    filter_upwards [h',ae_restrict_mem measurableSet_Iic] with t hc ht
    rcases hc with ⟨hc,_⟩ | ⟨k,hk,he⟩
    · simp [physicalLower,InterlacingWallIndices.equal_lower] at hc
    have hik : i = k := Option.some.inj hk
    subst k
    have hT := ht.trans (hηRef ω)
    rw [hp t hT i,hLo j t (hT.trans (C.cutoff_le_lowerStage j ω)) i]
    exact he
  have hUsup (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).upperPush ω).measure.restrict (Iic (η ω)),
      (U.equation i).path t ω = upWall j i ω t := by
    filter_upwards [U.upper_support i,U.path_eq,C.lowerWalls_eq_path] with ω h hp hLo
    have h' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hηRef ω)) h
    filter_upwards [h',ae_restrict_mem measurableSet_Iic] with t hc ht
    rcases hc with ⟨hc,_⟩ | ⟨k,hk,he⟩
    · simp [physicalUpper] at hc
    have hT := ht.trans (hηRef ω)
    change (U.equation i).path t ω = randomUpperWall (S j).lower GJ j u i ω t
    rw [randomUpperWall_of_rank _ _ _ _ hk,hp t hT i,hLo j t (hT.trans (C.cutoff_le_lowerStage j ω)) k]
    exact he
  have hLoBox (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) : wall ≤ lo j i ω t :=
    (randomLowerWall_domain (S j).lower GJ j i ω t).1
  have hUpBox (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) : upWall j i ω t ≤ u := by
    change randomUpperWall (S j).lower GJ j u i ω t ≤ u
    by_cases hi : i = Fin.last n
    · subst i
      rw [randomUpperWall_last,ContinuousMap.const_apply]
    obtain ⟨k,hk⟩ := all_ranked_except_last i hi
    rw [randomUpperWall_of_rank _ _ _ _ hk]
    exact (randomLowerWall_domain (S j).lower GJ j k ω t).2.trans
      ((C.charts.lower_lt_inner j).trans (C.charts.inner_lt_outer j)).le
  obtain ⟨hbC,_,hNoiseC⟩ := D.compact_coefficients R true (C.charts.outer.wall_gap j)
    (C.charts.outer.chart_subset j) L hb hρ hNoise
  have hA (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      (S j).rawX t ω i = (U.equation i).path t ω ∧
        ((S j).upper.equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        ((S j).upper.equation i).upperPush ω t = (U.equation i).upperPush ω t := by
    let F := (C.upperPrefix j i).restrictPrefix η (Eventually.of_forall hηRef) (lo j i) (upWall j i)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let U' := (U.equation i).restrictPrefixWithSupport η (Eventually.of_forall hηRef)
      (lo j i) (upWall j i) (hL i) (hU i) (hLsup i) (hUsup i)
    apply F.path_push_unique_of_contact U' hSa hSc hρ 2
      (by simpa only [NNReal.coe_ofNat] using hNoiseC)
      (Eventually.of_forall fun ω t _ => (S j).upper.domain i ω t)
      ?_ L hbC ?_ (Eventually.of_forall fun ω t _ => C.walls_strictly_separated j i ω t)
    · filter_upwards [hL i,hU i] with ω hl hu t ht
      exact ⟨(hLoBox i ω t).trans (hl t ht),(hu t ht).trans (hUpBox i ω t)⟩
    · filter_upwards [U.path_eq,hInit] with ω hp hx
      change ((S j).upper.equation i).path 0 ω = (U.equation i).path 0 ω
      rw [(S j).upper.initial,hp 0 bot_le,hx]
  filter_upwards [ae_all_iff.mpr hA,A.patches,U.path_eq,hQc] with ω hA hp hP hQC t ht i
  have hStop : η ω = κ j ω := by
    apply le_antisymm (hηRef ω)
    by_contra! hBad
    have he : η ω = β ω := by
      rcases le_total (κ j ω) (β ω) with hle | hle
      · exact (hBad.ne ((hη ω).trans (min_eq_left hle))).elim
      · exact (hη ω).trans (min_eq_right hle)
    have hβ : β ω < T := he.symm.trans_lt (hBad.trans_le ((S j).cutoff_le_horizon ω))
    have hTouch : Q (η ω) ω ≤ 0 := by
      simpa only [he] using boundedClosedExitTime_touch Q T ω hQC hβ
    have hRecent := boundedClosedExitTime_before
      (fun t ω => r-(S j).rawX t ω (Fin.last n)) T ω (η ω)
      (hBad.trans_le ((S j).cutoff_le_upper ω))
    change r-(U.equation (Fin.last n)).path (η ω) ω ≤ 0 at hTouch
    rw [← (hA (Fin.last n) (η ω) le_rfl).1] at hTouch
    exact (not_le_of_gt hRecent) hTouch
  have hEq := hA i t (ht.trans_eq hStop.symm)
  exact ⟨(hP t ht i).symm.trans (hEq.1.symm.trans (hp j t ht i).1),
    hEq.2.1.symm.trans (hp j t ht i).2.1,hEq.2.2.symm.trans (hp j t ht i).2.2⟩

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence
