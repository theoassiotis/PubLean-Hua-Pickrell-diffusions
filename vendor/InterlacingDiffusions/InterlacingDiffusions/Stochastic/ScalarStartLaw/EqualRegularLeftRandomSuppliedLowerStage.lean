module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLowerCommonClock
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency

/-! A supplied lower path given only before death agrees with the
reflected compact source stages on the original Brownian basis. -/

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

/-- The actual finite lower death trace in (20). The physical left
reflection is live. Only the opposite endpoint or a lower gap kills. -/
def IsAbsorbingLeftLowerDeathTrace (d₀ : ℝ≥0) (ω : Ω) : Prop :=
  (∃ i : Fin (n+1), Tendsto (fun t => (Yₛ t ω i : EReal)) (𝓝[<] d₀)
    (𝓝 (scalarAbsorbingUpper I))) ∨
  ∃ i : Fin n, Tendsto (fun t => Yₛ t ω i.succ-Yₛ t ω i.castSucc) (𝓝[<] d₀) (𝓝 0)

private theorem raw_lower_sensor_escape (R : ScalarDiffusionRegularOn a d I)
    (j : ℕ) (ω : Ω) {e : ℝ≥0} (he : 0 < e)
    (hTrace : IsAbsorbingLeftLowerDeathTrace (I := I) Yₛ e ω) :
    ∃ s < e, ∀ t ∈ Ioo s e,
      lowerSensor Yₛ (C.gaps.scale j ω) (C.charts.lower.cutoff j) t ω ≤ 0 := by
  rcases hTrace with ⟨i,hLimit⟩ | ⟨i,hLimit⟩
  · have hBelow : (C.charts.lower.cutoff j : EReal) < scalarAbsorbingUpper I :=
      coe_lt_scalarAbsorbingUpper R.isOpen (C.charts.lower.cutoff_mem j)
    have hEventually : ∀ᶠ t in 𝓝[<] e, C.charts.lower.cutoff j < Yₛ t ω i :=
      (hLimit.eventually (Ioi_mem_nhds hBelow)).mono fun _ h => EReal.coe_lt_coe_iff.mp h
    obtain ⟨s,hs,hS⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' he).mp hEventually
    refine ⟨s,hs,fun t ht => ?_⟩
    exact ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))).trans
      (sub_nonpos.mpr (hS ht).le)
  · have hGap := C.gaps.positive j ω
    have hEventually : ∀ᶠ t in 𝓝[<] e, Yₛ t ω i.succ-Yₛ t ω i.castSucc < C.gaps.scale j ω :=
      hLimit.eventually (Iio_mem_nhds hGap)
    obtain ⟨s,hs,hS⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' he).mp hEventually
    refine ⟨s,hs,fun t ht => (min_le_right _ _).trans ?_⟩
    exact sub_nonpos.mpr ((adjacentGapControl_properties (C.gaps.scale j ω) hGap (Yₛ t ω)).2.2.1 i (hS ht).le)

private theorem lowerSensor_initial_select_adapted (Z : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (hYa : StronglyAdapted ℱ Z) (j : ℕ) :
    StronglyAdapted ℱ (fun t ω => lowerSensor Z (C.gaps.scale j ω) (C.charts.lower.cutoff j) t ω) := by
  intro t
  exact (adapted_initial_nat_select C.gaps.index (GJ).measurable_index
    (fun q => lowerSensor Z (initialGapScale (q+j)) (C.charts.lower.cutoff j))
    (fun q => (lowerSensor_adapted Z (initialGapScale (q+j)) (C.charts.lower.cutoff j) ℱ hYa).adapted)
    t).stronglyMeasurable

/-- The genuine supplied local lower equations identify each reference
compact lower clock and its closed path, with no use of positions after death. -/
theorem supplied_predeathLower_stage_eq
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
    (j : ℕ)
    (hEq : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∀ ω, r ω ≤ scalarInteriorHorizon j) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      ∃ U : ∀ i, OneWallPrefixEquation P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
        σ d true (fun _ => ContinuousMap.const _ wall) r,
        ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = Yₛ t ω i) :
    ∀ᵐ ω ∂P, ((S j).lowerCutoff ω : WithTop ℝ≥0) < ζ ω ∧
      ∀ t ≤ (S j).lowerCutoff ω, Yₛ t ω = (S j).lower.raw t ω := by
  let T := scalarInteriorHorizon j
  let u := C.charts.lower.cutoff j
  let V := (S j).lower.raw
  let p (t : ℝ≥0) (ω : Ω) := lowerSensor Yₛ (C.gaps.scale j ω) u t ω
  let pR (t : ℝ≥0) (ω : Ω) := lowerSensor V (C.gaps.scale j ω) u t ω
  let s (t : ℝ≥0) (ω : Ω) := if (t : WithTop ℝ≥0) < ζ ω then max 0 (p t ω) else 0
  let rR (t : ℝ≥0) (ω : Ω) := max 0 (pR t ω)
  have hEscape : ∀ᵐ ω ∂P, ∀ e : ℝ≥0, ζ ω = (e : WithTop ℝ≥0) → ∃ r < e,
      ∀ t ∈ Ioo r e, p t ω ≤ 0 := by
    filter_upwards [hDeath] with ω h e he
    exact C.raw_lower_sensor_escape Yₛ R j ω (h e he).1 (h e he).2
  have hPosClip : Continuous (fun z : ℝ => max 0 z) := continuous_const.max continuous_id
  have hpA : StronglyAdapted ℱ p := C.lowerSensor_initial_select_adapted Yₛ hYa j
  have hpRA : StronglyAdapted ℱ pR := C.lowerSensor_initial_select_adapted V (S j).lower.raw_adapted j
  have hRA : StronglyAdapted ℱ rR := fun t => hPosClip.comp_stronglyMeasurable (hpRA t)
  have hRc (ω : Ω) : Continuous (rR · ω) :=
    hPosClip.comp (lowerSensor_continuous V (C.gaps.scale j ω) u (S j).lower.raw_continuous ω)
  have hSa : StronglyAdapted ℱ s := by
    intro t
    exact StronglyMeasurable.ite (hζ.measurableSet_gt t)
      (hPosClip.comp_stronglyMeasurable (hpA t)) stronglyMeasurable_const
  have hζpos : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < ζ ω := by
    filter_upwards [hDeath] with ω h
    by_contra! h₀
    exact (lt_irrefl (0 : ℝ≥0)) (h 0 (by simpa only [WithTop.coe_zero] using le_antisymm h₀ bot_le)).1
  have hStart : s 0 =ᵐ[P] rR 0 := by
    filter_upwards [hY₀,hζpos] with ω h₀ hp
    have he : Yₛ 0 ω = V 0 ω := h₀.trans ((S j).lower.raw_initial ω).symm
    have hP : p 0 ω = pR 0 ω := by
      simp only [p,pR,lowerSensor,interlacingGapSensor,he]
    simp only [s,rR,WithTop.coe_zero,ite_eq_left hp,hP]
  have hSc : ∀ᵐ ω ∂P, Continuous (s · ω) := by
    filter_upwards [hLive,hEscape] with ω hC hE
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : WithTop ℝ≥0) < ζ ω
    · have hF : ContinuousAt (fun r => max 0 (p r ω)) t := by
        have hF : Continuous (fun z : Fin (n+1) → ℝ => min
            (Finset.univ.inf' Finset.univ_nonempty (fun i => u-z i))
            (1-adjacentGapControl (C.gaps.scale j ω) z)) := by
          apply Continuous.min
          · apply Continuous.finset_inf'_apply
            intro i _
            exact continuous_const.sub (continuous_apply i)
          · exact continuous_const.sub (adjacentGapControl_continuous _)
        exact hPosClip.continuousAt.comp (hF.continuousAt.comp (hC t ht).2.2)
      apply hF.congr_of_eventuallyEq
      have hOpen : IsOpen {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} := isOpen_Iio.preimage WithTop.continuous_coe
      filter_upwards [hOpen.mem_nhds ht] with t ht'
      exact ite_eq_left ht'
    · obtain ⟨e,he⟩ := WithTop.ne_top_iff_exists.mp
        (ne_of_lt ((le_of_not_gt ht).trans_lt (WithTop.coe_lt_top t)))
      have het : e ≤ t := WithTop.coe_le_coe.mp (he ▸ le_of_not_gt ht)
      obtain ⟨r,hr,hOut⟩ := hE e he.symm
      have hConst : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) t := continuousAt_const
      apply hConst.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds (hr.trans_le het)] with v hv
      by_cases hve : v < e
      · have hAlive : (v : WithTop ℝ≥0) < ζ ω := he ▸ WithTop.coe_lt_coe.mpr hve
        exact (ite_eq_left hAlive).trans (max_eq_left (hOut v ⟨hv,hve⟩))
      · exact ite_eq_right (by simpa only [← he,WithTop.coe_lt_coe] using hve)
  obtain ⟨Q,hQa,_,hQeq⟩ := exists_continuous_adapted_initial_repair ℱ hNull (rR 0)
    (hRA 0) s hSa hSc hStart
  let q (t : ℝ≥0) (ω : Ω) := Q ω t
  let κₛ := boundedClosedExitTime q T
  have hκst : IsStoppingTime ℱ (fun ω => (κₛ ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ q hQa (fun ω => (Q ω).continuous) T
  have hAlive : ∀ᵐ ω ∂P, (κₛ ω : WithTop ℝ≥0) < ζ ω := by
    filter_upwards [hEscape,hQeq] with ω h hq
    by_cases htop : ζ ω = ⊤
    · rw [htop]
      exact WithTop.coe_lt_top _
    obtain ⟨e,he⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨r,hr,hOut⟩ := h e he.symm
    obtain ⟨v,hrv,hve⟩ := exists_between hr
    have hNonpos : q v ω ≤ 0 := by
      rw [show q v ω=s v ω from hq v]
      simp only [s,← he,WithTop.coe_lt_coe,ite_eq_left hve,max_eq_left (hOut v ⟨hrv,hve⟩),le_rfl]
    have ht : κₛ ω ≤ v := by
      by_contra! hbad
      exact (not_le_of_gt (boundedClosedExitTime_before q T ω v hbad)) hNonpos
    rw [← he,WithTop.coe_lt_coe]
    exact ht.trans_lt hve
  obtain ⟨U,hU⟩ := hEq κₛ hκst (boundedClosedExitTime_le q T) hAlive
  have hDom : ∀ᵐ ω ∂P, ∀ t ≤ κₛ ω, ∀ i, Yₛ t ω i ∈ Icc wall u := by
    filter_upwards [hLive,hAlive,hY₀,hQeq] with ω hL hA h₀ hq t ht i
    have hT : (t : WithTop ℝ≥0) < ζ ω := (WithTop.coe_le_coe.mpr ht).trans_lt hA
    have hLeft : wall ≤ Yₛ t ω i := ((hL t hT).1 i).elim
      (fun he => he.ge) (fun he => (C.charts.side _ he).le)
    refine ⟨hLeft,?_⟩
    by_cases hz : t = 0
    · subst t
      rw [h₀]
      exact ((S j).lower_init_inside ω i).le
    have ht0 := bot_lt_iff_ne_bot.mpr hz
    let _ : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,ht0⟩
    have hc : ContinuousAt (fun s => Yₛ s ω i) t := (continuous_apply i).continuousAt.comp (hL t hT).2.2
    have hLim : Tendsto (fun r => Yₛ r ω i) (𝓝[<] t) (𝓝 (Yₛ t ω i)) := hc.continuousWithinAt
    apply le_of_tendsto hLim
    filter_upwards [(self_mem_nhdsWithin : Iio t ∈ 𝓝[<] t)] with r hr
    have hr' : r < κₛ ω := (show r < t from hr).trans_le ht
    have hR : (r : WithTop ℝ≥0) < ζ ω := (WithTop.coe_le_coe.mpr hr'.le).trans_lt hA
    have hBefore := boundedClosedExitTime_before q T ω r hr'
    rw [show q r ω=s r ω from hq r] at hBefore
    have hP : 0 < p r ω := by simpa only [s,ite_eq_left hR,lt_max_iff,lt_irrefl,false_or] using hBefore
    exact (sub_pos.mp (hP.trans_le ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))))).le
  have hκR : (S j).lowerCutoff = boundedClosedExitTime rR T := by
    funext ω
    unfold RandomCompactStage.lowerCutoff RandomStageGaps.lowerStop lowerClock boundedClosedExitTime
    simp only [rR,pR,max_le_iff,le_rfl,true_and,V,T,u]
    rfl
  let qMin (t : ℝ≥0) (ω : Ω) := min (q t ω) (rR t ω)
  let η := boundedClosedExitTime qMin T
  have hη (ω : Ω) : η ω = min (κₛ ω) ((S j).lowerCutoff ω) := by
    simpa only [η,qMin,κₛ,hκR,min_self] using boundedClosedExitTime_min_sensor_horizon q rR T T ω
  have hηs (ω : Ω) : η ω ≤ κₛ ω := (hη ω).trans_le (min_le_left _ _)
  have hηR (ω : Ω) : η ω ≤ T := boundedClosedExitTime_le qMin T ω
  have hMinA : StronglyAdapted ℱ qMin := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hQa t).prodMk (hRA t))
  have hMinC : ∀ᵐ ω ∂P, Continuous (qMin · ω) :=
    Eventually.of_forall fun ω => (Q ω).continuous.min (hRc ω)
  obtain ⟨hdC,_,hNoiseC⟩ := D.compact_coefficients R true (C.charts.lower.wall_gap j)
    (C.charts.lower.chart_subset j) L hd hρ hNoise
  have hCompare (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, Yₛ t ω i = V t ω i := by
    have hP : ∀ᵐ ω ∂P, ∀ t ≤ κₛ ω, (U i).path t ω ∈ Icc wall u := by
      filter_upwards [hDom,hU] with ω h hu t ht
      rw [hu t ht i]
      exact h t ht i
    let left : Ω → C(ℝ≥0,ℝ) := fun _ => ContinuousMap.const _ wall
    let right : Ω → C(ℝ≥0,ℝ) := fun _ => ContinuousMap.const _ u
    let A := (U i).toTwoWall left right
      (hP.mono fun _ h t ht => (h t ht).1) (hP.mono fun _ h t ht => (h t ht).2)
    let A' := A.restrictPrefix η (Eventually.of_forall hηs) left right
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let B' := ((S j).lower i).equation.restrictPrefix η (Eventually.of_forall hηR) left right
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    have hInit : A'.path 0 =ᵐ[P] B'.path 0 := by
      filter_upwards [hU,hY₀] with ω hu h₀
      change (U i).path 0 ω = ((S j).lower i).equation.path 0 ω
      rw [hu 0 bot_le i,h₀,((S j).lower i).initial]
    have hc := A'.path_push_unique_of_contact B' hMinA hMinC hρ 2
      (by simpa only [NNReal.coe_ofNat] using hNoiseC)
      (hP.mono fun ω h t ht => h t (ht.trans (hηs ω)))
      (Eventually.of_forall fun ω t _ => ((S j).lower i).domain ω t) L hdC hInit
      (Eventually.of_forall fun _ _ _ => C.charts.lower.wall_gap j)
    filter_upwards [hc,hU] with ω h hu t ht
    exact (hu t (ht.trans (hηs ω)) i).symm.trans (h t ht).1
  filter_upwards [ae_all_iff.mpr hCompare,hAlive,hQeq] with ω h hA hq
  have he : κₛ ω = (S j).lowerCutoff ω := by
    rw [hκR]
    apply scalar_closedExit_eq_of_shared_prefix q rR T ω (Q ω).continuous (hRc ω)
    intro t ht
    have ht' : t ≤ η ω := ht.trans_eq ((hη ω).trans (congrArg (min (κₛ ω)) (congrFun hκR ω))).symm
    have hLiveT : (t : WithTop ℝ≥0) < ζ ω := (WithTop.coe_le_coe.mpr (ht'.trans (hηs ω))).trans_lt hA
    rw [show q t ω=s t ω from hq t]
    simp only [s,rR,ite_eq_left hLiveT,p,pR,lowerSensor,interlacingGapSensor,funext fun i => h i t ht']
  exact ⟨he ▸ hA,fun t ht => funext fun i => h i t ((ht.trans_eq (min_eq_right he.ge).symm).trans_eq (hη ω).symm)⟩

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence
