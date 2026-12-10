module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomSuppliedOriginalPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLowerCommonClock
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall

/-! Same-basis uniqueness for the supplied autonomous mixed lower row
through its literal collision or right absorbing clock. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Classical
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {𝒢 ℱ : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ) (YB := YB) (hYB := hYB)
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    a b d l u x y)

local notation "Row" => Fin (n+1) → ℝ
local notation "σ" => (fun z => Real.sqrt (2*a z))
local notation "κ" => C.cutoff
local notation "τ" => C.lifetime
local notation "T" => scalarInteriorHorizon
local notation "yl" => (fun _ : Ω => ContinuousMap.const ℝ≥0 l)
local notation "yu" => (fun _ : Ω => ContinuousMap.const ℝ≥0 u)

/-- A finite mixed lower death is witnessed on the live side by the actual
right absorbing endpoint or by the vanishing gap of two adjacent lower coordinates. -/
def IsFiniteMixedLowerDeathTrace {n : ℕ} (u : ℝ) (V : ℝ≥0 → Fin (n+1) → ℝ) (r : ℝ≥0) : Prop :=
  (∃ i : Fin (n+1), Tendsto (fun t => V t i) (𝓝[<] r) (𝓝 u)) ∨
  ∃ i : Fin n, Tendsto (fun t => V t i.succ - V t i.castSucc) (𝓝[<] r) (𝓝 0)

private theorem lifetime_eq_of_strictTests {r s : WithTop ℝ≥0}
    (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < r ↔ (t : WithTop ℝ≥0) < s) : r = s := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with he | he
  · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt he)
    have hc := (h v).2 (hv.trans_lt he)
    rw [hv] at hc
    exact lt_irrefl r hc
  · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt he)
    have hc := (h v).1 (hv.trans_lt he)
    rw [hv] at hc
    exact lt_irrefl s hc

private theorem sensor_escape_of_mixed_death {Y : ℝ≥0 → Ω → Row}
    (j : ℕ) (ω : Ω) {r : ℝ≥0} (hr : 0 < r)
    (hTrace : IsFiniteMixedLowerDeathTrace u (Y · ω) r) :
    ∃ s < r, ∀ t ∈ Ioo s r, sensor (fun _ => Y) y C.capBase u j t ω ≤ 0 := by
  rcases hTrace with ⟨i,hi⟩ | ⟨i,hi⟩
  · have h := hi.eventually (Ioi_mem_nhds (rightCap_lt C.capBase_mem.2 j))
    obtain ⟨s,hs,hOut⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hr).mp h
    refine ⟨s,hs,fun t ht => min_le_iff.mpr (Or.inl ?_)⟩
    have h₀ : rightCap C.capBase u j < Y t ω i := hOut ht
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (sub_nonpos.mpr h₀.le)
  · let δ := RandomInitialWalls.gapParameter y j ω
    have hδ := RandomInitialWalls.gapParameter_pos (C.y_strict ω) j
    have h := hi.eventually (Iio_mem_nhds hδ)
    obtain ⟨s,hs,hOut⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hr).mp h
    refine ⟨s,hs,fun t ht => min_le_iff.mpr (Or.inr ?_)⟩
    change 1 - adjacentGapControl δ (Y t ω) ≤ 0
    exact sub_nonpos.mpr ((adjacentGapControl_properties δ hδ (Y t ω)).2.2.1 i (hOut ht).le)

private theorem raw_sensor_continuousAt {Y : ℝ≥0 → Ω → Row}
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (hc : ContinuousAt (Y · ω) t) :
    ContinuousAt (sensor (fun _ => Y) y C.capBase u j · ω) t := by
  have hF : Continuous (fun z : Row =>
      Finset.univ.inf' Finset.univ_nonempty (fun i => rightCap C.capBase u j-z i)) := by
    apply Continuous.finset_inf'_apply
    intro i _
    exact continuous_const.sub (continuous_apply i)
  exact (hF.continuousAt.comp hc).min
    (continuousAt_const.sub ((adjacentGapControl_continuous _).continuousAt.comp hc))

variable {hYJ : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindYJ : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}

include hYJ hindYJ in
/-- The actual supplied lower prefixes agree on the closed constructed
cutoffs. Only live-side values of the supplied lower row enter the proof. -/
theorem supplied_lower_stages_agree
    (Lσ Ld : ℝ≥0) (hσ : LipschitzOnWith Lσ σ (Icc l u))
    (hd : LipschitzOnWith Ld d (Icc l u))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Y : ℝ≥0 → Ω → Row} {τ' : Ω → WithTop ℝ≥0}
    (hτ' : IsStoppingTime ℱ τ')
    (hYa : StronglyAdapted ℱ Y) (hInit : Y 0 =ᵐ[P] y)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω →
      StrictMono (Y t ω) ∧ (∀ i, Y t ω i ∈ Ico l u) ∧ ContinuousAt (Y · ω) t)
    (hDeath : ∀ᵐ ω ∂P, ∀ U₀ : ℝ≥0, τ' ω = (U₀ : WithTop ℝ≥0) →
      0 < U₀ ∧ IsFiniteMixedLowerDeathTrace u (Y · ω) U₀)
    (hPrefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∃ U₀ : ℝ≥0, ∀ ω, r ω ≤ U₀) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < τ' ω) →
      ∃ V : ∀ i, OneWallPrefixEquation P (YB i) (hYB i) ℱ (hYJ i) (hindYJ i) σ d true yl r,
        ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (V i).path t ω = Y t ω i)
    (j : ℕ) :
    ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < τ' ω ∧
      ∀ t ≤ κ j ω, Y t ω = C.lower.raw j t ω := by
  have hlu := C.capBase_mem.1.trans C.capBase_mem.2
  let p := sensor (fun _ => Y) y C.capBase u j
  let s (t : ℝ≥0) (ω : Ω) :=
    if (t : WithTop ℝ≥0) < τ' ω then max 0 (p t ω) else 0
  have hPa : StronglyAdapted ℱ p := sensor_adapted (fun _ => Y) y C.capBase u ℱ (fun _ => hYa)
    (C.y_measurable.mono (C.lower_to_joint 0) le_rfl) j
  have hPosPart : Continuous (fun z : ℝ => max 0 z) := continuous_const.max continuous_id
  have hSa : StronglyAdapted ℱ s := fun t =>
    StronglyMeasurable.ite (hτ'.measurableSet_gt t)
      (hPosPart.comp_stronglyMeasurable (hPa t)) stronglyMeasurable_const
  have hEscape : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, τ' ω = (r : WithTop ℝ≥0) →
      ∃ v < r, ∀ t ∈ Ioo v r, p t ω ≤ 0 := by
    filter_upwards [hDeath] with ω hd' r hr
    exact C.sensor_escape_of_mixed_death j ω (hd' r hr).1 (hd' r hr).2
  have hτPos : ∀ᵐ ω ∂P, 0 < τ' ω := by
    filter_upwards [hDeath] with ω hd'
    by_contra! hBad
    exact (lt_irrefl (0:ℝ≥0)) (hd' 0 (le_antisymm hBad bot_le)).1
  have hS0 : s 0 =ᵐ[P] fun ω => max 0 (C.cutoffSensor j 0 ω) := by
    filter_upwards [hInit,hτPos] with ω hi ht
    have hP0 : p 0 ω = C.cutoffSensor j 0 ω := by
      change sensor (fun _ => Y) y C.capBase u j 0 ω = sensor C.lower.raw y C.capBase u j 0 ω
      simp only [sensor,rightSensor,RandomInitialWalls.gapSensor,hi,C.lower.raw_initial]
    simp only [s,WithTop.coe_zero,ite_eq_left ht,hP0]
  have hSc : ∀ᵐ ω ∂P, Continuous (s · ω) := by
    filter_upwards [hLive,hEscape] with ω hc he
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : WithTop ℝ≥0) < τ' ω
    · have h := hPosPart.continuousAt.comp (C.raw_sensor_continuousAt j ω t (hc t ht).2.2)
      apply h.congr_of_eventuallyEq
      have hO : IsOpen {r : ℝ≥0 | (r : WithTop ℝ≥0) < τ' ω} :=
        isOpen_Iio.preimage WithTop.continuous_coe
      filter_upwards [hO.mem_nhds ht] with r hr
      exact ite_eq_left hr
    · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp
        (ne_of_lt ((le_of_not_gt ht).trans_lt (WithTop.coe_lt_top t)))
      have hrt : r ≤ t := WithTop.coe_le_coe.mp (hr ▸ le_of_not_gt ht)
      obtain ⟨v,hv,hOut⟩ := he r hr.symm
      have hConst : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) t := continuousAt_const
      apply hConst.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds (hv.trans_le hrt)] with z hz
      by_cases hz' : z < r
      · have hAlive : (z : WithTop ℝ≥0) < τ' ω := hr ▸ WithTop.coe_lt_coe.mpr hz'
        exact (ite_eq_left hAlive).trans (max_eq_left (hOut z ⟨hz,hz'⟩))
      · exact ite_eq_right (by simpa only [← hr,WithTop.coe_lt_coe] using hz')
  obtain ⟨Q,hQa,_,hQeq⟩ := exists_continuous_adapted_initial_repair ℱ hNull
    (fun ω => max 0 (C.cutoffSensor j 0 ω))
    (hPosPart.comp_stronglyMeasurable (C.cutoffSensor_adapted j 0)) s hSa hSc hS0
  let q (t : ℝ≥0) (ω : Ω) := Q ω t
  let κ' := boundedClosedExitTime q (T j)
  have hκ' : IsStoppingTime ℱ (fun ω => (κ' ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ q hQa (fun ω => (Q ω).continuous) (T j)
  have hCutLive : ∀ᵐ ω ∂P, (κ' ω : WithTop ℝ≥0) < τ' ω := by
    filter_upwards [hEscape,hQeq] with ω he hq
    by_cases hTop : τ' ω = ⊤
    · rw [hTop]
      exact WithTop.coe_lt_top _
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hTop
    obtain ⟨v,hv,hOut⟩ := he r hr.symm
    obtain ⟨z,hz,hzr⟩ := exists_between hv
    have hQz : q z ω ≤ 0 := by
      rw [show q z ω = s z ω from hq z]
      have hAlive : (z : WithTop ℝ≥0) < τ' ω := (WithTop.coe_lt_coe.mpr hzr).trans_eq hr
      simp only [s,ite_eq_left hAlive,max_eq_left (hOut z ⟨hz,hzr⟩),le_rfl]
    have hle : κ' ω ≤ z := le_of_not_gt fun hbad =>
      (not_le_of_gt (boundedClosedExitTime_before q (T j) ω z hbad)) hQz
    exact (WithTop.coe_lt_coe.mpr (hle.trans_lt hzr)).trans_eq hr
  obtain ⟨V,hV⟩ := hPrefix κ' hκ' ⟨T j,boundedClosedExitTime_le q _⟩ hCutLive
  let qq (t : ℝ≥0) (ω : Ω) := min (C.cutoffSensor j t ω) (q t ω)
  let η := boundedClosedExitTime qq (T j)
  have hη (ω : Ω) : η ω = min (κ j ω) (κ' ω) := by
    rw [C.cutoff_eq_closedExit j]
    simpa only [η,qq,κ',min_self] using
      boundedClosedExitTime_min_sensor_horizon (C.cutoffSensor j) q (T j) (T j) ω
  have hCcut (ω : Ω) : η ω ≤ T j :=
    ((hη ω).trans_le (min_le_left _ _)).trans (C.cutoff_le_horizon j ω)
  have hVcut (ω : Ω) : η ω ≤ κ' ω := (hη ω).trans_le (min_le_right _ _)
  have hqqa : StronglyAdapted ℱ qq := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((C.cutoffSensor_adapted j t).prodMk (hQa t))
  have hqqc : ∀ᵐ ω ∂P, Continuous (qq · ω) := Eventually.of_forall fun ω =>
    (C.cutoffSensor_continuous j ω).min (Q ω).continuous
  have hI (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ κ' ω, (V i).path t ω ∈ Icc l u := by
    filter_upwards [hCutLive,hLive,hV] with ω hl hy he t ht
    rw [he t ht i]
    exact Ico_subset_Icc_self ((hy t ((WithTop.coe_le_coe.mpr ht).trans_lt hl)).2.1 i)
  have hEach (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      C.lower.raw j t ω i = (V i).path t ω := by
    let M := (C.lower j i).equation.monotoneFiltrationLift
      (hBg := hYJ i) (hindg := hindYJ i) C.lower_to_joint
    let S := M.restrictPrefix η (Eventually.of_forall hCcut) yl yu
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let N := (V i).toTwoWall yl yu
      ((hI i).mono fun _ h t ht => (h t ht).1) ((hI i).mono fun _ h t ht => (h t ht).2)
    let R := N.restrictPrefix η (Eventually.of_forall hVcut) yl yu
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    have hh : ∀ᵐ ω ∂P, ∀ t ≤ η ω, R.path t ω ∈ Icc l u :=
      (hI i).mono fun ω h t ht => h t (ht.trans (hVcut ω))
    have hh₀ : S.path 0 =ᵐ[P] R.path 0 := by
      filter_upwards [hV,hInit] with ω hv hi
      change (C.lower j i).equation.path 0 ω = (V i).path 0 ω
      rw [(C.lower j i).initial ω,hv 0 bot_le i,hi]
    have h := S.path_push_unique_of_contact R hqqa hqqc scalarLinearYWModulus
      (Lσ^2*(u-l).toNNReal)
      (fun z hz w hw _ => ScalarStartLaw.fixedWall_noise_linearModulus hlu.le Lσ hσ z hz w hw)
      (Eventually.of_forall fun ω t _ => (C.lower j i).domain ω t) hh Ld hd hh₀
      (Eventually.of_forall fun _ _ _ => hlu)
    exact h.mono fun _ h t ht => (h t ht).1
  filter_upwards [ae_all_iff.mpr hEach,hV,hCutLive,hQeq] with ω he hv hl hQω
  have hRow (t : ℝ≥0) (ht : t ≤ min (κ j ω) (κ' ω)) : C.lower.raw j t ω = Y t ω := by
    have htη : t ≤ η ω := ht.trans_eq (hη ω).symm
    exact funext fun i => (he i t htη).trans (hv t (htη.trans (hVcut ω)) i)
  have hSigns (t : ℝ≥0) (ht : t ≤ min (κ j ω) (κ' ω)) :
      C.cutoffSensor j t ω ≤ 0 ↔ q t ω ≤ 0 := by
    have hAlive : (t : WithTop ℝ≥0) < τ' ω :=
      (WithTop.coe_le_coe.mpr (ht.trans (min_le_right _ _))).trans_lt hl
    rw [show q t ω = s t ω from hQω t]
    simp only [s,ite_eq_left hAlive,max_le_iff,le_rfl,true_and]
    change sensor C.lower.raw y C.capBase u j t ω ≤ 0 ↔ p t ω ≤ 0
    simp only [p,sensor,rightSensor,RandomInitialWalls.gapSensor,hRow t ht]
  have hClock : κ j ω = κ' ω := by
    apply le_antisymm
    · by_contra! hb
      have h₁ := boundedClosedExitTime_before (C.cutoffSensor j) (T j) ω (κ' ω)
        (hb.trans_eq (congrFun (C.cutoff_eq_closedExit j) ω))
      have h₂ := boundedClosedExitTime_touch q (T j) ω (Q ω).continuous
        (hb.trans_le (C.cutoff_le_horizon j ω))
      exact (not_le_of_gt h₁) ((hSigns _ (le_min hb.le le_rfl)).mpr h₂)
    · by_contra! hb
      have h₁ := boundedClosedExitTime_before q (T j) ω (κ j ω) hb
      have h₂ := boundedClosedExitTime_touch (C.cutoffSensor j) (T j) ω
        (C.cutoffSensor_continuous j ω)
        (((congrFun (C.cutoff_eq_closedExit j) ω).symm.trans_lt hb).trans_le
          (boundedClosedExitTime_le q (T j) ω))
      rw [← congrFun (C.cutoff_eq_closedExit j) ω] at h₂
      exact (not_le_of_gt h₁) ((hSigns _ (le_min le_rfl hb.le)).mp h₂)
  refine ⟨(WithTop.coe_eq_coe.mpr hClock).trans_lt hl,fun t ht => ?_⟩
  exact (hRow t (le_min ht (ht.trans_eq hClock))).symm

/-- The cofinal supplied lower prefix comparison yields the same exact
lifetime and lower path, with all assertions made from its live side. -/
theorem supplied_lower_lifetime_and_path_agree {Y : ℝ≥0 → Ω → Row} {τ' : Ω → WithTop ℝ≥0}
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω →
      StrictMono (Y t ω) ∧ (∀ i, Y t ω i ∈ Ico l u) ∧ ContinuousAt (Y · ω) t)
    (hStages : ∀ j, ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < τ' ω ∧
      ∀ t ≤ κ j ω, Y t ω = C.lower.raw j t ω) :
    τ' =ᵐ[P] τ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω → Y t ω = C.lower.path t ω := by
  have hCover : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω → ∃ j, t < κ j ω := by
    filter_upwards [hLive,ae_all_iff.mpr hStages] with ω hL hS t ht
    have hL' (s : ℝ≥0) (hs : s ≤ t) := hL s ((WithTop.coe_le_coe.mpr hs).trans_lt ht)
    have hCont : ContinuousOn (Y · ω) (Icc 0 t) := fun s hs => (hL' s hs.2).2.2.continuousWithinAt
    have hRight : ∀ᶠ j : ℕ in atTop, ∀ i : Fin (n+1), ∀ s ≤ t, Y s ω i < rightCap C.capBase u j := by
      apply Filter.eventually_all.mpr
      intro i
      obtain ⟨r,hr,hmax⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) t)).exists_isMaxOn
        (nonempty_Icc.mpr zero_le) ((continuous_apply i).comp_continuousOn hCont)
      filter_upwards [(rightCap_tendsto C.capBase u).eventually (Ioi_mem_nhds ((hL' r hr.2).2.1 i).2)]
        with j hj s hs
      exact (hmax ⟨zero_le,hs⟩).trans_lt hj
    have hGap : ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ t,
        2 * RandomInitialWalls.gapParameter y j ω ≤ Y s ω i.succ - Y s ω i.castSucc := by
      apply Filter.eventually_all.mpr
      intro i
      let gap (s : ℝ≥0) := Y s ω i.succ - Y s ω i.castSucc
      have hg : ContinuousOn gap (Icc 0 t) :=
        ((continuous_apply i.succ).comp_continuousOn hCont).sub ((continuous_apply i.castSucc).comp_continuousOn hCont)
      obtain ⟨r,hr,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) t)).exists_isMinOn
        (nonempty_Icc.mpr zero_le) hg
      have hp : 0 < gap r := sub_pos.mpr ((hL' r hr.2).1 i.castSucc_lt_succ)
      filter_upwards [(RandomInitialWalls.gapParameter_tendsto y ω).eventually
        (Iio_mem_nhds (show 0 < gap r / 2 by positivity))] with j hj s hs
      exact (show 2 * RandomInitialWalls.gapParameter y j ω ≤ gap r by linarith).trans (hmin ⟨zero_le,hs⟩)
    obtain ⟨j₀,hj₀⟩ := LowerFamily.horizon_exists t
    have hT : ∀ᶠ j in atTop, t < T j :=
      (eventually_ge_atTop j₀).mono fun _ h => hj₀.trans_le (scalarInteriorHorizon_monotone h)
    obtain ⟨j,hR,hG,hT⟩ := (hRight.and (hGap.and hT)).exists
    refine ⟨j,?_⟩
    by_contra! hb
    let r := κ j ω
    have hr : r ≤ t := hb
    have hTouch := boundedClosedExitTime_touch (C.cutoffSensor j) (T j) ω
      (C.cutoffSensor_continuous j ω)
      (((congrFun (C.cutoff_eq_closedExit j) ω).symm.trans_le hr).trans_lt hT)
    rw [← congrFun (C.cutoff_eq_closedExit j) ω] at hTouch
    have hEq := (hS j).2 r le_rfl
    have hPos : 0 < C.cutoffSensor j r ω := by
      change 0 < min (Finset.univ.inf' Finset.univ_nonempty (fun i =>
        rightCap C.capBase u j-C.lower.raw j r ω i))
        (1-adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (C.lower.raw j r ω))
      rw [← hEq,(adjacentGapControl_properties _ (RandomInitialWalls.gapParameter_pos (C.y_strict ω) j)
        (Y r ω)).2.1 (fun i => hG i r hr),sub_zero]
      exact lt_min ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => sub_pos.mpr (hR i r hr)) zero_lt_one
    exact (not_le_of_gt hPos) hTouch
  have hLife : τ' =ᵐ[P] τ := by
    filter_upwards [hCover,ae_all_iff.mpr hStages] with ω hC hS
    apply lifetime_eq_of_strictTests
    intro t
    constructor
    · exact fun ht => (C.lt_lifetime_iff ω t).2 (hC t ht)
    · intro ht
      obtain ⟨j,hj⟩ := (C.lt_lifetime_iff ω t).1 ht
      exact (WithTop.coe_lt_coe.mpr hj).trans (hS j).1
  refine ⟨hLife,?_⟩
  filter_upwards [hCover,ae_all_iff.mpr hStages,C.lower_patch] with ω hc hs hp t ht
  obtain ⟨j,hj⟩ := hc t ht
  exact ((hs j).2 t hj.le).trans (hp j t (hj.le.trans (C.cutoff_le_horizon j ω))).symm

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction
