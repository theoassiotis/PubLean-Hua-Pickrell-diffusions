module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageLive
public import InterlacingDiffusions.Stochastic.GreaterYRegularCutoffCollapse

/-! Pathwise compactness removes the artificial left cutoffs. A global
bound for the test then gives eventwise integration on the original basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.StageConstruction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall (fun _ => y)}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ}
  {a b : ℝ → ℝ} {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G E x)

local notation "κ" => (fun j => clock G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j))
local notation "X" => path G E C.delta x C.prefixes

local notation "Idx" => (Fin n ⊕ Fin (n+1))
open GreaterYRegularCompactStage (observationSet observationSet_isCompact)

/-- The actual two rows at a compact stage, before freezing the readout. -/
def rawState (j : ℕ) (t : ℝ≥0) (ω : Ω) : Idx → ℝ :=
  Sum.elim (fun i => ((C.prefixes j).equation i).path t ω) (G.path t ω)

/-- The actual patched upper row and the autonomous reflected lower row. -/
def state (t : ℝ≥0) (ω : Ω) : Idx → ℝ := Sum.elim (X t ω) (G.path t ω)

theorem rawState_adapted (j : ℕ) : StronglyAdapted ℱ (rawState C j) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  cases i with
  | inl i => exact ((C.prefixes j).equation i).adapted t |>.measurable
  | inr i => exact (measurable_pi_apply i).comp (G.adapted t).measurable

theorem state_adapted : StronglyAdapted ℱ (state C) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  cases i with
  | inl i =>
      exact (measurable_pi_apply i).comp
        (GreaterYOneRegularRightStage.path_adapted G E C.delta x C.prefixes t).measurable
  | inr i => exact (measurable_pi_apply i).comp (G.adapted t).measurable

theorem state_initial (ω : Ω) : state C 0 ω = Sum.elim x y := by
  rw [state,GreaterYOneRegularRightStage.path_initial,G.initial]

def cutoffTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  Q (min T (κ j ω)) (rawState C j (min T (κ j ω)) ω)

def killedTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  if (T : WithTop ℝ≥0) < G.collisionTime ω then Q T (state C T ω) else 0

theorem cutoffTest_zero (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (j : ℕ) (ω : Ω) :
    cutoffTest C Q 0 j ω = Q 0 (Sum.elim x y) := by
  have hX : (fun i => ((C.prefixes j).equation i).path 0 ω) = x :=
    funext fun i => (C.prefixes j).initial i ω
  simp only [cutoffTest,zero_min,rawState,hX,G.initial]

theorem killedTest_zero (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (ω : Ω) :
    killedTest C Q 0 ω = Q 0 (Sum.elim x y) := by
  have h0 : (0 : WithTop ℝ≥0) < G.collisionTime ω :=
    (show (0 : WithTop ℝ≥0) ≤ (κ 0 ω : WithTop ℝ≥0) from bot_le).trans_lt
      (C.clock_strict_before_collision 0 ω)
  simp only [killedTest,WithTop.coe_zero,ite_eq_left h0,state_initial]

theorem cutoffTest_eventually_eq_of_live :
    ∀ᵐ ω ∂P, ∀ (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0),
      (T : WithTop ℝ≥0) < G.collisionTime ω →
      (fun j => cutoffTest C Q T j ω) =ᶠ[atTop] fun _ => killedTest C Q T ω := by
  filter_upwards [C.eventually_observe_live] with ω hω Q T hT
  filter_upwards [hω T hT] with j hj
  rw [cutoffTest,killedTest,ite_eq_left hT,min_eq_left hj.1.le]
  congr 1
  funext i
  cases i with
  | inl i => exact (hj.2.1 i).1
  | inr i => rfl

/-- At any non-surviving observation, the exact capped clocks approach
the first lower collision and the lower row converges to its noninjective
physical value. No upper path limit at that collision is asserted. -/
theorem capped_lower_tendsto_collision (T : ℝ≥0) (ω : Ω)
    (hDead : ¬ (T : WithTop ℝ≥0) < G.collisionTime ω) :
    ∃ r ≤ T, G.collisionTime ω = (r : WithTop ℝ≥0) ∧
      ¬ Function.Injective (G.path r ω) ∧
      Tendsto (fun j => min T (κ j ω)) atTop (𝓝 r) ∧
      Tendsto (fun j => G.path (min T (κ j ω)) ω) atTop (𝓝 (G.path r ω)) := by
  have hLe : G.collisionTime ω ≤ (T : WithTop ℝ≥0) := le_of_not_gt hDead
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hLe)
  have hrT : r ≤ T := WithTop.coe_le_coe.mp (hr ▸ hLe)
  have hColl : ω ∈ collisionEvent G.path r := by
    by_contra hno
    have hlt := (G.lt_collisionTime_iff ω r).mpr hno
    exact (lt_irrefl (r : WithTop ℝ≥0)) (hlt.trans_eq hr.symm)
  obtain ⟨s,hs,hbad⟩ := hColl
  have hsr : s = r := by
    apply le_antisymm hs
    by_contra! hlt
    have hLive := (G.lt_collisionTime_iff ω s).mp ((WithTop.coe_lt_coe.mpr hlt).trans_eq hr)
    exact hLive ⟨s,le_rfl,hbad⟩
  have hClock : Tendsto (fun j => κ j ω) atTop (𝓝 r) := by
    apply tendsto_order.mpr
    constructor
    · intro p hp
      have hpLife : (p : WithTop ℝ≥0) < lifetime G E C.delta ω :=
        ((WithTop.coe_lt_coe.mpr hp).trans_eq hr).trans_eq
          (C.lifetime_eq_collision ω).symm
      obtain ⟨j,hj⟩ := (lt_lifetime_iff G E C.delta ω p).mp hpLife
      exact eventually_atTop.mpr ⟨j,fun k hjk =>
        hj.trans_le (C.clocks_monotone ω hjk)⟩
    · intro p hp
      exact Eventually.of_forall fun j =>
        (WithTop.coe_lt_coe.mp ((C.clock_strict_before_collision j ω).trans_eq hr.symm)).trans hp
  have hCap : Tendsto (fun j => min T (κ j ω)) atTop (𝓝 r) := by
    simpa only [min_eq_right hrT] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min hClock
  exact ⟨r,hrT,hr.symm,hsr ▸ hbad,hCap,(G.continuous ω).tendsto r |>.comp hCap⟩

theorem rawState_interlaces_of_le_clock {j : ℕ} {r : ℝ≥0} {ω : Ω} (hr : r ≤ κ j ω) :
    greaterYInterlaces (fun i => rawState C j r ω (.inl i)) (fun i => rawState C j r ω (.inr i)) := by
  intro i
  have hT := hr.trans (clock_le_horizon G _ _ _ ω)
  have h := (C.prefixes j).bounds i ω r
  rw [min_eq_left hT] at h
  change walls G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) r ω i.castSucc ≤
    ((C.prefixes j).equation i).path r ω ∧ ((C.prefixes j).equation i).path r ω ≤
      walls G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) r ω i.succ at h
  rw [walls_eq_path G _ _ _ ω r hr] at h
  exact h

theorem rawState_physical_of_le_clock {j : ℕ} {r : ℝ≥0} {ω : Ω} (hr : r ≤ κ j ω) :
    (∀ i, rawState C j r ω i ∈ insert wall I) ∧
      StrictMono (fun i => rawState C j r ω (.inr i)) := by
  refine ⟨?_,strictMono_through G (C.delta_pos j) (fun _ => C.gap j) _ ω r hr⟩
  intro i
  cases i with
  | inr i => exact G.domain ω r i
  | inl i =>
    have h := (C.prefixes j).domain i ω r
    rcases lt_or_eq_of_le h.2 with hu | hu
    · exact mem_insert_of_mem wall (E.inside j ⟨h.1,hu⟩)
    · change ((C.prefixes j).equation i).path r ω ∈ insert wall I
      rw [hu]
      exact mem_insert wall I

/-- At death all capped states lie in a sample-dependent compact chart.
The upper positions are squeezed by the autonomous lower coordinates. -/
theorem exists_compact_chart_capped_states (hSide : ∀ z ∈ I, z < wall)
    (T U : ℝ≥0) (hTU : T ≤ U) (ω : Ω) :
    ∃ m : ℕ, ∀ j, (min T (κ j ω),rawState C j (min T (κ j ω)) ω) ∈
      observationSet (n := n) (E.cutoff m) wall U := by
  obtain ⟨m,hm⟩ := (eventually_uniform_left G E ω U).exists
  refine ⟨m,fun j => ?_⟩
  let r := min T (κ j ω)
  have hrU : r ≤ U := (min_le_left _ _).trans hTU
  have hrκ : r ≤ κ j ω := min_le_right _ _
  have hI (i : Fin (n+1)) : G.path r ω i ∈ Icc (E.cutoff m) wall := by
    refine ⟨(hm r hrU i).le,?_⟩
    rcases G.domain ω r i with he | hi
    · exact he.le
    · exact (hSide _ hi).le
  have hInt := rawState_interlaces_of_le_clock C hrκ
  refine ⟨⟨⟨zero_le,hrU⟩,mem_univ_pi.mpr ?_⟩,hInt⟩
  intro i
  cases i with
  | inr i => exact hI i
  | inl i => exact ⟨(hI i.castSucc).1.trans (hInt i).1,(hInt i).2.trans (hI i.succ).2⟩

/-- Capped values converge to the strictly killed readout. At a lower
collision the upper row needs only a compact subsequence. -/
theorem cutoffTest_tendsto_killedTest
    (hSide : ∀ z ∈ I, z < wall)
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T U : ℝ≥0) (hTU : T ≤ U)
    (hQ : ∀ m, ContinuousOn (uncurry Q) (observationSet (n := n) (E.cutoff m) wall U))
    (hZero : ∀ r w, ¬ Function.Injective (fun i : Fin (n+1) => w (.inr i)) → Q r w = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun j => cutoffTest C Q T j ω) atTop (𝓝 (killedTest C Q T ω)) := by
  filter_upwards [cutoffTest_eventually_eq_of_live C] with ω hLive
  by_cases ha : (T : WithTop ℝ≥0) < G.collisionTime ω
  · exact tendsto_const_nhds.congr' (hLive Q T ha).symm
  · rw [killedTest,ite_eq_right ha]
    obtain ⟨r,_,_,hBad,_,hLower⟩ := capped_lower_tendsto_collision C T ω ha
    let s (j : ℕ) : ℝ≥0 × (Idx → ℝ) := (min T (κ j ω),rawState C j (min T (κ j ω)) ω)
    obtain ⟨m,hMem⟩ := exists_compact_chart_capped_states C hSide T U hTU ω
    refine tendsto_of_subseq_tendsto fun k hk => ?_
    obtain ⟨v,hV,k',hk',hLim⟩ := (observationSet_isCompact (n := n) (E.cutoff m) wall U).tendsto_subseq
      (x := s ∘ k) (fun j => hMem (k j))
    have hSub : Tendsto (fun j => s (k (k' j))) atTop (𝓝 v) := hLim
    have hNm : Tendsto (k ∘ k') atTop atTop := hk.comp hk'.tendsto_atTop
    have he (i : Fin (n+1)) : v.2 (.inr i) = G.path r ω i := by
      have hCoord := (((continuous_apply (Sum.inr i : Idx)).comp continuous_snd).tendsto v).comp hSub
      exact tendsto_nhds_unique hCoord (((continuous_apply i).tendsto (G.path r ω)).comp (hLower.comp hNm))
    have hFace : ¬ Function.Injective (fun i : Fin (n+1) => v.2 (.inr i)) := by
      intro hinj
      exact hBad (fun i j hij => hinj ((he i).trans (hij.trans (he j).symm)))
    have hv := (hQ m v hV).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSub
        (Eventually.of_forall fun j => hMem (k (k' j))))
    change Tendsto (fun j => Q (s (k (k' j))).1 (s (k (k' j))).2) atTop (𝓝 (Q v.1 v.2)) at hv
    rw [hZero _ _ hFace] at hv
    exact ⟨k',hv⟩

/-- A common bound for all live tests removes the stages on every earlier
event. A compact bound is only needed separately along each sample path. -/
theorem killedTest_setIntegral_increment_zero
    (hSide : ∀ z ∈ I, z < wall) (Q : ℝ≥0 → (Idx → ℝ) → ℝ)
    (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) {M : ℝ}
    (hQ : ∀ m, ContinuousOn (uncurry Q) (observationSet (n := n) (E.cutoff m) wall t))
    (hZero : ∀ r w, ¬ Function.Injective (fun i : Fin (n+1) => w (.inr i)) → Q r w = 0)
    (hBound : ∀ r ≤ t, ∀ w : Idx → ℝ, (∀ i, w i ∈ insert wall I) →
      greaterYInterlaces (fun i => w (.inl i)) (fun i => w (.inr i)) →
      StrictMono (fun i => w (.inr i)) → ‖Q r w‖ ≤ M)
    (hMean : ∀ j, Integrable (fun ω => cutoffTest C Q t j ω - cutoffTest C Q s j ω) P ∧
      (∫ ω in A, cutoffTest C Q t j ω - cutoffTest C Q s j ω ∂P) = 0) :
    Integrable (fun ω => killedTest C Q t ω - killedTest C Q s ω) P ∧
      (∫ ω in A, killedTest C Q t ω - killedTest C Q s ω ∂P) = 0 := by
  have hM (r : ℝ≥0) (hr : r ≤ t) (j : ℕ) (ω : Ω) : ‖cutoffTest C Q r j ω‖ ≤ M := by
    have hclock : min r (κ j ω) ≤ κ j ω := min_le_right _ _
    have hPhys := rawState_physical_of_le_clock C hclock
    exact hBound _ ((min_le_left _ _).trans hr) _ hPhys.1 (rawState_interlaces_of_le_clock C hclock) hPhys.2
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A (cutoffTest C Q t) (cutoffTest C Q s)
    (killedTest C Q t) (killedTest C Q s) (fun _ => M + M) (fun j => (hMean j).1) (integrable_const _)
    (fun j => Eventually.of_forall fun ω => (norm_sub_le _ _).trans (add_le_add
      (hM t le_rfl j ω) (hM s hst j ω)))
    (cutoffTest_tendsto_killedTest C hSide Q t t le_rfl hQ hZero)
    (cutoffTest_tendsto_killedTest C hSide Q s t hst hQ hZero) (fun j => (hMean j).2)

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.StageConstruction
