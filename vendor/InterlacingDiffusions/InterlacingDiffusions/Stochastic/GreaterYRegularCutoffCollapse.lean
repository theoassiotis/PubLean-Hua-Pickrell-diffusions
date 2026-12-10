module

public import InterlacingDiffusions.Stochastic.GreaterYRegularLivePrefix
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit
public import InterlacingDiffusions.Kernel.LiveInterlacingCarrier

/-! Removing the compact positive-gap stops for the physical greater-Y
construction. Compactness controls the upper row at lower collision;
only the autonomous continuous lower row needs a limit there. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a d l u y}
  {x : Fin n → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G x)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "κ" => (fun j => clock G (C.delta j) (scalarInteriorHorizon j))
local notation "X" => GreaterYRegularCompactStage.path G C.delta x C.prefixes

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
        (GreaterYRegularCompactStage.path_adapted G C.delta x C.prefixes t).measurable
  | inr i => exact (measurable_pi_apply i).comp (G.adapted t).measurable

theorem state_initial (ω : Ω) : state C 0 ω = Sum.elim x y := by
  rw [state,GreaterYRegularCompactStage.path_initial,G.initial]

omit C in
/-- Closed physical space-time interlacing carrier. Continuity of a
positive-delay test is needed only on this compact carrier. -/
def observationSet (l u : ℝ) (U : ℝ≥0) : Set (ℝ≥0 × (Idx → ℝ)) :=
  (Icc 0 U ×ˢ univ.pi (fun _ => Icc l u)) ∩
    {q | greaterYInterlaces (fun i => q.2 (.inl i)) (fun i => q.2 (.inr i))}

omit C in
theorem observationSet_isCompact (l u : ℝ) (U : ℝ≥0) :
    IsCompact (observationSet (n := n) l u U) := by
  have he : Continuous (fun q : ℝ≥0 × (Idx → ℝ) =>
      ((fun i : Fin n => q.2 (.inl i)),fun i : Fin (n+1) => q.2 (.inr i))) :=
    (continuous_pi fun i => (continuous_apply (.inl i : Idx)).comp continuous_snd).prodMk
      (continuous_pi fun i => (continuous_apply (.inr i : Idx)).comp continuous_snd)
  exact (isCompact_Icc.prod (isCompact_univ_pi fun _ : Idx => isCompact_Icc)).inter_right
    ((isClosed_greaterYInterlacing n).preimage he)

omit C in
/-- A positive-delay test continuous on the closed physical box remains
continuous after replacing its time by the positive remaining time. -/
theorem continuousOn_backwardTest
    (Q : ℝ → (Idx → ℝ) → ℝ)
    (hQ : ContinuousOn (uncurry Q) (Ioi (0 : ℝ) ×ˢ univ.pi (fun _ : Idx => Icc l u)))
    (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ) :
    ContinuousOn (fun q : ℝ≥0 × (Idx → ℝ) => Q (θ-(q.1 : ℝ)) q.2)
      (observationSet (n := n) l u T) := by
  let e (q : ℝ≥0 × (Idx → ℝ)) : ℝ × (Idx → ℝ) := (θ-(q.1 : ℝ),q.2)
  have he : Continuous e :=
    (continuous_const.sub (NNReal.continuous_coe.comp continuous_fst)).prodMk continuous_snd
  have hmap : MapsTo e (observationSet (n := n) l u T)
      (Ioi (0 : ℝ) ×ˢ univ.pi (fun _ : Idx => Icc l u)) := by
    intro q hq
    exact ⟨sub_pos.mpr ((NNReal.coe_le_coe.mpr hq.1.1.2).trans_lt hTθ),hq.1.2⟩
  simpa only [Function.comp_def,Function.uncurry,e] using hQ.comp he.continuousOn hmap

theorem capped_state_mem_observationSet (T U : ℝ≥0) (hTU : T ≤ U) (j : ℕ) (ω : Ω) :
    (min T (κ j ω),rawState C j (min T (κ j ω)) ω) ∈ observationSet l u U := by
  refine ⟨⟨⟨zero_le,(min_le_left _ _).trans hTU⟩,mem_univ_pi.mpr ?_⟩,?_⟩
  · intro i
    cases i with
    | inl i => exact (C.prefixes j).domain i ω _
    | inr i => exact G.domain ω _ i
  · exact prefix_interlaces G (C.prefixes j) ω _ (min_le_right _ _)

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
  have hX := hj.2.1
  rw [min_eq_left hj.1.le] at hX
  simp only [cutoffTest,killedTest,ite_eq_left hT,rawState,state,min_eq_left hj.1.le,hX]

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
      have hpLife : (p : WithTop ℝ≥0) < lifetime G C.delta ω :=
        ((WithTop.coe_lt_coe.mpr hp).trans_eq hr).trans_eq
          (lifetime_eq_collisionTime G C.delta C.delta_pos C.delta_zero C.gap ω).symm
      obtain ⟨j,hj⟩ := (lt_lifetime_iff G C.delta ω p).mp hpLife
      exact eventually_atTop.mpr ⟨j,fun k hjk =>
        hj.trans_le (clocks_monotone G C.delta C.delta_pos C.delta_antitone C.gap ω hjk)⟩
    · intro p hp
      exact Eventually.of_forall fun j =>
        (WithTop.coe_lt_coe.mp ((C.clock_strict_before_collision j ω).trans_eq hr.symm)).trans hp
  have hCap : Tendsto (fun j => min T (κ j ω)) atTop (𝓝 r) := by
    simpa only [min_eq_right hrT] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min hClock
  exact ⟨r,hrT,hr.symm,hsr ▸ hbad,hCap,(G.continuous ω).tendsto r |>.comp hCap⟩

/-- Continuous compact tests that vanish on lower collisions converge
to zero on the exact dead event, even if the upper row has no limit. -/
theorem cutoffTest_tendsto_zero_of_dead
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T U : ℝ≥0) (hTU : T ≤ U)
    (hQ : ContinuousOn (uncurry Q) (observationSet l u U))
    (hZero : ∀ q ∈ observationSet l u U,
      ¬ Function.Injective (fun i : Fin (n+1) => q.2 (.inr i)) → uncurry Q q = 0)
    (ω : Ω) (hDead : ¬ (T : WithTop ℝ≥0) < G.collisionTime ω) :
    Tendsto (fun j => cutoffTest C Q T j ω) atTop (𝓝 0) := by
  obtain ⟨r,_,_,hBad,_,hLower⟩ := capped_lower_tendsto_collision C T ω hDead
  let c (j : ℕ) : ℝ≥0 × (Idx → ℝ) := (min T (κ j ω),rawState C j (min T (κ j ω)) ω)
  have hMem (j : ℕ) : c j ∈ observationSet l u U :=
    capped_state_mem_observationSet C T U hTU j ω
  refine tendsto_of_subseq_tendsto fun z hz => ?_
  obtain ⟨v,hV,m,hm,hM⟩ := (observationSet_isCompact (n := n) l u U).tendsto_subseq
    (x := c ∘ z) (fun i => hMem (z i))
  have hSub : Tendsto (fun i => c (z (m i))) atTop (𝓝 v) := hM
  have hNm : Tendsto (z ∘ m) atTop atTop := hz.comp hm.tendsto_atTop
  have hEq (i : Fin (n+1)) : v.2 (.inr i) = G.path r ω i := by
    have hCoord := (((continuous_apply (Sum.inr i : Idx)).comp continuous_snd).tendsto v).comp hSub
    exact tendsto_nhds_unique hCoord (((continuous_apply i).tendsto (G.path r ω)).comp (hLower.comp hNm))
  have hFace : ¬ Function.Injective (fun i : Fin (n+1) => v.2 (.inr i)) := by
    intro hinj
    exact hBad (fun i j hij => hinj ((hEq i).trans (hij.trans (hEq j).symm)))
  have hLimit := (hQ v hV).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSub
      (Eventually.of_forall fun i => hMem (z (m i))))
  rw [hZero v hV hFace] at hLimit
  exact ⟨m,hLimit⟩

/-- The compact stopped values converge to the literal strictly killed
test, with the same collision convention at observation equality. -/
theorem cutoffTest_tendsto_killedTest
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T U : ℝ≥0) (hTU : T ≤ U)
    (hQ : ContinuousOn (uncurry Q) (observationSet l u U))
    (hZero : ∀ q ∈ observationSet l u U,
      ¬ Function.Injective (fun i : Fin (n+1) => q.2 (.inr i)) → uncurry Q q = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun j => cutoffTest C Q T j ω) atTop (𝓝 (killedTest C Q T ω)) := by
  filter_upwards [cutoffTest_eventually_eq_of_live C] with ω hLive
  by_cases h : (T : WithTop ℝ≥0) < G.collisionTime ω
  · exact tendsto_const_nhds.congr' (hLive Q T h).symm
  · simpa only [killedTest,ite_eq_right h] using cutoffTest_tendsto_zero_of_dead C Q T U hTU hQ hZero ω h

/-- Conditional compact zero increments pass to the actual killed
process on the same original event. Positive remaining-time continuity
on the closed physical interlacing carrier supplies domination. -/
theorem killedTest_setIntegral_increment_zero
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω)
    (hQ : ContinuousOn (uncurry Q) (observationSet l u t))
    (hZero : ∀ q ∈ observationSet l u t,
      ¬ Function.Injective (fun i : Fin (n+1) => q.2 (.inr i)) → uncurry Q q = 0)
    (hMean : ∀ j, Integrable (fun ω => cutoffTest C Q t j ω-cutoffTest C Q s j ω) P ∧
      (∫ ω in A, cutoffTest C Q t j ω-cutoffTest C Q s j ω ∂P) = 0) :
    Integrable (fun ω => killedTest C Q t ω-killedTest C Q s ω) P ∧
      (∫ ω in A, killedTest C Q t ω-killedTest C Q s ω ∂P) = 0 := by
  obtain ⟨M,hM⟩ := (observationSet_isCompact (n := n) l u t).exists_bound_of_continuousOn hQ
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A (cutoffTest C Q t) (cutoffTest C Q s)
    (killedTest C Q t) (killedTest C Q s) (fun _ => M+M) (fun j => (hMean j).1) (integrable_const _)
    (fun j => Eventually.of_forall fun ω => ?_)
    (cutoffTest_tendsto_killedTest C Q t t le_rfl hQ hZero)
    (cutoffTest_tendsto_killedTest C Q s t hst hQ hZero) (fun j => (hMean j).2)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact hM _ (capped_state_mem_observationSet C t t le_rfl j ω)
  · exact hM _ (capped_state_mem_observationSet C s t hst j ω)

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
