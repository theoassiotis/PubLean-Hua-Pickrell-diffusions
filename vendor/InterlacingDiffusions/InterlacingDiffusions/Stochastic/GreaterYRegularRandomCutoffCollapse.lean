module

public import InterlacingDiffusions.Stochastic.GreaterYRegularRandomLivePrefix
public import InterlacingDiffusions.Stochastic.GreaterYRegularCutoffCollapse

/-! Compact cutoff collapse on the actual random physical stages.
The only death event is lower collision, including collision at observation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularRandomStage
open GreaterYRegularCompactStage (observationSet observationSet_isCompact)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  {G : EqualFiniteMixedRandomStage.LowerFamily P YB hYB ℱ hYBa hindY a d l u y}
  {δ : ℕ → ℝ} {ξ : Fin n → Ω → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G δ ξ)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "κ" => (fun j => clock G (δ j) j)
local notation "X" => path G δ ξ C.prefixes
local notation "τ" => ScalarStartLaw.reflectedFirstCollisionTime G.path

def rawState (j : ℕ) (t : ℝ≥0) (ω : Ω) : Idx → ℝ :=
  Sum.elim (fun i => ((C.prefixes j).equation i).path t ω) (G.raw j t ω)

def state (t : ℝ≥0) (ω : Ω) : Idx → ℝ := Sum.elim (X t ω) (G.path t ω)

def cutoffTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  Q (min T (κ j ω)) (rawState C j (min T (κ j ω)) ω)

def killedTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  if (T : WithTop ℝ≥0) < τ ω then Q T (state C T ω) else 0

theorem capped_state_mem_observationSet (T U : ℝ≥0) (hTU : T ≤ U) (j : ℕ) (ω : Ω) :
    (min T (κ j ω),rawState C j (min T (κ j ω)) ω) ∈ observationSet l u U := by
  let r := min T (κ j ω)
  have hr : r ≤ κ j ω := min_le_right _ _
  have hrT : r ≤ scalarInteriorHorizon j := hr.trans (clock_le_horizon G (δ j) j ω)
  refine ⟨⟨⟨zero_le,(min_le_left _ _).trans hTU⟩,mem_univ_pi.mpr ?_⟩,?_⟩
  · intro i
    cases i with
    | inl i => exact (C.prefixes j).domain i ω _
    | inr i => exact G.raw_mem j ω r i
  · intro i
    have h := (C.prefixes j).bounds i ω r
    have he : min r (interlacingGapExit (δ j) (G.raw j) (scalarInteriorHorizon j) ω)=r := min_eq_left hr
    simpa only [rawState,Sum.elim_inl,Sum.elim_inr,GreaterYRegularRandomCompactStage.stoppedWall,
      stoppedInterlacingWalls,ContinuousMap.coe_mk,GreaterYRegularRandomStage.lowerPath_eq_raw,
      min_eq_left hrT,he] using h

theorem cutoffTest_eventually_eq_of_live :
    ∀ᵐ ω ∂P, ∀ (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0),
      (T : WithTop ℝ≥0) < τ ω →
      (fun j => cutoffTest C Q T j ω) =ᶠ[atTop] fun _ => killedTest C Q T ω := by
  filter_upwards [C.eventually_observe_live,C.lower_patch] with ω hLive hp Q T hT
  filter_upwards [hLive T hT] with j hj
  have hLower := hp j T (hj.1.le.trans (clock_le_horizon G (δ j) j ω))
  have hUpper := hj.2.1
  rw [min_eq_left hj.1.le] at hUpper
  simp only [cutoffTest,killedTest,ite_eq_left hT,rawState,state,min_eq_left hj.1.le,hUpper,hLower]

include C in
/-- At death the capped clocks approach the actual first collision,
while the continuous patched lower row approaches a noninjective value. -/
theorem capped_lower_tendsto_collision (T : ℝ≥0) (ω : Ω)
    (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω)
    (hc : Continuous (G.path · ω))
    (hDead : ¬ (T : WithTop ℝ≥0) < τ ω) :
    ∃ r ≤ T, τ ω = (r : WithTop ℝ≥0) ∧ ¬ Injective (G.path r ω) ∧
      Tendsto (fun j => min T (κ j ω)) atTop (𝓝 r) ∧
      Tendsto (fun j => G.raw j (min T (κ j ω)) ω) atTop (𝓝 (G.path r ω)) := by
  have hLe : τ ω ≤ (T : WithTop ℝ≥0) := le_of_not_gt hDead
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hLe)
  have hrT : r ≤ T := WithTop.coe_le_coe.mp (hr ▸ hLe)
  have hColl : ω ∈ collisionEvent G.path r := by
    by_contra hno
    have hlt := (ScalarStartLaw.lt_reflectedFirstCollisionTime_iff_of_continuous G.path r ω hc).mpr hno
    exact (lt_irrefl (r : WithTop ℝ≥0)) (hlt.trans_eq hr.symm)
  obtain ⟨s,hs,hbad⟩ := hColl
  have hsr : s=r := by
    apply le_antisymm hs
    by_contra! hlt
    have hLive := (ScalarStartLaw.lt_reflectedFirstCollisionTime_iff_of_continuous G.path s ω hc).mp
      ((WithTop.coe_lt_coe.mpr hlt).trans_eq hr)
    exact hLive ⟨s,le_rfl,hbad⟩
  have hLife := lifetime_eq_collisionTime G δ C.delta_pos C.delta_zero C.gap ω hp hc
  have hClock : Tendsto (fun j => κ j ω) atTop (𝓝 r) := by
    apply tendsto_order.mpr
    constructor
    · intro p hp'
      have hpLife : (p : WithTop ℝ≥0) < lifetime G δ ω :=
        ((WithTop.coe_lt_coe.mpr hp').trans_eq hr).trans_eq hLife.symm
      obtain ⟨j,hj⟩ := (lt_lifetime_iff G δ ω p).mp hpLife
      exact eventually_atTop.mpr ⟨j,fun k hjk => hj.trans_le
        (clocks_monotone G δ C.delta_pos C.delta_antitone C.gap ω hp hjk)⟩
    · intro p hp'
      exact Eventually.of_forall fun j => (WithTop.coe_le_coe.mp
        ((le_iSup (fun k => (κ k ω : WithTop ℝ≥0)) j).trans_eq (hLife.trans hr.symm))).trans_lt hp'
  have hCap : Tendsto (fun j => min T (κ j ω)) atTop (𝓝 r) := by
    simpa only [min_eq_right hrT] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min hClock
  have hRaw : (fun j => G.path (min T (κ j ω)) ω) = fun j => G.raw j (min T (κ j ω)) ω :=
    funext fun j => hp j _ ((min_le_right _ _).trans (clock_le_horizon G (δ j) j ω))
  exact ⟨r,hrT,hr.symm,hsr ▸ hbad,hCap,by rw [← hRaw]; exact (hc.tendsto r).comp hCap⟩

/-- Continuous compact tests that vanish on lower collisions converge
to zero on the exact dead event, even if the upper row has no limit. -/
theorem cutoffTest_tendsto_zero_of_dead
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T U : ℝ≥0) (hTU : T ≤ U)
    (hQ : ContinuousOn (uncurry Q) (observationSet l u U))
    (hZero : ∀ q ∈ observationSet l u U,
      ¬ Function.Injective (fun i : Fin (n+1) => q.2 (.inr i)) → uncurry Q q = 0)
    (ω : Ω)
    (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω)
    (hc : Continuous (G.path · ω))
    (hDead : ¬ (T : WithTop ℝ≥0) < τ ω) :
    Tendsto (fun j => cutoffTest C Q T j ω) atTop (𝓝 0) := by
  obtain ⟨r,_,_,hBad,_,hLower⟩ := capped_lower_tendsto_collision C T ω hp hc hDead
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
  filter_upwards [cutoffTest_eventually_eq_of_live C,C.lower_patch,C.lower_regular] with ω hLive hp hc
  by_cases h : (T : WithTop ℝ≥0) < τ ω
  · exact tendsto_const_nhds.congr' (hLive Q T h).symm
  · simpa only [killedTest,ite_eq_right h] using cutoffTest_tendsto_zero_of_dead C Q T U hTU hQ hZero ω hp hc.1 h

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

theorem state_initial (ω : Ω) : state C 0 ω=Sum.elim (fun i => ξ i ω) (y ω) := by
  rw [state,path_initial,G.path_initial]

theorem state_adapted : StronglyAdapted ℱ (state C) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  cases i with
  | inl i => exact (measurable_pi_apply i).comp (path_adapted G δ ξ C.prefixes t).measurable
  | inr i => exact (measurable_pi_apply i).comp (G.path_adapted t).measurable

theorem cutoffTest_zero (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (j : ℕ) (ω : Ω) :
    cutoffTest C Q 0 j ω=Q 0 (state C 0 ω) := by
  have hX : (fun i => ((C.prefixes j).equation i).path 0 ω)=fun i => ξ i ω :=
    funext fun i => (C.prefixes j).initial i ω
  simp only [cutoffTest,zero_min,rawState,hX,G.raw_initial,state_initial]

theorem killedTest_zero (Q : ℝ≥0 → (Idx → ℝ) → ℝ) :
    killedTest C Q 0 =ᵐ[P] fun ω => Q 0 (state C 0 ω) := by
  filter_upwards [C.lower_regular] with ω hc
  have hy : StrictMono (y ω) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ)<2) (C.delta_pos 0)).trans_le (C.gap 0 ω i))
  have h0 : (0 : WithTop ℝ≥0) < τ ω := by
    apply (ScalarStartLaw.lt_reflectedFirstCollisionTime_iff_of_continuous G.path 0 ω hc.1).mpr
    rintro ⟨s,hs,hbad⟩
    have he : s=0 := le_antisymm hs zero_le
    subst s
    rw [G.path_initial] at hbad
    exact hbad hy.injective
  simp only [killedTest,WithTop.coe_zero,ite_eq_left h0]

/-- Every random initial determinant test is integrable by the same
compact physical-carrier bound used for cutoff domination. -/
theorem initialTest_integrable
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (U : ℝ≥0)
    (hQ : ContinuousOn (uncurry Q) (observationSet l u U)) :
    Integrable (fun ω => Q 0 (state C 0 ω)) P := by
  have hMem (ω : Ω) : ((0 : ℝ≥0),state C 0 ω) ∈ observationSet l u U := by
    have h := capped_state_mem_observationSet C 0 U zero_le 0 ω
    have he : rawState C 0 0 ω=state C 0 ω := by
      have hX : (fun i => ((C.prefixes 0).equation i).path 0 ω)=fun i => ξ i ω :=
        funext fun i => (C.prefixes 0).initial i ω
      simp only [rawState,hX,G.raw_initial,state_initial]
    simpa only [zero_min,he] using h
  let e (ω : Ω) : observationSet (n := n) l u U := ⟨(0,state C 0 ω),hMem ω⟩
  have he : Measurable e := (measurable_const.prodMk
    (((state_adapted C) 0).mono (ℱ.le 0)).measurable).subtype_mk
  have hMeas : Measurable (fun ω => Q 0 (state C 0 ω)) :=
    (continuousOn_iff_continuous_domRestrict.mp hQ).measurable.comp he
  obtain ⟨M,hM⟩ := (observationSet_isCompact (n := n) l u U).exists_bound_of_continuousOn hQ
  exact (integrable_const M).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun ω => hM _ (hMem ω))

omit C in
/-- Pure compact collision collapse: the observations may use arbitrary
measurably selected cofinal clocks. Only the compact carrier, convergence
of the lower row, and the actual collision trace enter this limit. -/
theorem compactObservation_lowerCollision_tendsto_zero
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (U : ℝ≥0)
    (hQ : ContinuousOn (uncurry Q) (observationSet l u U))
    (hZero : ∀ q ∈ observationSet l u U,
      ¬ Injective (fun i : Fin (n+1) => q.2 (.inr i)) → uncurry Q q=0)
    (c : ℕ → ℝ≥0 × (Idx → ℝ)) (hMem : ∀ j, c j ∈ observationSet l u U)
    (v₀ : Fin (n+1) → ℝ) (hBad : ¬ Injective v₀)
    (hLower : Tendsto (fun j i => (c j).2 (.inr i)) atTop (𝓝 v₀)) :
    Tendsto (fun j => uncurry Q (c j)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun z hz => ?_
  obtain ⟨v,hV,m,hm,hM⟩ := (observationSet_isCompact (n := n) l u U).tendsto_subseq
    (x := c ∘ z) (fun i => hMem (z i))
  have hSub : Tendsto (fun i => c (z (m i))) atTop (𝓝 v) := hM
  have hNm : Tendsto (z ∘ m) atTop atTop := hz.comp hm.tendsto_atTop
  have hEq (i : Fin (n+1)) : v.2 (.inr i)=v₀ i := by
    have hCoord := (((continuous_apply (Sum.inr i : Idx)).comp continuous_snd).tendsto v).comp hSub
    exact tendsto_nhds_unique hCoord (((continuous_apply i).tendsto v₀).comp (hLower.comp hNm))
  have hFace : ¬ Injective (fun i : Fin (n+1) => v.2 (.inr i)) := by
    intro hinj
    exact hBad (fun i j hij => hinj ((hEq i).trans (hij.trans (hEq j).symm)))
  have hLimit := (hQ v hV).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSub
      (Eventually.of_forall fun i => hMem (z (m i))))
  rw [hZero v hV hFace] at hLimit
  exact ⟨m,hLimit⟩

end InterlacingDiffusions.Stochastic.GreaterYRegularRandomStage
