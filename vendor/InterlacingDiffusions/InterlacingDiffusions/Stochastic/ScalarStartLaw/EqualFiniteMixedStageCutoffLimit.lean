module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedStageSequence
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedPhysicalLower
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedStageGluing
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit

/-! Removal of the actual finite mixed lower cutoffs. Compactness of
the closed physical upper row suffices at a finite lower death. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ s) P}

namespace StageSequence

variable {a b d : ℝ → ℝ} {l u c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d l u c x y)

variable (E : ScalarTwoRegularExtension a d l u)

variable (G : LowerPhysicalFamily (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (y := y) E)

local notation "Z" => lowerPhysicalPath E G
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "τ" => C.jointLifetime
local notation "Idx" => (Fin (n+1) ⊕ Fin (n+1))

/-- Every stopped observation lies in this closed compact physical box. -/
def observationBox (l u : ℝ) (T : ℝ≥0) : Set (ℝ≥0 × (Idx → ℝ)) :=
  Icc 0 T ×ˢ univ.pi (fun _ => Icc l u)

theorem observationBox_isCompact (l u : ℝ) (T : ℝ≥0) :
    IsCompact (observationBox (n := n) l u T) :=
  isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)

theorem capped_state_mem_observationBox (T U : ℝ≥0) (hTU : T ≤ U) (j : ℕ) (ω : Ω) :
    (min T (κ j ω), (S j).blockPath (min T (κ j ω)) ω) ∈ observationBox l u U := by
  let r := min T (κ j ω)
  have h := (S j).trace_mem T ω r le_rfl
  refine ⟨⟨zero_le,(min_le_left _ _).trans hTU⟩,mem_univ_pi.mpr fun i => ?_⟩
  have hi := h.2 i (mem_univ _)
  cases i with
  | inl i => exact hi
  | inr i => exact ⟨hi.1,hi.2.trans (S j).cutoff_lt_upperWall.le⟩

def cutoffTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  Q (min T (κ j ω)) ((S j).blockPath (min T (κ j ω)) ω)

def killedTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  if (T : WithTop ℝ≥0) < τ ω then Q T (C.blockPath T ω) else 0

theorem cutoffTest_eventually_eq_of_live (hG : Glued C) :
    ∀ᵐ ω ∂P, ∀ (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0),
      (T : WithTop ℝ≥0) < τ ω →
      (fun j => C.cutoffTest Q T j ω) =ᶠ[atTop] fun _ => C.killedTest Q T ω := by
  filter_upwards [hG.clock_mono,hG.block_paths] with ω hm he Q T hT
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω T).mp hT
  filter_upwards [eventually_ge_atTop j] with k hk
  have hk' : T ≤ κ k ω := hj.le.trans (hm hk)
  simp only [cutoffTest,killedTest,min_eq_left hk',ite_eq_left hT,he k T hk']

private theorem clock_tendsto_of_finite_lifetime (ω : Ω)
    (hMono : Monotone fun j => κ j ω) {U : ℝ≥0} (hU : τ ω = (U : WithTop ℝ≥0)) :
    Tendsto (fun j => κ j ω) atTop (𝓝 U) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω r).mp ((WithTop.coe_lt_coe.mpr hr).trans_eq hU.symm)
    exact eventually_atTop.mpr ⟨j,fun m hm => hj.trans_le (hMono hm)⟩
  · intro r hr
    exact Eventually.of_forall fun j => (WithTop.coe_le_coe.mp
      ((le_iSup (fun m => (κ m ω : WithTop ℝ≥0)) j).trans_eq hU)).trans_lt hr

/-- The lower stopped coordinates converge to the true lower killing face
even when an upper coordinate need not have a limit. -/
theorem capped_lower_tendsto_killing_face (hlu : l < u)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      ∃ U : ℝ≥0, U ≤ T ∧ τ ω = (U : WithTop ℝ≥0) ∧
        (¬ Function.Injective (Z U ω) ∨ ∃ i, Z U ω i = u) ∧
        Tendsto (fun j => (S j).lower.raw (min T (κ j ω)) ω) atTop (𝓝 (Z U ω)) := by
  filter_upwards [C.cutoff_ae_monotone,C.lowerPhysical_stage_agreement E G hlu hNull,
    C.lowerPhysical_killing_face E G hlu hNull, lowerPhysicalPath_regular E G hlu]
    with ω hM hP hF hZ hD
  have ht := le_of_not_gt hD
  obtain ⟨U,hU⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := T)) ht)
  have hUT : U ≤ T := WithTop.coe_le_coe.mp (hU.trans_le ht)
  have hT := C.clock_tendsto_of_finite_lifetime ω hM hU.symm
  have hc : Tendsto (fun j => min T (κ j ω)) atTop (𝓝 U) := by
    simpa only [min_eq_right hUT] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min hT
  refine ⟨U,hUT,hU.symm,hF U hU.symm,?_⟩
  exact ((hZ.1.tendsto U).comp hc).congr' (Eventually.of_forall fun j =>
    (hP j (min T (κ j ω)) (min_le_right _ _)).symm)

include E G in
/-- A continuous test which vanishes at the lower physical death faces has
a zero cutoff limit at death. Compactness supplies upper subsequences. -/
theorem cutoffTest_tendsto_zero_of_dead (hlu : l < u)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T U : ℝ≥0) (hTU : T ≤ U)
    (hQ : ContinuousOn (Function.uncurry Q) (observationBox l u U))
    (hZero : ∀ q ∈ observationBox l u U,
      (¬ Function.Injective (fun k : Fin (n+1) => q.2 (.inr k)) ∨
        ∃ k : Fin (n+1), q.2 (.inr k) = u) → Function.uncurry Q q = 0) :
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      Tendsto (fun j => C.cutoffTest Q T j ω) atTop (𝓝 0) := by
  filter_upwards [C.capped_lower_tendsto_killing_face E G hlu hNull T] with ω hD hDead
  obtain ⟨d,_,_,hFace,hY⟩ := hD hDead
  let c (j : ℕ) : ℝ≥0 × (Idx → ℝ) := (min T (κ j ω), (S j).blockPath (min T (κ j ω)) ω)
  have hMem (j : ℕ) : c j ∈ observationBox l u U :=
    C.capped_state_mem_observationBox T U hTU j ω
  refine tendsto_of_subseq_tendsto fun z hz => ?_
  obtain ⟨v,hV,m,hm,hM⟩ := (observationBox_isCompact (n := n) l u U).tendsto_subseq
    (x := c ∘ z) (fun i => hMem (z i))
  have hSub : Tendsto (fun i => c (z (m i))) atTop (𝓝 v) := hM
  have hNm : Tendsto (z ∘ m) atTop atTop := hz.comp hm.tendsto_atTop
  have hEq (k : Fin (n+1)) : v.2 (.inr k) = Z d ω k := by
    have h₁ : Tendsto (fun j => (c (z (m j))).2 (.inr k)) atTop (𝓝 (v.2 (.inr k))) :=
      (((continuous_apply (Sum.inr k : Idx)).comp continuous_snd).tendsto v).comp hSub
    have h₂ : Tendsto (fun j => (c (z (m j))).2 (.inr k)) atTop (𝓝 (Z d ω k)) :=
      ((continuous_apply k).tendsto (Z d ω)).comp (hY.comp hNm)
    exact tendsto_nhds_unique h₁ h₂
  have hFace' : (¬ Function.Injective (fun k : Fin (n+1) => v.2 (.inr k)) ∨
      ∃ k : Fin (n+1), v.2 (.inr k) = u) := by
    rcases hFace with hc | ⟨k,hk⟩
    · exact Or.inl (fun h => hc (fun i j hij => h ((hEq i).trans (hij.trans (hEq j).symm))))
    · exact Or.inr ⟨k,(hEq k).trans hk⟩
  have hLimit := (hQ v hV).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSub
      (Eventually.of_forall fun i => hMem (z (m i))))
  rw [hZero v hV hFace'] at hLimit
  exact ⟨m,hLimit⟩

include E G in
/-- Pass every signed compact closed-exit increment to the strict
killed mixed source law. -/
theorem killedTest_setIntegral_increment_zero (hG : Glued C) (hlu : l < u)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (s t : ℝ≥0) (hst : s ≤ t) (A₀ : Set Ω)
    (hQ : ContinuousOn (Function.uncurry Q) (observationBox l u t))
    (hZero : ∀ q ∈ observationBox l u t,
      (¬ Function.Injective (fun k : Fin (n+1) => q.2 (.inr k)) ∨
        ∃ k : Fin (n+1), q.2 (.inr k) = u) → Function.uncurry Q q = 0)
    (hMean : ∀ j, Integrable (fun ω => C.cutoffTest Q t j ω-C.cutoffTest Q s j ω) P ∧
      (∫ ω in A₀, C.cutoffTest Q t j ω-C.cutoffTest Q s j ω ∂P) = 0) :
    Integrable (fun ω => C.killedTest Q t ω-C.killedTest Q s ω) P ∧
      (∫ ω in A₀, C.killedTest Q t ω-C.killedTest Q s ω ∂P) = 0 := by
  have hv (r : ℝ≥0) (hr : r ≤ t) :
      ∀ᵐ ω ∂P, Tendsto (fun j => C.cutoffTest Q r j ω) atTop (𝓝 (C.killedTest Q r ω)) := by
    filter_upwards [C.cutoffTest_eventually_eq_of_live hG,
      C.cutoffTest_tendsto_zero_of_dead E G hlu hNull Q r t hr hQ hZero] with ω hLive hDead
    by_cases h : (r : WithTop ℝ≥0) < τ ω
    · exact tendsto_const_nhds.congr' (hLive Q r h).symm
    · simpa only [killedTest,ite_eq_right h] using hDead h
  obtain ⟨M,hM⟩ := (observationBox_isCompact (n := n) l u t).exists_bound_of_continuousOn hQ
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀ (C.cutoffTest Q t) (C.cutoffTest Q s)
    (C.killedTest Q t) (C.killedTest Q s) (fun _ => M + M) (fun j => (hMean j).1) (integrable_const _)
    (fun j => Eventually.of_forall fun ω => ?_) (hv t le_rfl) (hv s hst) (fun j => (hMean j).2)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact hM _ (C.capped_state_mem_observationBox t t le_rfl j ω)
  · exact hM _ (C.capped_state_mem_observationBox s t hst j ω)

end StageSequence
end InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
