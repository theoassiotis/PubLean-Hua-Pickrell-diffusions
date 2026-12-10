module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomStageGluing
public import InterlacingDiffusions.Stochastic.ScalarOneWallAtomlessness
public import InterlacingDiffusions.Kernel.TerminalInverseFibreRanks

/-! The actual equal-size state stays weakly interlaced while live.
Positive deterministic surviving observations lie in the original interior. -/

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
local notation "τ" => C.jointLifetime
local notation "Y" => RandomLowerFamily.path C.lower

/-- Every live upper and lower coordinate is in the half-closed physical
state space, and the lower row is strictly ordered. -/
theorem Glued.state_mem_halfClosed (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      (∀ i, C.blockPath t ω i ∈ insert wall I) ∧ StrictMono (Y t ω) := by
  filter_upwards [G.block_paths,C.rawY_eq_path] with ω hp hy t ht
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp ht
  have hRank := (S j).lower_strict ω hj.le
  refine ⟨?_,(hy j t hj.le) ▸ hRank⟩
  rw [← hp j t hj.le]
  intro i
  cases i with
  | inl i =>
    exact C.charts.outer.chart_subset_state j ((S j).upper.domain i ω t)
  | inr i =>
    exact C.charts.lower.chart_subset_state j (((S j).lower i).domain ω t)

theorem Glued.blockPath_rank_weak (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      Monotone (C.blockPath t ω ∘ equalFlowRankEquiv (n+1)) := by
  filter_upwards [C.interlaces_before_lifetime G.block_paths] with ω hp t ht
  exact monotone_equalFlowRankEquiv (hp t ht)

/-- Actual scalar dual reflection has no positive-time atom at its
physical left endpoint. The joint surviving X row lies above Y. -/
theorem Glued.fixedTime_blockPath_mem_interior (G : Glued C)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → ∀ i, C.blockPath t ω i ∈ I := by
  have hA (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ¬ ((t : WithTop ℝ≥0) < (C.lower i).lifetime ω ∧ Y t ω i = wall) := by
    apply ae_iff.mpr
    have h := (C.lower i).fixedTime_singleton_zero_before_lifetime_of_bcPlus Rd Dd ht wall
    have hm : Measurable ((C.lower i).path t) :=
      (((C.lower i).path_adapted t).mono (ℱY.le t)).measurable
    rw [Measure.map_apply hm (measurableSet_singleton _),Measure.restrict_apply
      (hm (measurableSet_singleton _))] at h
    have he : {ω | ¬ ¬ ((t : WithTop ℝ≥0) < (C.lower i).lifetime ω ∧ Y t ω i = wall)} =
        (C.lower i).path t ⁻¹' {wall} ∩ {ω | (t : WithTop ℝ≥0) < (C.lower i).lifetime ω} := by
      ext ω
      simp only [mem_ofPred_eq,not_not,mem_inter_iff,mem_preimage,mem_singleton_iff,RandomLowerFamily.path]
      exact and_comm
    rw [he]
    exact h
  filter_upwards [G.state_mem_halfClosed,C.lt_jointLifetime_iff_no_collision G.lifetime_eq,
    C.interlaces_before_lifetime G.block_paths,ae_all_iff.mpr hA] with ω hm hl hU ha hLive i
  have hL (k : Fin (n+1)) : Y t ω k ∈ I := by
    have h₁ := (hm t hLive).1 (.inr k)
    exact (mem_insert_iff.mp h₁).resolve_left (fun he => ha k ⟨((hl t).mp hLive).2 k,he⟩)
  cases i with
  | inr k => exact hL k
  | inl k =>
    have hx := (hm t hLive).1 (.inl k)
    refine (mem_insert_iff.mp hx).resolve_left ?_
    intro he
    have hgt : wall < Y t ω k := C.charts.side _ (hL k)
    have hle := (hU t hLive).1 k
    change C.upperPath t ω k = wall at he
    rw [he] at hle
    exact (not_le_of_gt hgt) hle

/-- Weakly interlacing interior carrier for the deterministic observation
used in the order-separated terminal test. -/
theorem Glued.fixedTime_blockPath_rank_weak_interior (G : Glued C)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      Monotone (C.blockPath t ω ∘ equalFlowRankEquiv (n+1)) ∧
      ∀ i, C.blockPath t ω i ∈ I := by
  filter_upwards [G.blockPath_rank_weak,G.fixedTime_blockPath_mem_interior (C := C) Rd Dd ht] with ω hr hi h
  exact ⟨hr t h,hi h⟩

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence
