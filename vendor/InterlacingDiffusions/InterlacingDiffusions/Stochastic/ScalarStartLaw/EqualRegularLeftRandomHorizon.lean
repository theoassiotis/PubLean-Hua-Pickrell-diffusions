module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomFixedTimeStage
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon
public import InterlacingDiffusions.Stochastic.ReflectedChangeMeasure

/-! The original absorbing-left random-start upper equations under
absolutely continuous horizon changes, with both genuine moving pushes. -/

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
local notation "τ" => C.jointLifetime
local notation "Y" => RandomLowerFamily.path C.lower

local notation "GJ" => C.gaps.enlargeFiltration C.lower_le
local notation "lo" => (fun j => (GJ).stoppedWall (S j).lower.raw j (C.charts.lower.cutoff j)
  (scalarInteriorHorizon j) (S j).lower.raw_continuous)
local notation "upWall" => (fun j => randomUpperWall (S j).lower GJ j (C.charts.outer.cutoff j))
local notation "w" => InterlacingWallIndices.equal (n+1)

/-- The original upper equation at its common random compact cutoff. -/
def upperPrefix (j : ℕ) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i)
      (fun z => Real.sqrt (2*a z)) b (lo j i) (upWall j i) (κ j) :=
  ((S j).upper.equation i).restrictPrefix (κ j)
    (Eventually.of_forall ((S j).cutoff_le_horizon))
    (lo j i) (upWall j i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- Equality to the genuine moving walls at every contact of the glued X
coordinate, including simultaneous contact with the physical left wall. -/
theorem Glued.upper_contacts (G : Glued C) (i : Fin (n+1)) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
      (((C.upperPrefix j i).path t ω = lo j i ω t) →
        oneWallLowerContactGap w true wall i (C.observation t ω) = 0) ∧
      (((C.upperPrefix j i).path t ω = upWall j i ω t) →
        oneWallUpperContactGap w true wall i (C.observation t ω) = 0) := by
  filter_upwards [G.patches,C.rawY_eq_path] with ω hp hy j t ht
  have hx := (hp j t ht i).1
  constructor
  · intro h
    apply (oneWallLowerContactGap_zero_iff w true wall i _).mpr
    refine Or.inl ⟨i,InterlacingWallIndices.equal_lower i,?_⟩
    exact hx.symm.trans (h.trans (((S j).lowerWalls_eq_raw ω ht i).trans (congrFun (hy j t ht) i)))
  · intro h
    apply (oneWallUpperContactGap_zero_iff w true wall i _).mpr
    change (S j).rawX t ω i = randomUpperWall (S j).lower GJ j (C.charts.outer.cutoff j) i ω t at h
    by_cases hi : i = Fin.last n
    · subst i
      rw [randomUpperWall_last,ContinuousMap.const_apply] at h
      have hChart := ((S j).upper_mem_closedChart ω ht (Fin.last n)).2
      rw [h] at hChart
      exact (not_le_of_gt (C.charts.inner_lt_outer j) hChart).elim
    · obtain ⟨k,hk⟩ := all_ranked_except_last i hi
      rw [randomUpperWall_of_rank _ _ _ _ hk] at h
      exact Or.inl ⟨k,hk,hx.symm.trans (h.trans
        (((S j).lowerWalls_eq_raw ω ht k).trans (congrFun (hy j t ht) k)))⟩

/-- The literal upper pushes and Brownian drivers survive an absolutely
continuous tilt under which those drivers are Brownian on the same
filtration. Both contact sets are the source moving gaps. -/
def Glued.reflectedContactHorizon (G : Glued C)
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hBQ : ∀ i, IsBrownianReal (XB i) Q)
    (hindQ : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hAC : Q ≪ P) (T : ℝ≥0) (hSurvive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω) :
    ReflectedContactHorizon Q hBQ ℱ hXBa hindQ a b
      (oneWallLowerContactGap w true wall) (oneWallUpperContactGap w true wall) C.observation T :=
  ReflectedContactHorizon.of_aligned_prefixes C.upperLowerPush C.upperUpperPush
    C.upper_pushes_adapted.1 C.upper_pushes_adapted.2 κ lo upWall
    (fun j i => (C.upperPrefix j i).changeMeasure (hBQ i) (hindQ i) hAC)
    (hSurvive.mono fun ω ht => Exists.imp (fun _ => le_of_lt) ((C.lt_jointLifetime_iff ω T).mp ht))
    (fun i => (G.patches.filter_mono hAC.ae_le).mono fun _ h j t ht => h j t ht i)
    (fun i => (G.upper_contacts (C := C) i).filter_mono hAC.ae_le)

/-- The first physical lower regulator on the lower-only filtration. -/
def lowerPhysicalPush (t : ℝ≥0) (ω : Ω) : ℝ := (C.lower 0).push t ω

theorem lowerPhysicalPush_adapted : StronglyAdapted ℱY C.lowerPhysicalPush :=
  (C.lower 0).push_adapted

/-- The actual lower regulator equals the first compact lower push
through every joint cutoff. -/
theorem lowerPhysicalPush_eq_prefix :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ((S j).lower 0).equation.lowerPush ω t = C.lowerPhysicalPush t ω := by
  filter_upwards [C.lower_comparison] with ω h j t ht
  have hj : t ≤ RandomLowerFamily.stageClock C.lower (C.gaps.scale j ω) j ω :=
    (ht.trans (C.cutoff_le_lowerStage j ω)).trans_eq (h j).1
  exact ((h j).2 t (hj.trans (RandomLowerFamily.stageClock_le_physical C.lower _ j ω))).2 0

/-- There is no physical right X push in this branch, and only the
first lower coordinate can have a left push before death. -/
theorem Glued.inactive_physical_pushes (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      C.upperUpperPush t ω (Fin.last n) = 0 ∧ ∀ i, i ≠ 0 → (C.lower i).push t ω = 0 := by
  filter_upwards [G.patches,C.lower_comparison,ae_all_iff.mpr fun j => (S j).inactive_pushes]
    with ω hp hl hP t ht
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp ht
  have hStage := (hj.le.trans (C.cutoff_le_lowerStage j ω)).trans_eq (hl j).1
  have hLower := (hl j).2 t (hStage.trans (RandomLowerFamily.stageClock_le_physical C.lower _ j ω))
  exact ⟨((hp j t hj.le (Fin.last n)).2.2).symm.trans (hP j t hj.le).1,
    fun i hi => (hLower.2 i).symm.trans (((hP j t hj.le).2 i).2 hi)⟩

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence
