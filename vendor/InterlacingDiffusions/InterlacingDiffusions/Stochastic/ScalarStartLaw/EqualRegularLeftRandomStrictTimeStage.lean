module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomFixedTimeStage
public import InterlacingDiffusions.Stochastic.MovingWallContactAtomlessness

/-! At a positive fixed time neither genuine moving contact carries mass.
The independently driven lower wall may itself reflect at the physical left endpoint. -/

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
local notation "J" => (Fin (n+1) ⊕ Fin (n+1))
local notation "H" => scalarInteriorHorizon

/-- Every genuine moving-wall contact is null at a positive fixed time
through the closed compact stop. Both endpoint alternatives of each
reflected lower Picard prefix are covered by scalar atomlessness. -/
theorem fixedTime_raw_strict_movingWalls
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω →
      (∀ i, (S j).lower.raw t ω i < (S j).rawX t ω i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k →
        (S j).rawX t ω i < (S j).lower.raw t ω k) := by
  let A (i : Fin (n+1)) := (S j).upperEquation (H j) i
  let B (k : Fin (n+1)) := ((S j).lower k).equation
  let yl := C.charts.lower.cutoff j
  let xh := C.charts.outer.cutoff j
  let G := C.gaps.enlargeFiltration C.lower_le
  let lo := G.stoppedWall (S j).lower.raw j yl (H j) (S j).lower.raw_continuous
  let hi := randomUpperWall (S j).lower G j xh
  let η (ω : Ω) := min (H j) (κ j ω)
  have hCut (ω : Ω) : η ω = κ j ω :=
    min_eq_right ((S j).cutoff_le_horizon ω)
  have hDom : Icc wall xh \ {wall} ⊆ I := C.charts.outer.chart_subset j
  have hyDom : Icc wall yl \ {wall} ⊆ I := C.charts.lower.chart_subset j
  have hSub : Icc wall yl ⊆ Icc wall xh :=
    Icc_subset_Icc le_rfl ((C.charts.lower_lt_inner j).trans (C.charts.inner_lt_outer j)).le
  have hRange (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ s ≤ η ω, (A i).path s ω ∈ Icc wall xh :=
    Eventually.of_forall fun ω s _ => (S j).upper.domain i ω s
  have hAo (i k : Fin (n+1)) :=
    (A i).fixedTime_reflectedWallContact_null_of_bcPlus (B k) (hInd i k) R true
      (C.charts.outer.wall_gap j) D hDom (C.charts.lower.wall_gap j) hSub
      (Dd.continuousOn_compact Rd hyDom).2 (hRange i) ht
  have hLo (i : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      (S j).lower.raw t ω i < (S j).rawX t ω i := by
    have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ η ω → s ≤ H j → lo i ω s = (B i).path s ω :=
      Eventually.of_forall fun ω s hs _ => (S j).lowerWalls_eq_raw ω (hs.trans_eq (hCut ω)) i
    have hNull := (hAo i i).1 hWall
    have hAE : ∀ᵐ ω ∂P, ¬ (t ≤ η ω ∧ t ≤ H j ∧ lo i ω t < hi i ω t ∧
        (A i).path t ω = (B i).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
    filter_upwards [hAE] with ω hω hκ
    have hη : t ≤ η ω := hκ.trans_eq (hCut ω).symm
    exact lt_of_le_of_ne (((S j).interlaces ω hκ).1 i) (fun he =>
      hω ⟨hη,hκ.trans ((S j).cutoff_le_horizon ω),C.walls_strictly_separated j i ω t,he.symm⟩)
  have hHi (i k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      (InterlacingWallIndices.equal (n+1)).upper i = some k →
      (S j).rawX t ω i < (S j).lower.raw t ω k := by
    by_cases hik : (InterlacingWallIndices.equal (n+1)).upper i = some k
    · have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ η ω → s ≤ H j → hi i ω s = (B k).path s ω := by
        apply Eventually.of_forall
        intro ω s hs _
        change randomUpperWall (S j).lower G j xh i ω s = _
        rw [randomUpperWall_of_rank _ _ _ _ hik]
        exact (S j).lowerWalls_eq_raw ω (hs.trans_eq (hCut ω)) k
      have hNull := (hAo i k).2 hWall
      have hAE : ∀ᵐ ω ∂P, ¬ (t ≤ η ω ∧ t ≤ H j ∧ lo i ω t < hi i ω t ∧
          (A i).path t ω = (B k).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
      filter_upwards [hAE] with ω hω hκ _
      have hη : t ≤ η ω := hκ.trans_eq (hCut ω).symm
      exact lt_of_le_of_ne ((InterlacingWallIndices.equal_weak_incidence ((S j).interlaces ω hκ)).2 i k hik)
        (fun he => hω ⟨hη,hκ.trans ((S j).cutoff_le_horizon ω),C.walls_strictly_separated j i ω t,he⟩)
    · exact Eventually.of_forall fun _ _ he => (hik he).elim
  filter_upwards [ae_all_iff.mpr hLo,ae_all_iff.mpr fun i => ae_all_iff.mpr (hHi i)]
    with ω hl hu hκ
  exact ⟨fun i => hl i hκ,fun i k => hu i k hκ⟩

/-- At every positive deterministic time, the actual surviving block
lies in the strict interior in the exact equal-size merged order. -/
theorem Glued.fixedTime_blockPath_rank_interior (G : Glued C)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      C.blockPath t ω ∘ equalFlowRankEquiv (n+1) ∈ interiorStrictChamber I (2*(n+1)) := by
  filter_upwards [G.block_paths,G.fixedTime_blockPath_mem_interior (C := C) Rd Dd ht,
    ae_all_iff.mpr fun j => C.fixedTime_raw_strict_movingWalls R D Rd Dd hInd j ht] with ω hp hi hS hτ
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp hτ
  obtain ⟨hL,hU⟩ := hS j hj.le
  refine ⟨?_,fun i => hi hτ (equalFlowRankEquiv (n+1) i)⟩
  rw [← hp j t hj.le]
  change StrictMono (Sum.elim ((S j).rawX t ω) ((S j).lower.raw t ω) ∘ equalFlowRankEquiv (n+1))
  apply InterlacingWallIndices.strictMono_equal_rank_of_incidence ((S j).rawX t ω) ((S j).lower.raw t ω)
  · intro i k he
    have hEq : i = k := Option.some.inj he
    subst k
    exact hL i
  · exact hU

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence
