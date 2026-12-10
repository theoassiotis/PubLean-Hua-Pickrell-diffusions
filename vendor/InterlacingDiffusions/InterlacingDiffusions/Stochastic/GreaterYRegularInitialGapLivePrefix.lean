module

public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapConstruction

/-! Exact common-prefix observations of the constructed random physical
rows, with continuous live paths and both individual moving pushes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage.StageConstruction
open GreaterYRegularInitialGapStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  {G : EqualFiniteMixedRandomStage.LowerFamily P YB hYB ℱ hYBa hindY a d l u y}
  {J : EqualRegularLeftStage.RandomStageGaps ℱ y} {ξ : Fin n → Ω → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}


variable (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G J ξ)

include C

local notation "κ" => (fun j => clock G J j)
local notation "X" => GreaterYRegularInitialGapStage.path G J ξ C.prefixes
local notation "LP" => GreaterYRegularInitialGapStage.lowerPush G J ξ C.prefixes
local notation "UP" => GreaterYRegularInitialGapStage.upperPush G J ξ C.prefixes

/-- Genuine upper equation on the common physical lower clock. -/
def upperPrefix (j : ℕ) (i : Fin n) :=
  ((C.prefixes j).equation i).restrictPrefix (κ j)
    (Eventually.of_forall fun ω => clock_le_horizon G J j ω)
    (stoppedWall G J j i.castSucc)
    (stoppedWall G J j i.succ)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- Genuine lower equation reflecting at both original physical walls. -/
def lowerPrefix (j : ℕ) (i : Fin (n+1)) :=
  (G j i).equation.restrictPrefix (κ j)
    (Eventually.of_forall fun ω => clock_le_horizon G J j ω)
    (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

theorem lifetime_ae_eq_collisionTime :
    lifetime G J =ᵐ[P] ScalarStartLaw.reflectedFirstCollisionTime G.path := by
  filter_upwards [C.lower_patch,C.lower_regular] with ω hp hc
  exact GreaterYRegularInitialGapStage.lifetime_eq_collisionTime G J ω hp hc.1

/-- Every live time eventually reads exactly the actual compact upper
path and frozen lower walls, on one common event of probability one. -/
theorem eventually_observe_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < ScalarStartLaw.reflectedFirstCollisionTime G.path ω →
      ∀ᶠ j : ℕ in atTop, t < κ j ω ∧
        (fun i => ((C.prefixes j).equation i).path (min t (κ j ω)) ω) = X t ω ∧
        (fun i => stoppedWall G J j i ω t) = G.path t ω := by
  filter_upwards [C.patch,C.lower_patch,C.lower_regular] with ω hp hl hc t ht
  have hLife := GreaterYRegularInitialGapStage.lifetime_eq_collisionTime G J ω hl hc.1
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G J ω t).mp (hLife ▸ ht)
  have hm := clocks_monotone G J ω hl
  filter_upwards [eventually_ge_atTop j] with k hk
  have htk := hj.trans_le (hm hk)
  refine ⟨htk,?_,?_⟩
  · rw [min_eq_left htk.le]
    exact funext fun i => (hp k t htk.le i).1
  · funext i
    rw [stoppedWall_eq_path G J ω hl k i t,min_eq_left htk.le]

theorem interlaces_before_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < ScalarStartLaw.reflectedFirstCollisionTime G.path ω →
      greaterYInterlaces (X t ω) (G.path t ω) := by
  filter_upwards [C.patch,C.lower_patch,C.lower_regular] with ω hp hl hc t ht
  have hLife := GreaterYRegularInitialGapStage.lifetime_eq_collisionTime G J ω hl hc.1
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G J ω t).mp (hLife ▸ ht)
  intro i
  have h := (C.prefixes j).bounds i ω t
  have htT := hj.le.trans (clock_le_horizon G J j ω)
  have hw (k : Fin (n+1)) :
      stoppedWall G J j k ω t = G.path t ω k := by
    rw [stoppedWall_eq_path G J ω hl j k t,min_eq_left hj.le]
  have he : ((C.prefixes j).equation i).path t ω = X t ω i := (hp j t hj.le i).1
  simpa only [min_eq_left htT,hw,he] using h

theorem path_push_continuousAt_before_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < ScalarStartLaw.reflectedFirstCollisionTime G.path ω →
      ContinuousAt (fun s => X s ω) t ∧ ContinuousAt (fun s => LP s ω) t ∧
        ContinuousAt (fun s => UP s ω) t := by
  filter_upwards [C.patch,C.lower_patch,C.lower_regular] with ω hp hl hc t ht
  have hLife := GreaterYRegularInitialGapStage.lifetime_eq_collisionTime G J ω hl hc.1
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G J ω t).mp (hLife ▸ ht)
  have he : ∀ᶠ s in 𝓝 t, s ≤ κ j ω := by
    filter_upwards [Iio_mem_nhds hj] with s hs
    exact hs.le
  have hL (i : Fin n) := ((C.prefixes j).actual_push_geometry i ω).1
  have hU (i : Fin n) := ((C.prefixes j).actual_push_geometry i ω).2.1
  refine ⟨((C.prefixes j).continuous ω).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi hL).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi hU).continuousAt.congr_of_eventuallyEq ?_⟩
  · exact he.mono fun s hs => funext fun i => (hp j s hs i).1.symm
  · exact he.mono fun s hs => funext fun i => (hp j s hs i).2.1.symm
  · exact he.mono fun s hs => funext fun i => (hp j s hs i).2.2.symm

/-- Both original moving-contact regulators are adapted separately. -/
theorem individual_pushes_adapted : StronglyAdapted ℱ LP ∧ StronglyAdapted ℱ UP := by
  have hPush (j : ℕ) (i : Fin n) :=
    (C.prefixes j).individual_regulators_adapted
      (fun i => stoppedWall_adapted G J j i.castSucc)
      (fun i => stoppedWall_adapted G J j i.succ) i
  have hL : StronglyAdapted ℱ LP := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted ℱ _
      (fun j => (hPush j i).1) t).measurable).stronglyMeasurable
  refine ⟨hL,?_⟩
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  change Measurable[ℱ t] (fun ω => LP t ω i -
    ywLifetimePatch (fun j s α => ((C.prefixes j).equation i).lowerPush α s -
      ((C.prefixes j).equation i).upperPush α s) t ω)
  exact ((measurable_pi_apply i).comp (hL t).measurable).sub
    ((ywLifetimePatch_stronglyAdapted ℱ _ (fun j => ((C.prefixes j).equation i).regulator_adapted)) t).measurable

end InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage.StageConstruction
