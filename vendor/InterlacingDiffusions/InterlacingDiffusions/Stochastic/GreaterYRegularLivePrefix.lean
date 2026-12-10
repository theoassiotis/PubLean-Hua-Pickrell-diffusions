module

public import InterlacingDiffusions.Stochastic.GreaterYRegularStageConstruction

/-! Live physical-prefix readouts and cofinal observations of the actual
greater-Y regular construction. The upper path and each individual push
are read from their original compact equations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage.StageConstruction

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

local notation "κ" => (fun j => clock G (C.delta j) (scalarInteriorHorizon j))
local notation "X" => GreaterYRegularCompactStage.path G C.delta x C.prefixes
local notation "LP" => GreaterYRegularCompactStage.lowerPush G C.delta x C.prefixes
local notation "UP" => GreaterYRegularCompactStage.upperPush G C.delta x C.prefixes

/-- Both actual rows solve their original equations on the same lower
clock; the lower pushes charge the fixed physical walls. -/
def upperPrefix (j : ℕ) (i : Fin n) := upperEquation G (C.prefixes j) i

def lowerPrefix (j : ℕ) (i : Fin (n+1)) :=
  lowerEquation G (δ := C.delta j) (T := scalarInteriorHorizon j) i

theorem clock_strict_before_collision (j : ℕ) (ω : Ω) :
    (κ j ω : WithTop ℝ≥0) < G.collisionTime ω :=
  clock_strict_lt_collisionTime G (C.delta_pos j) (C.gap j) _ ω

/-- Every live observation is eventually inside every compact prefix.
At those times the actual compact upper and frozen lower states agree
with the original live paths. -/
theorem eventually_observe_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.collisionTime ω →
      ∀ᶠ j : ℕ in atTop, t < κ j ω ∧
        (fun i => ((C.prefixes j).equation i).path (min t (κ j ω)) ω) = X t ω ∧
        walls G (C.delta j) (scalarInteriorHorizon j) (min t (κ j ω)) ω = G.path t ω := by
  filter_upwards [C.patch] with ω hp t ht
  have hl : (t : WithTop ℝ≥0) < lifetime G C.delta ω :=
    ht.trans_eq (lifetime_eq_collisionTime G C.delta C.delta_pos C.delta_zero C.gap ω).symm
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G C.delta ω t).mp hl
  refine eventually_atTop.mpr ⟨j,fun k hjk => ?_⟩
  have hk := hj.trans_le (clocks_monotone G C.delta C.delta_pos C.delta_antitone C.gap ω hjk)
  refine ⟨hk,?_,?_⟩
  · rw [min_eq_left hk.le]
    exact funext fun i => (hp k t hk.le i).1
  · rw [min_eq_left hk.le]
    exact walls_eq_path G _ _ ω hk.le

/-- Simultaneous physical interlacing of the continuous live upper and
lower paths, allowing either lower physical reflecting contact. -/
theorem interlaces_before_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.collisionTime ω →
      greaterYInterlaces (X t ω) (G.path t ω) := by
  filter_upwards [C.patch] with ω hp t ht
  have hl : (t : WithTop ℝ≥0) < lifetime G C.delta ω :=
    ht.trans_eq (lifetime_eq_collisionTime G C.delta C.delta_pos C.delta_zero C.gap ω).symm
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G C.delta ω t).mp hl
  have h := prefix_interlaces G (C.prefixes j) ω t hj.le
  have he : (fun i => ((C.prefixes j).equation i).path t ω) = X t ω :=
    funext fun i => (hp j t hj.le i).1
  rwa [he] at h

/-- The original upper path and both separate pushes are continuous at
every live time, simultaneously on one event of probability one. -/
theorem path_push_continuousAt_before_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.collisionTime ω →
      ContinuousAt (fun s => X s ω) t ∧ ContinuousAt (fun s => LP s ω) t ∧
        ContinuousAt (fun s => UP s ω) t := by
  filter_upwards [C.patch] with ω hp t ht
  have hl : (t : WithTop ℝ≥0) < lifetime G C.delta ω :=
    ht.trans_eq (lifetime_eq_collisionTime G C.delta C.delta_pos C.delta_zero C.gap ω).symm
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G C.delta ω t).mp hl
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

/-- Each original moving-contact push is adapted in its own right. -/
theorem individual_pushes_adapted : StronglyAdapted ℱ LP ∧ StronglyAdapted ℱ UP := by
  have hWall (j : ℕ) (i : Fin (n+1)) :
      Adapted ℱ (fun t ω => wallPath G (C.delta j) (scalarInteriorHorizon j) i ω t) :=
    fun t => ((continuous_apply i).comp_stronglyMeasurable (walls_adapted G _ _ t)).measurable
  have hPush (j : ℕ) (i : Fin n) :=
    (C.prefixes j).individual_regulators_adapted (fun i => hWall j i.castSucc)
      (fun i => hWall j i.succ) i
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

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage.StageConstruction
