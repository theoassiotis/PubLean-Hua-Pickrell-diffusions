module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageConstruction
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageJoined

/-! Live readouts of the actual opposite unequal right-regular stages. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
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
local notation "LP" => lowerPush G E C.delta x C.prefixes
local notation "UP" => upperPush G E C.delta x C.prefixes

/-- The actual upper equation with both moving-wall regulators through the
closed common clock. -/
def upperPrefix (j : ℕ) (i : Fin n) :=
  ((C.prefixes j).equation i).restrictPrefix (κ j)
    (Eventually.of_forall (clock_le_horizon G _ _ _))
    (lower G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) i)
    (upper G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

theorem clocks_monotone (ω : Ω) : Monotone (fun j => κ j ω) := by
  intro j k hjk
  exact clock_mono G (C.delta_pos k) (C.delta_pos j) (C.delta_antitone hjk)
    (E.ordered j k hjk) (C.gap j) (scalarInteriorHorizon_monotone hjk) ω

theorem clock_strict_before_collision (j : ℕ) (ω : Ω) :
    (κ j ω : WithTop ℝ≥0) < G.collisionTime ω :=
  clock_strict_lt_collisionTime G (C.delta_pos j) (fun _ => C.gap j) _ ω

theorem lifetime_eq_collision (ω : Ω) : lifetime G E C.delta ω = G.collisionTime ω :=
  lifetime_eq_collisionTime G E C.delta C.delta_pos C.delta_zero (fun j _ => C.gap j) ω

/-- Every strictly surviving observation eventually lies strictly inside
all compact stages. The actual upper path and both pushes are retained. -/
theorem eventually_observe_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.collisionTime ω →
      ∀ᶠ j : ℕ in atTop, t < κ j ω ∧
        (∀ i, ((C.prefixes j).equation i).path t ω = X t ω i ∧
          ((C.prefixes j).equation i).lowerPush ω t = LP t ω i ∧
          ((C.prefixes j).equation i).upperPush ω t = UP t ω i) ∧
        walls G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) t ω = G.path t ω := by
  filter_upwards [C.patch] with ω hp t ht
  have hl : (t : WithTop ℝ≥0) < lifetime G E C.delta ω := ht.trans_eq (C.lifetime_eq_collision ω).symm
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G E C.delta ω t).mp hl
  refine eventually_atTop.mpr ⟨j,fun k hjk => ?_⟩
  have hk := hj.trans_le (C.clocks_monotone ω hjk)
  exact ⟨hk,fun i => hp k t hk.le i,walls_eq_path G _ _ _ ω t hk.le⟩

/-- Both rows interlace at every live time, including physical right-wall
contacts; neither exterior artificial wall is an upper regulator. -/
theorem interlaces_before_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.collisionTime ω →
      greaterYInterlaces (X t ω) (G.path t ω) := by
  filter_upwards [C.patch] with ω hp t ht
  have hl : (t : WithTop ℝ≥0) < lifetime G E C.delta ω := ht.trans_eq (C.lifetime_eq_collision ω).symm
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G E C.delta ω t).mp hl
  have htT := hj.le.trans (clock_le_horizon G _ _ _ ω)
  intro i
  have hb := (C.prefixes j).bounds i ω t
  rw [min_eq_left htT] at hb
  have hw := walls_eq_path G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) ω t hj.le
  change walls G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) t ω i.castSucc ≤
    ((C.prefixes j).equation i).path t ω ∧
    ((C.prefixes j).equation i).path t ω ≤
    walls G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) t ω i.succ at hb
  rw [hw] at hb
  have he : ((C.prefixes j).equation i).path t ω = X t ω i := (hp j t hj.le i).1
  rwa [he] at hb

/-- Actual live upper states and each individual push are continuous. -/
theorem continuousAt_before_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.collisionTime ω →
      ContinuousAt (fun s => X s ω) t ∧
      (∀ i, ContinuousAt (fun s => LP s ω i) t ∧ ContinuousAt (fun s => UP s ω i) t) := by
  have hc := ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
    ((C.prefixes j).equation i).continuous_lower.and ((C.prefixes j).equation i).continuous_upper
  filter_upwards [C.patch,hc] with ω hp hc t ht
  have hl : (t : WithTop ℝ≥0) < lifetime G E C.delta ω := ht.trans_eq (C.lifetime_eq_collision ω).symm
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G E C.delta ω t).mp hl
  have he (i : Fin n) : (fun s => X s ω i) =ᶠ[𝓝 t] fun s => ((C.prefixes j).equation i).path s ω := by
    filter_upwards [Iio_mem_nhds hj] with s hs
    exact (hp j s hs.le i).1.symm
  refine ⟨continuousAt_pi.mpr fun i => ?_,fun i => ?_⟩
  · have hci : Continuous (fun s => ((C.prefixes j).equation i).path s ω) :=
      (continuous_apply i).comp ((C.prefixes j).continuous ω)
    exact hci.continuousAt.congr_of_eventuallyEq (he i)
  · have hL : (fun s => LP s ω i) =ᶠ[𝓝 t] fun s => ((C.prefixes j).equation i).lowerPush ω s := by
      filter_upwards [Iio_mem_nhds hj] with s hs
      exact (hp j s hs.le i).2.1.symm
    have hU : (fun s => UP s ω i) =ᶠ[𝓝 t] fun s => ((C.prefixes j).equation i).upperPush ω s := by
      filter_upwards [Iio_mem_nhds hj] with s hs
      exact (hp j s hs.le i).2.2.symm
    exact ⟨(hc j i).1.continuousAt.congr_of_eventuallyEq hL,
      (hc j i).2.continuousAt.congr_of_eventuallyEq hU⟩

/-- Each original moving-contact push is adapted in its own right. -/
theorem individual_pushes_adapted : StronglyAdapted ℱ LP ∧ StronglyAdapted ℱ UP := by
  have hWall (j : ℕ) (i : Fin (n+1)) :
      Adapted ℱ (fun t ω => wallPath G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) i ω t) :=
    fun t => ((continuous_apply i).comp_stronglyMeasurable (walls_adapted G _ _ _ t)).measurable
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

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.StageConstruction
