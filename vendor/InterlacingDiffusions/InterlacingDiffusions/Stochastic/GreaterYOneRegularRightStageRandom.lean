module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageConstruction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomGeometry

/-! Time-zero measurable gap selection for compact random starts. No uniform
initial lower-row gap is assumed, and the physical right wall stays live. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Ω → Fin (n+1) → ℝ} (G : LowerRow ℱ n I wall y)
  (E : ScalarOneWallExhaustion I false wall)
  (J : EqualRegularLeftStage.RandomStageGaps ℱ y)

/-- A fixed sample viewed as a deterministic continuous path. -/
private def sampleRow (ω : Ω) : LowerRow (⊥ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
    n I wall (fun _ => y ω) where
  path := fun t _ => G.path t ω
  adapted := fun _ => stronglyMeasurable_const
  continuous := fun _ => G.continuous ω
  initial := fun _ => G.initial ω
  domain := fun _ => G.domain ω

def randomSensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := sensor G (J.scale j ω) (E.cutoff j) t ω

def randomClock (j : ℕ) (ω : Ω) : ℝ≥0 := clock G (J.scale j ω) (E.cutoff j) (scalarInteriorHorizon j) ω

theorem randomSensor_adapted (j : ℕ) : StronglyAdapted ℱ (randomSensor G E J j) := fun t =>
  (adapted_initial_nat_select J.index J.measurable_index
    (fun q => sensor G (EqualRegularLeftStage.initialGapScale (q+j)) (E.cutoff j))
    (fun q => (sensor_adapted G _ _).adapted) t).stronglyMeasurable

theorem randomSensor_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => randomSensor G E J j t ω) :=
  sensor_continuous G _ _ ω

theorem randomClock_isStoppingTime (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (randomClock G E J j ω : WithTop ℝ≥0)) :=
  isStoppingTime_initial_nat_select J.index J.measurable_index
    (fun q ω => (clock G (EqualRegularLeftStage.initialGapScale (q+j)) (E.cutoff j) (scalarInteriorHorizon j) ω : WithTop ℝ≥0))
    (fun q => clock_isStoppingTime G _ _ _)

theorem randomClock_le_horizon (j : ℕ) (ω : Ω) : randomClock G E J j ω ≤ scalarInteriorHorizon j :=
  clock_le_horizon G _ _ _ ω

theorem randomClock_pos (hleft : ∀ j ω i, E.cutoff j < y ω i) (j : ℕ) (ω : Ω) :
    0 < randomClock G E J j ω :=
  clock_pos (sampleRow G ω) (J.positive j ω) (fun _ => J.initial_gap j ω)
    (fun _ => hleft j ω) (scalarInteriorHorizon_pos j) ()

theorem randomClock_monotone (ω : Ω) : Monotone (fun j => randomClock G E J j ω) := by
  intro j k hjk
  exact clock_mono (sampleRow G ω) (J.positive k ω) (J.positive j ω) (J.antitone ω hjk)
    (E.ordered j k hjk) (J.initial_gap j ω) (scalarInteriorHorizon_monotone hjk) ()

def randomWalls (j : ℕ) (t : ℝ≥0) (ω : Ω) : Fin (n+1) → ℝ :=
  G.path (min t (randomClock G E J j ω)) ω

theorem randomWalls_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => randomWalls G E J j t ω) :=
  (G.continuous ω).comp (continuous_id.min continuous_const)

theorem randomWalls_adapted (j : ℕ) : StronglyAdapted ℱ (randomWalls G E J j) := by
  have he : stoppedProcess G.path (fun ω => (randomClock G E J j ω : WithTop ℝ≥0)) = randomWalls G E J j := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  rw [← he]
  exact G.adapted.stoppedProcess G.continuous (randomClock_isStoppingTime G E J j)

theorem randomWalls_initial (j : ℕ) (ω : Ω) : randomWalls G E J j 0 ω = y ω := by
  simp [randomWalls,G.initial]

theorem randomWalls_eq_path (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ randomClock G E J j ω) :
    randomWalls G E J j t ω = G.path t ω := by
  simp only [randomWalls,min_eq_left ht]

theorem random_strictMono_through (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ randomClock G E J j ω) :
    StrictMono (G.path t ω) :=
  strictMono_through (sampleRow G ω) (J.positive j ω) (fun _ => J.initial_gap j ω) _ () t ht

theorem random_domain_through (hleft : ∀ j ω i, E.cutoff j ≤ y ω i)
    (hside : ∀ z ∈ I, z < wall) (j : ℕ) (ω : Ω) (t : ℝ≥0)
    (ht : t ≤ randomClock G E J j ω) (i : Fin (n+1)) : G.path t ω i ∈ Icc (E.cutoff j) wall :=
  domain_through (sampleRow G ω) (J.positive j ω) (fun _ => J.initial_gap j ω)
    (fun _ => hleft j ω) hside _ () t ht i

def randomWallPath (j : ℕ) (i : Fin (n+1)) (ω : Ω) : C(ℝ≥0,ℝ) :=
  ⟨fun t => randomWalls G E J j t ω i,(continuous_apply i).comp (randomWalls_continuous G E J j ω)⟩

def randomLower (j : ℕ) (i : Fin n) := randomWallPath G E J j i.castSucc

def randomUpper (j : ℕ) (i : Fin n) := randomWallPath G E J j i.succ

def randomLifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ j, (randomClock G E J j ω : WithTop ℝ≥0)

theorem randomLifetime_eq_collisionTime (ω : Ω) : randomLifetime G E J ω = G.collisionTime ω :=
  lifetime_eq_collisionTime (sampleRow G ω) E (fun j => J.scale j ω)
    (fun j => J.positive j ω) (J.tends_zero ω) (fun j _ => J.initial_gap j ω) ()

theorem randomLifetime_isStoppingTime : IsStoppingTime ℱ (randomLifetime G E J) := by
  intro t
  have he : {ω | randomLifetime G E J ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (randomClock G E J j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [randomLifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => randomClock_isStoppingTime G E J j t

theorem lt_randomLifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < randomLifetime G E J ω ↔ ∃ j, t < randomClock G E J j ω := by
  simp only [randomLifetime,lt_iSup_iff,WithTop.coe_lt_coe]

theorem randomClock_strict_lt_collisionTime (j : ℕ) (ω : Ω) :
    (randomClock G E J j ω : WithTop ℝ≥0) < G.collisionTime ω := by
  apply (G.lt_collisionTime_iff ω _).mpr
  rintro ⟨s,hs,hcoll⟩
  exact hcoll (random_strictMono_through G E J j ω s hs).injective

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
