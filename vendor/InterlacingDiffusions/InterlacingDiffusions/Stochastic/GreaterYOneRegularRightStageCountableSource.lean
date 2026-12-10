module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageCountableData
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomLive

/-! Arbitrary random physical lower starts are covered by bounded models on
the same original Brownian space. Their selection is measurable at time zero
in the autonomous lower filtration. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ ℱY : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (hYBa : ∀ i, StronglyAdapted ℱY (B (.inr i)))
  (hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B (.inr i) t ω-B (.inr i) s ω) inferInstance) (ℱY s) P)
  (hYJ : ℱY ≤ ℱ)
  (a b d : ℝ → ℝ) (I : Set ℝ) (wall : ℝ) (x : Fin n → ℝ) (y : Ω → Fin (n+1) → ℝ)

/-- Actual countably many bounded random-start models on the original basis,
with an initial measurable selection recovering every supplied initial state. -/
structure CountableSourceConstruction where
  localization : InitialChartLocalization ℱY I wall x y
  source : ∀ j, TwoFiltrationRandomSourceConstruction B hB ℱ ℱY hBa hind hYBa hindY hYJ
    a b d I wall x (localization.initial j)

/-- No deterministic lower bound on the initial fibre is required. All
localized models use the original probability measure and original noises. -/
theorem exists_countableSourceConstruction
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hwall : wall ∈ closure I) (hside : ∀ z ∈ I, z < wall)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a d I c k q = ⊤)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hyM : StronglyMeasurable[ℱY 0] y) (hy : ∀ ω, StrictMono (y ω))
    (hyI : ∀ ω i, y ω i ∈ insert wall I) (hxy : ∀ ω, greaterYInterlaces x (y ω))
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱY 0] N) :
    Nonempty (CountableSourceConstruction B hB ℱ ℱY hBa hind hYBa hindY hYJ a b d I wall x y) := by
  classical
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨J⟩ := exists_initialChartLocalization R.isOpen R.ordConnected hwall hside hyM hy hyI hxy
  have hS (j : ℕ) := exists_twoFiltration_randomSourceConstruction
    B hB ℱ ℱY hBa hind hYBa hindY hYJ a b d I wall x (J.initial j)
    R D Rd Dd hwall hside hc hk hq hSigma L hb (J.measurable_initial j) (J.strict_initial j)
    (fun ω i => J.exhaustion.chart_subset_state j (J.bound_initial j ω i)) (J.interlaces_initial j)
    (mem_insert_of_mem wall (J.exhaustion.cutoff_mem j)) (fun ω i => (J.bound_initial j ω i).1) hNullY
  exact ⟨⟨J,fun j => (hS j).some⟩⟩

namespace CountableSourceConstruction

variable {B hB ℱ ℱY hBa hind hYBa hindY hYJ a b d I wall x y}
  (C : CountableSourceConstruction B hB ℱ ℱY hBa hind hYBa hindY hYJ a b d I wall x y)

/-- The autonomous physical lower row after the original initial selection. -/
def lowerRow : LowerRow ℱY n I wall y where
  path := fun t ω => (C.source (C.localization.index ω)).lowerRow.path t ω
  adapted := fun t => (adapted_initial_nat_select C.localization.index C.localization.measurable_index
    (fun j => (C.source j).lowerRow.path) (fun j => (C.source j).lowerRow.adapted.adapted) t).stronglyMeasurable
  continuous := fun ω => (C.source (C.localization.index ω)).lowerRow.continuous ω
  initial := fun ω => ((C.source (C.localization.index ω)).lowerRow.initial ω).trans
    (C.localization.selected_initial ω)
  domain := fun ω => (C.source (C.localization.index ω)).lowerRow.domain ω

@[simp] theorem lowerRow_collisionTime (ω : Ω) :
    C.lowerRow.collisionTime ω = (C.source (C.localization.index ω)).lowerRow.collisionTime ω := rfl

/-- The actual compact common clock selected by the initial chart. -/
def clock (j : ℕ) (ω : Ω) : ℝ≥0 :=
  randomClock ((C.source (C.localization.index ω)).lowerRow.enlargeFiltration hYJ)
    (C.source (C.localization.index ω)).exhaustion
    (C.source (C.localization.index ω)).upper.gaps j ω

theorem clock_isStoppingTime (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (C.clock j ω : WithTop ℝ≥0)) :=
  isStoppingTime_initial_nat_select C.localization.index
    (C.localization.measurable_index.mono (hYJ 0) le_rfl)
    (fun k ω => (randomClock ((C.source k).lowerRow.enlargeFiltration hYJ)
      (C.source k).exhaustion (C.source k).upper.gaps j ω : WithTop ℝ≥0))
    (fun k => randomClock_isStoppingTime _ _ _ j)

theorem clocks_monotone (ω : Ω) : Monotone (fun j => C.clock j ω) :=
  randomClock_monotone _ _ _ ω

theorem lifetime_eq_sup_clocks (ω : Ω) :
    C.lowerRow.collisionTime ω = ⨆ j, (C.clock j ω : WithTop ℝ≥0) :=
  (randomLifetime_eq_collisionTime
    ((C.source (C.localization.index ω)).lowerRow.enlargeFiltration hYJ)
    (C.source (C.localization.index ω)).exhaustion
    (C.source (C.localization.index ω)).upper.gaps ω).symm

theorem clock_strict_before_collision (j : ℕ) (ω : Ω) :
    (C.clock j ω : WithTop ℝ≥0) < C.lowerRow.collisionTime ω :=
  randomClock_strict_lt_collisionTime _ _ _ j ω

/-- Actual upper path and each original moving push in one bounded model. -/
def branchUpperPath (j : ℕ) := randomPath
  ((C.source j).lowerRow.enlargeFiltration hYJ) (C.source j).exhaustion
  (C.source j).upper.gaps x (C.source j).upper.prefixes

def branchLowerPush (j : ℕ) := randomLowerPush
  ((C.source j).lowerRow.enlargeFiltration hYJ) (C.source j).exhaustion
  (C.source j).upper.gaps x (C.source j).upper.prefixes

def branchUpperPush (j : ℕ) := randomUpperPush
  ((C.source j).lowerRow.enlargeFiltration hYJ) (C.source j).exhaustion
  (C.source j).upper.gaps x (C.source j).upper.prefixes

def upperPath (t : ℝ≥0) (ω : Ω) := C.branchUpperPath (C.localization.index ω) t ω

def lowerPush (t : ℝ≥0) (ω : Ω) := C.branchLowerPush (C.localization.index ω) t ω

def upperPush (t : ℝ≥0) (ω : Ω) := C.branchUpperPush (C.localization.index ω) t ω

theorem upperPath_adapted : StronglyAdapted ℱ C.upperPath :=
  fun t => (adapted_initial_nat_select C.localization.index
    (C.localization.measurable_index.mono (hYJ 0) le_rfl) C.branchUpperPath
    (fun j => (randomPath_adapted _ _ _ _ _).adapted) t).stronglyMeasurable

theorem individual_pushes_adapted : StronglyAdapted ℱ C.lowerPush ∧ StronglyAdapted ℱ C.upperPush := by
  constructor
  · exact fun t => (adapted_initial_nat_select C.localization.index
      (C.localization.measurable_index.mono (hYJ 0) le_rfl) C.branchLowerPush
      (fun j => (C.source j).upper.individual_pushes_adapted.1.adapted) t).stronglyMeasurable
  · exact fun t => (adapted_initial_nat_select C.localization.index
      (C.localization.measurable_index.mono (hYJ 0) le_rfl) C.branchUpperPush
      (fun j => (C.source j).upper.individual_pushes_adapted.2.adapted) t).stronglyMeasurable

theorem upperPath_initial (ω : Ω) : C.upperPath 0 ω = x := randomPath_initial _ _ _ _ _ ω

def state (t : ℝ≥0) (ω : Ω) := Sum.elim (C.upperPath t ω) (C.lowerRow.path t ω)

theorem state_initial (ω : Ω) : C.state 0 ω = Sum.elim x (y ω) := by
  rw [state,C.upperPath_initial,C.lowerRow.initial]

end CountableSourceConstruction
end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
