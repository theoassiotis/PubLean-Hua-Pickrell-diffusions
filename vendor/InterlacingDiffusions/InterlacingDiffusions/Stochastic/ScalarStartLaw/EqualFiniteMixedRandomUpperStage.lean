module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomClock
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency

/-! Genuine moving walls for the mixed equal-size random stage. The
rightmost upper coordinate reflects at the physical right endpoint
on every stage. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
  (raw : ℕ → ℝ≥0 → Ω → Fin (n+1) → ℝ) (y : Ω → Fin (n+1) → ℝ)
  (c u : ℝ) (hYc : ∀ j ω, Continuous (raw j · ω))

local notation "ranked" => InterlacingWallIndices.equal (n+1)
local notation "κ" => clock raw y c u
local notation "lo" => wallPath raw y c u hYc

/-- Physical upper right boundary in the last slot, with the other
slots using the next lower coordinate. -/
def upperWall (j : ℕ) : Fin (n+1) → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (lo j) u (ranked).upper

local notation "hi" => upperWall raw y c u hYc

theorem upperWall_last (j : ℕ) : hi j (Fin.last n) = fun _ => ContinuousMap.const _ u := by
  funext ω
  rw [upperWall,InterlacingWallIndices.wall,
    InterlacingWallIndices.equal_upper_eq_none_of_last (by simp)]

theorem upperWall_of_rank (j : ℕ) {i k : Fin (n+1)} (hk : (ranked).upper i = some k) :
    hi j i = lo j k := by
  funext ω
  rw [upperWall,InterlacingWallIndices.wall,hk]

theorem wall_lower_apply (j : ℕ) (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) :
    lo j i ω t = walls raw y c u j t ω i := rfl

theorem walls_separated (hCu : c < u) (hI : ∀ j ω, raw j 0 ω = y ω)
    (hy : ∀ ω, StrictMono (y ω)) (hStart : ∀ ω i, y ω i < c)
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) :
    lo j i ω t < hi j i ω t := by
  have h := raw_before_clock raw y c u hCu.le hI hy hStart hYc j ω
    (min_le_right t (κ j ω))
  by_cases he : i = Fin.last n
  · rw [he,upperWall_last,ContinuousMap.const_apply,wall_lower_apply]
    exact (h.2 _).trans_lt (rightCap_lt hCu j)
  · obtain ⟨k,hk⟩ := all_ranked_except_last i he
    rw [upperWall_of_rank raw y c u hYc j hk,wall_lower_apply,wall_lower_apply]
    exact h.1 ((ranked).ordered i i k (InterlacingWallIndices.equal_lower i) hk)

theorem walls_domain {l : ℝ}
    (hD : ∀ j ω t i, raw j t ω i ∈ Icc l u)
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) :
    l ≤ lo j i ω t ∧ hi j i ω t ≤ u := by
  refine ⟨(hD j ω _ i).1,?_⟩
  by_cases he : i = Fin.last n
  · rw [he,upperWall_last,ContinuousMap.const_apply]
  · obtain ⟨k,hk⟩ := all_ranked_except_last i he
    rw [upperWall_of_rank raw y c u hYc j hk]
    exact (hD j ω _ k).2

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l : ℝ}

local notation "σ" => (fun z => Real.sqrt (2*a z))

/-- Upper compact SDER stages using the original primal coefficients. -/
theorem exists_upperPrefixes
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lx : ℝ≥0) (hb : LipschitzOnWith Lx b (Ioo l u))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ Icc l u)
    (hYad : ∀ j, StronglyAdapted ℱ (raw j)) (hyM : Measurable[ℱ 0] y)
    (hD : ∀ j ω t i, raw j t ω i ∈ Icc l u)
    (hCu : c < u) (hI : ∀ j ω, raw j 0 ω = y ω)
    (hy : ∀ ω, StrictMono (y ω)) (hStart : ∀ ω i, y ω i < c)
    (hxy : ∀ ω, equalInterlaces x (y ω)) :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b l u
      (scalarInteriorHorizon j) (lo j) (hi j) (fun i _ => x i)) := by
  obtain ⟨N,hbC,hσ,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dₗ Dᵤ Lx hb
  have hUpAd (j : ℕ) (i : Fin (n+1)) : Adapted ℱ (fun t ω => hi j i ω t) :=
    InterlacingWallIndices.wall_adapted ℱ _ _ _ i (wallPath_adapted raw y c u ℱ hYad hyM hYc j)
  have hStartLo (j : ℕ) (i : Fin (n+1)) (ω : Ω) : lo j i ω 0 ≤ x i := by
    rw [wall_lower_apply,walls_initial raw y c u hI]
    exact (hxy ω).1 i
  have hStartHi (j : ℕ) (i : Fin (n+1)) (ω : Ω) : x i ≤ hi j i ω 0 := by
    by_cases he : i = Fin.last n
    · rw [he,upperWall_last,ContinuousMap.const_apply]
      exact (hx _).2
    · obtain ⟨k,hk⟩ := all_ranked_except_last i he
      rw [upperWall_of_rank raw y c u hYc j hk,wall_lower_apply,walls_initial raw y c u hI]
      exact (InterlacingWallIndices.equal_weak_incidence (hxy ω)).2 i k hk
  have hEx (j : ℕ) := exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull
    b σ l u hlu.le Lx hbC hσ scalarLinearYWModulus N
    (fun p hp q hq _ => hN p hp q hq) (fun i _ => x i) (fun _ => stronglyMeasurable_const)
    (lo j) (hi j) (wallPath_adapted raw y c u ℱ hYad hyM hYc j) (hUpAd j) (scalarInteriorHorizon j)
    (fun i ω t _ => walls_separated raw y c u hYc hCu hI hy hStart j ω t i)
    (hStartLo j) (hStartHi j)
    (fun i ω t _ => walls_domain raw y c u hYc hD j ω t i)
  exact ⟨fun j => (hEx j).some⟩

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage
