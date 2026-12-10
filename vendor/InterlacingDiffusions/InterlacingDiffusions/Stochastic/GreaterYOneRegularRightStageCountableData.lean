module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageTwoFiltrations
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibrePaste

/-! Countable initial-chart localization uses actual time-zero events and
bounded fallback initial states on the original probability space. It never
conditions the Brownian law or changes the analytic kernel exhaustion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {n : ℕ} {I : Set ℝ} {wall : ℝ} {x : Fin n → ℝ} {y : Ω → Fin (n+1) → ℝ}

/-- Actual bounded initial models selected on a measurable initial partition. -/
structure InitialChartLocalization (ℱ : Filtration ℝ≥0 mΩ) (I : Set ℝ) (wall : ℝ)
    (x : Fin n → ℝ) (y : Ω → Fin (n+1) → ℝ) where
  exhaustion : ScalarOneWallExhaustion I false wall
  index : Ω → ℕ
  measurable_index : Measurable[ℱ 0] index
  initial : ℕ → Ω → Fin (n+1) → ℝ
  measurable_initial : ∀ j, StronglyMeasurable[ℱ 0] (initial j)
  strict_initial : ∀ j ω, StrictMono (initial j ω)
  interlaces_initial : ∀ j ω, greaterYInterlaces x (initial j ω)
  bound_initial : ∀ j ω i, initial j ω i ∈ Icc (exhaustion.cutoff j) wall
  selected_initial : ∀ ω, initial (index ω) ω = y ω
  initial_in_range : ∀ j ω, ∃ ω', initial j ω = y ω'

/-- Arbitrary strict physical random starts admit a countable bounded-chart
localization without a uniform bound or uniform positive gap. -/
theorem exists_initialChartLocalization [Nonempty Ω]
    (hopen : IsOpen I) (hI : OrdConnected I) (hwall : wall ∈ closure I)
    (hside : ∀ z ∈ I, z < wall) (hyM : StronglyMeasurable[ℱ 0] y)
    (hy : ∀ ω, StrictMono (y ω)) (hyI : ∀ ω i, y ω i ∈ insert wall I)
    (hxy : ∀ ω, greaterYInterlaces x (y ω)) :
    Nonempty (InitialChartLocalization ℱ I wall x y) := by
  classical
  let ω₀ : Ω := Classical.choice inferInstance
  obtain ⟨W,hW⟩ := ScalarOneWallExhaustion.exists_for_initial (isLower := false)
    hopen hI hwall (by simpa using hside) (hyI ω₀ 0)
  let Fits (ω : Ω) (j : ℕ) := W.cutoff j < y ω 0
  have hFits (ω : Ω) : ∃ j, Fits ω j := by
    rcases hyI ω 0 with he | hi
    · exact ⟨0,by change W.cutoff 0 < y ω 0; rw [he]; exact W.wall_gap 0⟩
    · exact W.covers _ hi
  have hmFits (j : ℕ) : MeasurableSet[ℱ 0] {ω | Fits ω j} :=
    measurableSet_lt measurable_const ((continuous_apply (0 : Fin (n+1))).comp_stronglyMeasurable hyM).measurable
  let index (ω : Ω) := Nat.find (hFits ω)
  have hmindex : Measurable[ℱ 0] index := measurable_find hFits hmFits
  let Y (j : ℕ) (ω : Ω) := if Fits ω j then y ω else y ω₀
  have hmY (j : ℕ) : StronglyMeasurable[ℱ 0] (Y j) :=
    (hyM.measurable.piecewise (hmFits j) measurable_const).stronglyMeasurable
  have hYS (j : ℕ) (ω : Ω) : StrictMono (Y j ω) := by
    by_cases h : Fits ω j
    · simpa only [Y,ite_eq_left h] using hy ω
    · simpa only [Y,ite_eq_right h] using hy ω₀
  have hYI (j : ℕ) (ω : Ω) : greaterYInterlaces x (Y j ω) := by
    by_cases h : Fits ω j
    · simpa only [Y,ite_eq_left h] using hxy ω
    · simpa only [Y,ite_eq_right h] using hxy ω₀
  have hyUpper (ω : Ω) (i : Fin (n+1)) : y ω i ≤ wall := by
    rcases hyI ω i with he | hi
    · exact he.le
    · exact (hside _ hi).le
  have hYB (j : ℕ) (ω : Ω) (i : Fin (n+1)) : Y j ω i ∈ Icc (W.cutoff j) wall := by
    by_cases h : Fits ω j
    · simp only [Y,ite_eq_left h]
      exact ⟨h.le.trans (hy ω |>.monotone (Fin.zero_le i)),hyUpper ω i⟩
    · simp only [Y,ite_eq_right h]
      exact ⟨(hW j).2.le.trans (hy ω₀ |>.monotone (Fin.zero_le i)),hyUpper ω₀ i⟩
  refine ⟨⟨W,index,hmindex,Y,hmY,hYS,hYI,hYB,?_,?_⟩⟩
  · intro ω
    exact ite_eq_left (Nat.find_spec (hFits ω))
  · intro j ω
    by_cases h : Fits ω j
    · exact ⟨ω,ite_eq_left h⟩
    · exact ⟨ω₀,ite_eq_right h⟩

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
