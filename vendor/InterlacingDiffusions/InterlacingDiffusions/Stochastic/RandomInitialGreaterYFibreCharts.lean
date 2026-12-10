module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYInitialFibreProduct
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreCharts

/-! Countable initial localization for the opposite unequal fibre. Each
sample selects a chart containing both exterior lower coordinates and the
intervening ones. The remaining parts of a chart use a strict fallback. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped NNReal

namespace InterlacingDiffusions.Stochastic

variable {I : Set ℝ} {c : ℝ} {n : ℕ} {x : interiorStrictChamber I n}

namespace StrictGreaterYInitialFibre

theorem weak_incidence (z : StrictGreaterYInitialFibre x) :
    (∀ i k, (InterlacingWallIndices.greaterY n).lower i = some k → z.lowerState k ≤ x.val i) ∧
      (∀ i k, (InterlacingWallIndices.greaterY n).upper i = some k → x.val i ≤ z.lowerState k) :=
  InterlacingWallIndices.greaterY_weak_incidence_iff.mp z.interlaces

variable (E : ScalarInteriorExhaustion I c)

/-- The open initial scalar chart contains the whole lower row. -/
def fits (z : StrictGreaterYInitialFibre x) (j : ℕ) : Prop :=
  ∀ i, z.lowerState i ∈ Ioo (E.lower j) (E.upper j)

theorem exists_fits (z : StrictGreaterYInitialFibre x) : ∃ j, fits E z j := by
  obtain ⟨j,hj⟩ := E.eventually_contains_compact (Set.finite_range z.lowerState).isCompact
    (Set.range_subset_iff.mpr z.lower_mem_interval)
  exact ⟨j,fun i => hj j le_rfl (mem_range_self i)⟩

/-- The first compact exhaustion chart containing all actual initial positions. -/
def chartIndex (z : StrictGreaterYInitialFibre x) : ℕ := by
  classical
  exact Nat.find (exists_fits E z)

theorem chartIndex_fits (z : StrictGreaterYInitialFibre x) : fits E z (chartIndex E z) := by
  classical
  exact Nat.find_spec (exists_fits E z)

theorem chartIndex_measurable : Measurable (chartIndex E : StrictGreaterYInitialFibre x → ℕ) := by
  classical
  apply measurable_find (exists_fits E)
  have hEval (i : Fin (n+1)) : Measurable (fun z : StrictGreaterYInitialFibre x => z.lowerState i) :=
    (measurable_pi_apply i).comp lowerState_measurable
  intro j
  simp only [fits,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (hEval i)

end StrictGreaterYInitialFibre

/-- The base exhaustion contains the fixed upper row and one strict fallback.
Sample-specific charts are shifts of this exhaustion. -/
structure GreaterYInitialCharts (fallback : StrictGreaterYInitialFibre x) (c : ℝ) where
  dual : ScalarInteriorExhaustion I c
  upper_mem : ∀ i, x.val i ∈ Ioo (dual.lower 0) (dual.upper 0)
  fallback_mem : StrictGreaterYInitialFibre.fits dual fallback 0

/-- No uniform containment of the actual initial lower fibre is needed. -/
theorem exists_greaterYInitialCharts (E : ScalarInteriorExhaustion I c)
    (fallback : StrictGreaterYInitialFibre x) : Nonempty (GreaterYInitialCharts fallback c) := by
  let K := range x.val ∪ range fallback.lowerState
  have hK : IsCompact K := ((Set.finite_range x.val).union (Set.finite_range fallback.lowerState)).isCompact
  have hKI : K ⊆ I := union_subset (range_subset_iff.mpr x.property.2)
    (range_subset_iff.mpr fallback.lower_mem_interval)
  obtain ⟨dual,hHull⟩ := E.exists_with_initial_compact hK hKI
  exact ⟨⟨dual,fun i => hHull (Or.inl (mem_range_self i)),
    fun i => hHull (Or.inr (mem_range_self i))⟩⟩

namespace GreaterYInitialCharts

variable {fallback : StrictGreaterYInitialFibre x} (D : GreaterYInitialCharts fallback c)

/-- The fixed upper row belongs to every shifted chart as well. -/
theorem upper_mem_shift (k j : ℕ) (i : Fin n) :
    x.val i ∈ Ioo ((D.dual.shift k).lower j) ((D.dual.shift k).upper j) :=
  Ioo_subset_Ioo (D.dual.lower_antitone (Nat.zero_le (k+j)))
    (D.dual.upper_monotone (Nat.zero_le (k+j))) (D.upper_mem i)

variable {Ω : Type*}

/-- Each chart uses the actual lower sample on its own initial event. -/
def branch (Y : Ω → StrictGreaterYInitialFibre x) (k : ℕ) (ω : Ω) : StrictGreaterYInitialFibre x :=
  if StrictGreaterYInitialFibre.chartIndex D.dual (Y ω) = k then Y ω else fallback

theorem branch_eq_on (Y : Ω → StrictGreaterYInitialFibre x) {k : ℕ} {ω : Ω}
    (h : StrictGreaterYInitialFibre.chartIndex D.dual (Y ω) = k) : D.branch Y k ω = Y ω := by
  simp only [branch,ite_eq_left h]

theorem branch_eq_of_index (Y : Ω → StrictGreaterYInitialFibre x) (ω : Ω) :
    D.branch Y (StrictGreaterYInitialFibre.chartIndex D.dual (Y ω)) ω = Y ω :=
  D.branch_eq_on Y rfl

theorem branch_measurable {mΩ : MeasurableSpace Ω}
    {Y : Ω → StrictGreaterYInitialFibre x} (hY : Measurable Y) (k : ℕ) :
    Measurable (D.branch Y k) := by
  have hIdx : Measurable (fun ω => StrictGreaterYInitialFibre.chartIndex D.dual (Y ω)) :=
    (StrictGreaterYInitialFibre.chartIndex_measurable D.dual).comp hY
  exact Measurable.ite (measurableSet_eq_fun hIdx measurable_const) hY measurable_const

/-- A chart's lower input is strongly measurable in any initial measurable
space in which the actual fibre draw is measurable. -/
theorem branch_lowerState_stronglyMeasurable {mΩ : MeasurableSpace Ω}
    {Y : Ω → StrictGreaterYInitialFibre x} (hY : Measurable Y) (k : ℕ) :
    StronglyMeasurable (fun ω => (D.branch Y k ω).lowerState) :=
  (StrictGreaterYInitialFibre.lowerState_measurable.comp (D.branch_measurable hY k)).stronglyMeasurable

theorem branch_contains (Y : Ω → StrictGreaterYInitialFibre x) (k j : ℕ) (ω : Ω) (i : Fin (n+1)) :
    (D.branch Y k ω).lowerState i ∈ Ioo ((D.dual.shift k).lower j) ((D.dual.shift k).upper j) := by
  by_cases hk : StrictGreaterYInitialFibre.chartIndex D.dual (Y ω) = k
  · have hi := StrictGreaterYInitialFibre.chartIndex_fits D.dual (Y ω) i
    rw [hk] at hi
    rw [D.branch_eq_on Y hk]
    exact Ioo_subset_Ioo (D.dual.lower_antitone (Nat.le_add_right k j))
      (D.dual.upper_monotone (Nat.le_add_right k j)) hi
  · rw [branch,ite_eq_right hk]
    exact Ioo_subset_Ioo (D.dual.lower_antitone (Nat.zero_le (k+j)))
      (D.dual.upper_monotone (Nat.zero_le (k+j))) (D.fallback_mem i)

/-- The measurable chart events carry the actual lower samples. -/
theorem initial_event_measurable {mΩ : MeasurableSpace Ω}
    {Y : Ω → StrictGreaterYInitialFibre x} (hY : Measurable Y) (j : ℕ) :
    MeasurableSet {ω | StrictGreaterYInitialFibre.chartIndex D.dual (Y ω) = j} :=
  measurableSet_eq_fun ((StrictGreaterYInitialFibre.chartIndex_measurable D.dual).comp hY) measurable_const

end GreaterYInitialCharts

end InterlacingDiffusions.Stochastic
