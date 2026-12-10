module

public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalBasis

/-! Countable initial-field localization of both actual unequal rows. The
localized models use the original probability space and Brownian drivers;
this file asserts no stochastic pasting or conditioning of their laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCompactStage

/-- Compact initial models with an exact measurable samplewise selection. -/
structure InitialChartLocalization {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (I : Set ℝ) (c : ℝ)
    (x : Ω → Fin (n+2) → ℝ) (y : Ω → Fin (n+1) → ℝ) where
  exhaustion : ScalarInteriorExhaustion I c
  index : Ω → ℕ
  measurable_index : Measurable[ℱ 0] index
  initialX : ℕ → Ω → Fin (n+2) → ℝ
  initialY : ℕ → Ω → Fin (n+1) → ℝ
  measurable_initialX : ∀ j, StronglyMeasurable[ℱ 0] (initialX j)
  measurable_initialY : ∀ j, StronglyMeasurable[ℱ 0] (initialY j)
  upper_strict : ∀ j ω, initialX j ω ∈ interiorStrictChamber I (n+2)
  lower_strict : ∀ j ω, StrictMono (initialY j ω)
  interlaces : ∀ j ω, unequalInterlaces (initialX j ω) (initialY j ω)
  boundsX : ∀ j ω i, initialX j ω i ∈ Ioo (exhaustion.lower j) (exhaustion.upper j)
  boundsY : ∀ j ω i, initialY j ω i ∈ Ioo (exhaustion.lower j) (exhaustion.upper j)
  selected : ∀ ω, initialX (index ω) ω = x ω ∧ initialY (index ω) ω = y ω
  initial_in_range : ∀ j ω, ∃ ω', initialX j ω = x ω' ∧ initialY j ω = y ω'

/-- No moment, deterministic initial bound, or uniform initial gap is needed
for the actual pair to admit bounded models on a countable initial partition. -/
theorem exists_initialChartLocalization
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [Nonempty Ω] {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) {I : Set ℝ} {c : ℝ}
    (E : ScalarInteriorExhaustion I c)
    (x : Ω → Fin (n+2) → ℝ) (y : Ω → Fin (n+1) → ℝ)
    (hx : StronglyMeasurable[ℱ 0] x) (hy : StronglyMeasurable[ℱ 0] y)
    (hxS : ∀ ω, x ω ∈ interiorStrictChamber I (n+2))
    (hyS : ∀ ω, StrictMono (y ω)) (hyI : ∀ ω i, y ω i ∈ I)
    (hxy : ∀ ω, unequalInterlaces (x ω) (y ω)) :
    Nonempty (InitialChartLocalization ℱ I c x y) := by
  classical
  let z (ω : Ω) : (Fin (n+2) ⊕ Fin (n+1)) → ℝ := Sum.elim (x ω) (y ω)
  have hzI (ω : Ω) (i : Fin (n+2) ⊕ Fin (n+1)) : z ω i ∈ I := by
    cases i with
    | inl i => exact (hxS ω).2 i
    | inr i => exact hyI ω i
  have hCovers (ω : Ω) : ∃ j, ∀ i, z ω i ∈ Ioo (E.lower j) (E.upper j) := by
    choose k hk using fun i => E.covers (z ω i) (hzI ω i)
    exact ⟨Finset.univ.sup k,fun i => ScalarStartLaw.stage_inside
      (Finset.le_sup (Finset.mem_univ i)) (hk i)⟩
  let ω₀ : Ω := Classical.choice inferInstance
  obtain ⟨j₀,hj₀⟩ := hCovers ω₀
  let D := E.reindex (fun j => max j j₀) (fun _ _ h => max_le_max h le_rfl)
    (fun j => le_max_left j j₀)
  let Fits (ω : Ω) (j : ℕ) := ∀ i, z ω i ∈ Ioo (D.lower j) (D.upper j)
  have hFits (ω : Ω) : ∃ j, Fits ω j := by
    obtain ⟨j,hj⟩ := hCovers ω
    refine ⟨j,?_⟩
    intro i
    change z ω i ∈ Ioo (E.lower (max j j₀)) (E.upper (max j j₀))
    exact ScalarStartLaw.stage_inside (le_max_left j j₀) (hj i)
  have hzM (i : Fin (n+2) ⊕ Fin (n+1)) : Measurable[ℱ 0] (fun ω => z ω i) := by
    cases i with
    | inl i => exact ((continuous_apply i).comp_stronglyMeasurable hx).measurable
    | inr i => exact ((continuous_apply i).comp_stronglyMeasurable hy).measurable
  have hmFits (j : ℕ) : MeasurableSet[ℱ 0] {ω | Fits ω j} := by
    have he : {ω | Fits ω j} = ⋂ i, {ω | z ω i ∈ Ioo (D.lower j) (D.upper j)} := by
      ext ω
      simp only [Fits,mem_iInter,mem_setOf_eq]
    rw [he]
    exact MeasurableSet.iInter fun i => (hzM i) measurableSet_Ioo
  let index (ω : Ω) := Nat.find (hFits ω)
  have hi : Measurable[ℱ 0] index := measurable_find hFits hmFits
  let X (j : ℕ) (ω : Ω) := if Fits ω j then x ω else x ω₀
  let Y (j : ℕ) (ω : Ω) := if Fits ω j then y ω else y ω₀
  have hXB (j : ℕ) (ω : Ω) (i : Fin (n+2)) :
      X j ω i ∈ Ioo (D.lower j) (D.upper j) := by
    by_cases h : Fits ω j
    · simpa only [X,ite_eq_left h,z,Sum.elim_inl] using h (.inl i)
    · simpa only [X,ite_eq_right h,z,Sum.elim_inl,D,ScalarInteriorExhaustion.reindex] using
        (ScalarStartLaw.stage_inside (le_max_right j j₀) (hj₀ (.inl i)))
  have hYB (j : ℕ) (ω : Ω) (i : Fin (n+1)) :
      Y j ω i ∈ Ioo (D.lower j) (D.upper j) := by
    by_cases h : Fits ω j
    · simpa only [Y,ite_eq_left h,z,Sum.elim_inr] using h (.inr i)
    · simpa only [Y,ite_eq_right h,z,Sum.elim_inr,D,ScalarInteriorExhaustion.reindex] using
        (ScalarStartLaw.stage_inside (le_max_right j j₀) (hj₀ (.inr i)))
  refine ⟨⟨D,index,hi,X,Y,?_,?_,?_,?_,?_,hXB,hYB,?_,?_⟩⟩
  · intro j
    exact (hx.measurable.piecewise (hmFits j) measurable_const).stronglyMeasurable
  · intro j
    exact (hy.measurable.piecewise (hmFits j) measurable_const).stronglyMeasurable
  · intro j ω
    dsimp only [X]
    split_ifs <;> exact hxS _
  · intro j ω
    dsimp only [Y]
    split_ifs <;> exact hyS _
  · intro j ω
    dsimp only [X,Y]
    split_ifs <;> exact hxy _
  · intro ω
    exact ⟨ite_eq_left (Nat.find_spec (hFits ω)),ite_eq_left (Nat.find_spec (hFits ω))⟩
  · intro j ω
    by_cases h : Fits ω j
    · exact ⟨ω,ite_eq_left h,ite_eq_left h⟩
    · exact ⟨ω₀,ite_eq_right h,ite_eq_right h⟩

end InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCompactStage
