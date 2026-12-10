module

public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCountable

/-! Countable initial selection of the actual compact random-start SDER
prefixes. The canonical stochastic integral, original coefficients and both
individual contact measures are preserved on the selected common clock. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ℕ → ScalarInteriorExhaustion I c}
  {y : ℕ → Ω → Fin (n+1) → ℝ} {x : ℕ → ι → Ω → ℝ}
  (G : ∀ k i, RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) (E k) (fun ω => y k ω i))
  (w : InterlacingWallIndices ι (Fin (n+1)))
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : ∀ k, InteriorStageConstruction (XB := XB) (hXB := hXB)
    (hXBa := hXBa) (hindX := hindX) (G k) w (x k))
  (index : Ω → ℕ)

set_option quotPrecheck false
local notation "F" k => RandomInitialDualClock.prefixes (G k)

def selectedClock (j : ℕ) (ω : Ω) : ℝ≥0 :=
  clock (F (index ω)) w (x (index ω)) (C (index ω)).outer (C (index ω)).inner
    (C (index ω)).prefixes j ω

def selectedPath (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  path (F (index ω)) w (x (index ω)) (C (index ω)).outer (C (index ω)).prefixes t ω i

def selectedLowerRow (t : ℝ≥0) (ω : Ω) := RandomInitialDualClock.path (G (index ω)) t ω

def selectedLowerPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  lowerPush (F (index ω)) w (x (index ω)) (C (index ω)).outer (C (index ω)).prefixes t ω i

def selectedUpperPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  upperPush (F (index ω)) w (x (index ω)) (C (index ω)).outer (C (index ω)).prefixes t ω i

def selectedStageLifetime (ω : Ω) : WithTop ℝ≥0 :=
  lifetime (F (index ω)) w (x (index ω)) (C (index ω)).outer (C (index ω)).inner
    (C (index ω)).prefixes ω

/-- Every compact time interval before the actual selected lifetime is
covered by one of the selected closed common clocks. -/
theorem selected_prefix_covers (ω : Ω) (T : ℝ≥0) :
    (T : WithTop ℝ≥0) < selectedStageLifetime G w C index ω ↔
      ∃ j, T < selectedClock G w C index j ω :=
  lt_lifetime_iff (F (index ω)) w (x (index ω)) (C (index ω)).outer
    (C (index ω)).inner (C (index ω)).prefixes ω T

theorem selected_clock_mono : ∀ᵐ ω ∂P, Monotone (fun j => selectedClock G w C index j ω) := by
  filter_upwards [ae_all_iff.mpr fun k => (C k).clock_mono] with ω h
  exact h (index ω)

variable (hi : Measurable[ℱ 0] index)

/-- An actual original-driver reflected equation, not a selected formal Ito identity. -/
def selectedPrefixEquation (j : ℕ) (i : ι) :
    ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i)
      (fun r => Real.sqrt (2*a r)) b
      (fun ω => lower (F (index ω)) w (C (index ω)).outer j i ω)
      (fun ω => upper (F (index ω)) w (C (index ω)).outer j i ω)
      (selectedClock G w C index j) :=
  ReflectedPrefixEquation.pasteInitialNat index hi (fun k => (C k).prefixEquation j i)

local notation "Q" => selectedPrefixEquation G w C index hi
local notation "κ" => selectedClock G w C index
local notation "X" => selectedPath G w C index
local notation "L" => selectedLowerPush G w C index
local notation "U" => selectedUpperPush G w C index

theorem selected_path_initial (ω : Ω) : X 0 ω = fun i => x (index ω) i ω :=
  path_initial (F (index ω)) w (x (index ω)) (C (index ω)).outer (C (index ω)).prefixes ω

theorem selected_prefix_agreement : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
    (Q j i).path t ω = X t ω i ∧
      (Q j i).lowerPush ω t = L t ω i ∧ (Q j i).upperPush ω t = U t ω i := by
  filter_upwards [ae_all_iff.mpr fun k => (C k).patch] with ω h j t ht i
  exact h (index ω) j t ht i

/-- The actual selected canonical integral satisfies the original coefficients
through every selected closed clock; both selected regulators occur literally. -/
theorem selected_original_equation_prefix (i : ι) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
      (Q j i).noise t ω = Real.sqrt (2*a (X t ω i)) ∧
      X t ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i)) -
        (L t ω i-U t ω i) =
      continuousLocalIto (hXB i) ℱ (hXBa i) (hindX i) (Q j i).noise
        (Q j i).noise_adapted (Q j i).noise_continuous t ω := by
  filter_upwards [selected_prefix_agreement G w C index hi,
    ae_all_iff.mpr fun j => (Q j i).integral_equation,
    ae_all_iff.mpr fun j => (Q j i).noise_prefix,
    ae_all_iff.mpr fun j => (Q j i).drift_prefix] with ω hp he hn hd j t ht
  have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), (Q j i).drift r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ κ j ω := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    exact (hd j _ hrt).trans (congrArg b (hp j _ hrt i).1)
  refine ⟨(hn j t ht).trans (congrArg (fun r => Real.sqrt (2*a r)) (hp j t ht i).1),?_⟩
  have h := he j t ht
  rw [hD,(hp j t ht i).1,(hp j 0 bot_le i).1,
    (hp j t ht i).2.1,(hp j t ht i).2.2] at h
  exact h

theorem selected_regulator_contacts (hy : ∀ k ω, StrictMono (y k ω)) (i : ι) :
    ∀ᵐ ω ∂P, ∀ j,
      (∀ᵐ t ∂((Q j i).lowerPush ω).measure.restrict (Iic (κ j ω)),
        ∃ k, w.lower i = some k ∧ X t ω i = selectedLowerRow G index t ω k) ∧
      (∀ᵐ t ∂((Q j i).upperPush ω).measure.restrict (Iic (κ j ω)),
        ∃ k, w.upper i = some k ∧ X t ω i = selectedLowerRow G index t ω k) := by
  filter_upwards [ae_all_iff.mpr fun k => (C k).regulator_contacts (hy k) i] with ω h j
  exact h (index ω) j

include hi in
theorem selected_path_adapted : StronglyAdapted ℱ X := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (ScalarStartLaw.measurable_countable_select (hi.mono (ℱ.mono bot_le) le_rfl)
    (fun k => (path_adapted (F k) w (x k) (C k).outer (C k).prefixes t).measurable)).stronglyMeasurable

include hi in
theorem selected_stageLifetime_isStoppingTime :
    IsStoppingTime ℱ (selectedStageLifetime G w C index) :=
  isStoppingTime_initial_nat_select index hi
    (fun k => lifetime (F k) w (x k) (C k).outer (C k).inner (C k).prefixes)
    (fun k => lifetime_isStoppingTime (F k) w (x k) (C k).outer (C k).inner (C k).prefixes)

theorem selected_regulators_regular (i : ι) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < selectedStageLifetime G w C index ω →
      ContinuousOn (fun t => L t ω i) (Iic T) ∧
      ContinuousOn (fun t => U t ω i) (Iic T) ∧
      MonotoneOn (fun t => L t ω i) (Iic T) ∧ MonotoneOn (fun t => U t ω i) (Iic T) ∧
      BoundedVariationOn (fun t => L t ω i) (Iic T) ∧
      BoundedVariationOn (fun t => U t ω i) (Iic T) := by
  filter_upwards [ae_all_iff.mpr fun k => (C k).regulators_regular i] with ω h
  exact h (index ω)

include hi in
theorem selected_lowerPush_adapted : StronglyAdapted ℱ L := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (ScalarStartLaw.measurable_countable_select (hi.mono (ℱ.mono bot_le) le_rfl)
    (fun k => ((C k).lowerPush_adapted t).measurable)).stronglyMeasurable

include hi in
theorem selected_upperPush_adapted : StronglyAdapted ℱ U := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (ScalarStartLaw.measurable_countable_select (hi.mono (ℱ.mono bot_le) le_rfl)
    (fun k => ((C k).upperPush_adapted t).measurable)).stronglyMeasurable

variable {ν : Measure Ω} [IsProbabilityMeasure ν]
  (hXBν : ∀ i, IsBrownianReal (XB i) ν)
  (hindXν : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) ν)
  (hac : ν ≪ P) (T : ℝ≥0)

/-- The selected original compact equation under the new law, clipped only
in time. Its individual regulator paths are unchanged. -/
def selectedTiltedPrefixEquation (j : ℕ) (i : ι) :
    ReflectedPrefixEquation ν (XB i) (hXBν i) ℱ (hXBa i) (hindXν i)
      (fun r => Real.sqrt (2*a r)) b
      (fun ω => lower (F (index ω)) w (C (index ω)).outer j i ω)
      (fun ω => upper (F (index ω)) w (C (index ω)).outer j i ω)
      (fun ω => min T (κ j ω)) :=
  ((Q j i).changeMeasure (hXBν i) (hindXν i) hac).restrictPrefix
    (fun ω => min T (κ j ω)) (Eventually.of_forall fun _ => min_le_right _ _)
    _ _ (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- The selected actual original-driver SDER, including both individual
regulators, covers any finite horizon before the selected lifetime. -/
def selectedReflectedCouplingHorizon (hy : ∀ k ω, StrictMono (y k ω))
    (hLive : ∀ᵐ ω ∂ν, (T : WithTop ℝ≥0) < selectedStageLifetime G w C index ω) :
    ReflectedCouplingHorizon ν hXBν ℱ hXBa hindXν a b w
      (fun t ω => (X t ω,selectedLowerRow G index t ω)) T where
  lowerPush := L
  upperPush := U
  lowerPush_adapted := selected_lowerPush_adapted G w C index hi
  upperPush_adapted := selected_upperPush_adapted G w C index hi
  cutoff := fun j ω => min T (κ j ω)
  lo := fun j i ω => lower (F (index ω)) w (C (index ω)).outer j i ω
  hi := fun j i ω => upper (F (index ω)) w (C (index ω)).outer j i ω
  equation := selectedTiltedPrefixEquation G w C index hi hXBν hindXν hac T
  covers := by
    filter_upwards [hLive,hac.ae_le (selected_prefix_agreement G w C index hi)] with ω hl hp
    obtain ⟨j,hj⟩ := (selected_prefix_covers G w C index ω T).mp hl
    exact ⟨j,fun t ht => le_min ht (ht.trans hj.le),fun t ht i => hp j t (ht.trans hj.le) i⟩
  genuine_contacts := fun i => by
    filter_upwards [hac.ae_le (selected_regulator_contacts G w C index hi hy i)] with ω h j
    have hs : Iic (min T (κ j ω)) ⊆ Iic (κ j ω) := Iic_subset_Iic.mpr (min_le_right _ _)
    exact ⟨ae_restrict_of_ae_restrict_of_subset hs (h j).1,
      ae_restrict_of_ae_restrict_of_subset hs (h j).2⟩
  physical_equation := fun i => by
    let S := selectedTiltedPrefixEquation G w C index hi hXBν hindXν hac T
    filter_upwards [hac.ae_le (selected_prefix_agreement G w C index hi),
      ae_all_iff.mpr fun j => (S j i).integral_equation,
      ae_all_iff.mpr fun j => (S j i).noise_prefix,
      ae_all_iff.mpr fun j => (S j i).drift_prefix] with ω hp he hn hd j t ht
    have htκ := ht.trans (min_le_right _ _)
    refine ⟨(hn j t ht).trans (congrArg (fun r => Real.sqrt (2*a r)) (hp j t htκ i).1),?_⟩
    have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), (S j i).drift r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ min T (κ j ω) := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      exact (hd j _ hrt).trans (congrArg b (hp j _ (hrt.trans (min_le_right _ _)) i).1)
    have h := he j t ht
    rw [hD] at h
    change (Q j i).path t ω - (Q j i).path 0 ω - _ -
      ((Q j i).lowerPush ω t - (Q j i).upperPush ω t) = _ at h
    rw [(hp j t htκ i).1,(hp j 0 bot_le i).1,
      (hp j t htκ i).2.1,(hp j t htκ i).2.2] at h
    exact h

end InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCompactStage
