module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntranceRestartMarginals
public import InterlacingDiffusions.Analysis.BrownianEntranceGapMomentScaling
public import Mathlib.MeasureTheory.Integral.Prod

/-! Integrable accumulated inverse gaps of the actual coincident-start
Brownian array, obtained from its entrance marginals and Fubini. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability
local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

private theorem measurable_gap_inverse (n : ℕ) (i j : Fin (n+1)) :
    Measurable (fun y : Fin (n+1) → ℝ => (y j-y i)⁻¹) :=
  ((measurable_pi_apply j).sub (measurable_pi_apply i)).inv

theorem coincidentRow_inverseGap_integrable (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i j : Fin (n+1)) (hij : i < j) (t : PositiveBrownianTime) :
    Integrable (fun p => (coincidentRow N c n t.val p j-coincidentRow N c n t.val p i)⁻¹) (P N) := by
  let ν := coincidentTopEntrance n c t
  let f := fun y : Fin (n+1) → ℝ => (y j-y i)⁻¹
  have hν : Integrable (fun y : GTInteriorRow (univ : Set ℝ) n => f y.val) ν := by
    unfold ν coincidentTopEntrance
    apply (integrable_map_measure
      ((measurable_gap_inverse n i j).comp measurable_subtype_coe).aestronglyMeasurable
      (fullLineBrownianChamberEquiv (n+1)).symm.measurable.aemeasurable).mpr
    exact integrable_inverse_gap_translatedBrownianEntranceMeasure i j hij c t
  have hμ : Integrable f (ν.map Subtype.val) :=
    (integrable_map_measure (measurable_gap_inverse n i j).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mpr hν
  exact (coincidentRow_entranceLaw N c t n hn).integrable_comp hμ

theorem coincidentRow_inverseGap_integral (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i j : Fin (n+1)) (t : PositiveBrownianTime) :
    (∫ p, (coincidentRow N c n t.val p j-coincidentRow N c n t.val p i)⁻¹ ∂P N) =
      ∫ y : StrictY (n+1), (y.val j-y.val i)⁻¹
        ∂translatedBrownianEntranceMeasure (n+1) c t := by
  have h := (coincidentRow_entranceLaw N c t n hn).integral_comp
    (measurable_gap_inverse n i j).aestronglyMeasurable
  change (∫ p, (coincidentRow N c n t.val p j-coincidentRow N c n t.val p i)⁻¹ ∂P N) = _ at h
  rw [h,integral_map measurable_subtype_coe.aemeasurable
    (measurable_gap_inverse n i j).aestronglyMeasurable]
  unfold coincidentTopEntrance
  have hg : Measurable (fun y : GTInteriorRow (univ : Set ℝ) n => (y.val j-y.val i)⁻¹) :=
    (measurable_gap_inverse n i j).comp measurable_subtype_coe
  rw [integral_map (fullLineBrownianChamberEquiv (n+1)).symm.measurable.aemeasurable
    hg.aestronglyMeasurable]
  rfl

/-- Literal inverse coordinate gap of the actual row, in real time for
ordinary deterministic time integration. -/
def coincidentInverseGap (N : ℕ) (c : ℝ) (n : ℕ) (i j : Fin (n+1))
    (u : ℝ) (p : Driver N) : ℝ :=
  (coincidentRow N c n u.toNNReal p j-coincidentRow N c n u.toNNReal p i)⁻¹

theorem coincidentInverseGap_nonneg (N : ℕ) (c : ℝ) (n : ℕ)
    (i j : Fin (n+1)) (hij : i < j) (u : ℝ) (p : Driver N) :
    0 ≤ coincidentInverseGap N c n i j u p := by
  apply inv_nonneg.mpr
  apply sub_nonneg.mpr
  exact Reflection.closedGTMap_ordered (coincidentInputs N c p) n u.toNNReal hij.le

theorem measurable_coincidentInverseGap (N : ℕ) (c : ℝ) (n : ℕ)
    (i j : Fin (n+1)) : Measurable (Function.uncurry (coincidentInverseGap N c n i j)) := by
  have hx := measurable_uncurry_of_continuous_of_measurable
    (continuous_coincidentRow N c n) (measurable_coincidentRow N c n)
  have hm : Measurable (fun q : ℝ × Driver N => coincidentRow N c n q.1.toNNReal q.2) :=
    hx.comp (((show Measurable (fun u : ℝ => u.toNNReal) from by fun_prop).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_gap_inverse n i j).comp hm

theorem coincidentInverseGap_integral (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i j : Fin (n+1)) {u : ℝ} (hu : 0 < u) :
    (∫ p, coincidentInverseGap N c n i j u p ∂P N) =
      brownianEntranceInverseGapExpectation i j c u := by
  rw [brownianEntranceInverseGapExpectation,dite_eq_left hu]
  exact coincidentRow_inverseGap_integral N c hn i j ⟨u.toNNReal,Real.toNNReal_pos.mpr hu⟩

/-- The actual inverse gap is integrable jointly in the original driver
sample and in time, including arbitrarily small positive times. -/
theorem integrable_coincidentInverseGap_prod (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i j : Fin (n+1)) (hij : i < j) (T : ℝ≥0) (hT : 0 < T) :
    Integrable (Function.uncurry (coincidentInverseGap N c n i j))
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod (P N)) := by
  apply (integrable_prod_iff (measurable_coincidentInverseGap N c n i j).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact coincidentRow_inverseGap_integrable N c hn i j hij
      ⟨u.toNNReal,Real.toNNReal_pos.mpr hu.1⟩
  · apply (integrableOn_brownianEntranceInverseGapExpectation i j c
      (show (0 : ℝ) < T from hT)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have he : (fun p => ‖coincidentInverseGap N c n i j u p‖) =
        coincidentInverseGap N c n i j u := by
      funext p
      exact Real.norm_of_nonneg (coincidentInverseGap_nonneg N c n i j hij u p)
    change brownianEntranceInverseGapExpectation i j c u =
      ∫ p, ‖coincidentInverseGap N c n i j u p‖ ∂P N
    rw [he]
    exact (coincidentInverseGap_integral N c hn i j hu.1).symm

theorem ae_integrableOn_coincidentInverseGap (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i j : Fin (n+1)) (hij : i < j) (T : ℝ≥0) (hT : 0 < T) :
    ∀ᵐ p ∂P N, IntegrableOn (fun u => coincidentInverseGap N c n i j u p)
      (Ioc (0 : ℝ) (T : ℝ)) volume :=
  (integrable_coincidentInverseGap_prod N c hn i j hij T hT).prod_left_ae

/-- The accumulated actual inverse gap has finite expectation on the
original finite Brownian driver space. -/
theorem integrable_coincidentInverseGap_timeIntegral (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i j : Fin (n+1)) (hij : i < j) (T : ℝ≥0) (hT : 0 < T) :
    Integrable (fun p => ∫ u in Ioc (0 : ℝ) (T : ℝ), coincidentInverseGap N c n i j u p) (P N) :=
  (integrable_coincidentInverseGap_prod N c hn i j hij T hT).integral_prod_right

/-- Fubini identifies its expectation with the checked integrable entrance
moment, whose singularity at zero is precisely inverse square root. -/
theorem integral_coincidentInverseGap_timeIntegral (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i j : Fin (n+1)) (hij : i < j) (T : ℝ≥0) (hT : 0 < T) :
    (∫ p, (∫ u in Ioc (0 : ℝ) (T : ℝ), coincidentInverseGap N c n i j u p) ∂P N) =
      ∫ u in Ioc (0 : ℝ) (T : ℝ), brownianEntranceInverseGapExpectation i j c u := by
  rw [← integral_integral_swap (integrable_coincidentInverseGap_prod N c hn i j hij T hT)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  exact coincidentInverseGap_integral N c hn i j hu.1

private theorem inverseGap_subinterval_subset (s t T : ℝ≥0) (hst : s+t ≤ T) :
    Ioc (s : ℝ) ((s : ℝ)+t) ⊆ Ioc (0 : ℝ) (T : ℝ) := by
  intro u hu
  refine ⟨lt_of_le_of_lt s.coe_nonneg hu.1,hu.2.trans ?_⟩
  exact_mod_cast hst

theorem integrable_coincidentInverseGap_subintervalIntegral
    (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N) (i j : Fin (n+1)) (hij : i < j)
    (s t T : ℝ≥0) (hT : 0 < T) (hst : s+t ≤ T) :
    Integrable (fun p => ∫ u in Ioc (s : ℝ) ((s : ℝ)+t),
      coincidentInverseGap N c n i j u p) (P N) := by
  have hμ : (volume.restrict (Ioc (s : ℝ) ((s : ℝ)+t))).prod (P N) ≤
      (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod (P N) :=
    Measure.prod_mono (Measure.restrict_mono (inverseGap_subinterval_subset s t T hst) le_rfl) le_rfl
  exact ((integrable_coincidentInverseGap_prod N c hn i j hij T hT).mono_measure hμ).integral_prod_right

theorem ae_coincidentInverseGap_subintervalIntegral_le
    (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N) (i j : Fin (n+1)) (hij : i < j)
    (s t T : ℝ≥0) (hT : 0 < T) (hst : s+t ≤ T) :
    ∀ᵐ p ∂P N,
      (∫ u in Ioc (s : ℝ) ((s : ℝ)+t), coincidentInverseGap N c n i j u p) ≤
        ∫ u in Ioc (0 : ℝ) (T : ℝ), coincidentInverseGap N c n i j u p := by
  filter_upwards [ae_integrableOn_coincidentInverseGap N c hn i j hij T hT] with p hp
  exact setIntegral_mono_set hp
    (Eventually.of_forall fun u => coincidentInverseGap_nonneg N c n i j hij u p)
    (Eventually.of_forall fun u hu => inverseGap_subinterval_subset s t T hst hu)

theorem integral_coincidentInverseGap_subintervalIntegral_le
    (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N) (i j : Fin (n+1)) (hij : i < j)
    (s t T : ℝ≥0) (hT : 0 < T) (hst : s+t ≤ T) :
    (∫ p, (∫ u in Ioc (s : ℝ) ((s : ℝ)+t), coincidentInverseGap N c n i j u p) ∂P N) ≤
      ∫ u in Ioc (0 : ℝ) (T : ℝ), brownianEntranceInverseGapExpectation i j c u := by
  rw [← integral_coincidentInverseGap_timeIntegral N c hn i j hij T hT]
  exact integral_mono_ae
    (integrable_coincidentInverseGap_subintervalIntegral N c hn i j hij s t T hT hst)
    (integrable_coincidentInverseGap_timeIntegral N c hn i j hij T hT)
    (ae_coincidentInverseGap_subintervalIntegral_le N c hn i j hij s t T hT hst)

theorem coincidentInverseGap_shiftIntegral (N : ℕ) (c : ℝ) (n : ℕ)
    (i j : Fin (n+1)) (s t : ℝ≥0) (p : Driver N) :
    (∫ u in Ioc (0 : ℝ) (t : ℝ), coincidentInverseGap N c n i j ((s : ℝ)+u) p) =
      ∫ u in Ioc (s : ℝ) ((s : ℝ)+t), coincidentInverseGap N c n i j u p := by
  have h := intervalIntegral.integral_comp_add_left
    (fun u : ℝ => coincidentInverseGap N c n i j u p) (s : ℝ) (a := 0) (b := (t : ℝ))
  simpa only [intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right t.coe_nonneg),add_zero] using h

/-- Every shifted interval whose absolute endpoint is at most `T` has
an integrable actual inverse-gap accumulation. -/
theorem integrable_coincidentInverseGap_shiftIntegral
    (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N) (i j : Fin (n+1)) (hij : i < j)
    (s t T : ℝ≥0) (hT : 0 < T) (hst : s+t ≤ T) :
    Integrable (fun p => ∫ u in Ioc (0 : ℝ) (t : ℝ),
      coincidentInverseGap N c n i j ((s : ℝ)+u) p) (P N) := by
  simp_rw [coincidentInverseGap_shiftIntegral]
  exact integrable_coincidentInverseGap_subintervalIntegral N c hn i j hij s t T hT hst

/-- The expectation of every such shifted interval is uniformly bounded
by the full entrance inverse-gap time integral from zero to `T`. -/
theorem integral_coincidentInverseGap_shiftIntegral_le
    (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N) (i j : Fin (n+1)) (hij : i < j)
    (s t T : ℝ≥0) (hT : 0 < T) (hst : s+t ≤ T) :
    (∫ p, (∫ u in Ioc (0 : ℝ) (t : ℝ),
      coincidentInverseGap N c n i j ((s : ℝ)+u) p) ∂P N) ≤
      ∫ u in Ioc (0 : ℝ) (T : ℝ), brownianEntranceInverseGapExpectation i j c u := by
  simp_rw [coincidentInverseGap_shiftIntegral]
  exact integral_coincidentInverseGap_subintervalIntegral_le N c hn i j hij s t T hT hst

theorem coincidentInverseGap_shift_eq (N : ℕ) (c : ℝ) (n : ℕ)
    (i j : Fin (n+1)) (s : ℝ≥0) (u : ℝ) (hu : 0 ≤ u) (p : Driver N) :
    coincidentInverseGap N c n i j ((s : ℝ)+u) p =
      (coincidentRow N c n (s+u.toNNReal) p j-coincidentRow N c n (s+u.toNNReal) p i)⁻¹ := by
  unfold coincidentInverseGap
  rw [Real.toNNReal_add s.coe_nonneg hu,Real.toNNReal_coe]

theorem coincidentRow_inverseGap_shiftIntegral_eq (N : ℕ) (c : ℝ) (n : ℕ)
    (i j : Fin (n+1)) (s t : ℝ≥0) (p : Driver N) :
    (∫ u in Ioc (0 : ℝ) (t : ℝ),
      (coincidentRow N c n (s+u.toNNReal) p j-coincidentRow N c n (s+u.toNNReal) p i)⁻¹) =
      ∫ u in Ioc (0 : ℝ) (t : ℝ), coincidentInverseGap N c n i j ((s : ℝ)+u) p := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  exact (coincidentInverseGap_shift_eq N c n i j s u hu.1.le p).symm

/-- Direct `s+u.toNNReal` readout for the actual Itô time convention. -/
theorem integrable_coincidentRow_inverseGap_shiftIntegral
    (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N) (i j : Fin (n+1)) (hij : i < j)
    (s t T : ℝ≥0) (hT : 0 < T) (hst : s+t ≤ T) :
    Integrable (fun p => ∫ u in Ioc (0 : ℝ) (t : ℝ),
      (coincidentRow N c n (s+u.toNNReal) p j-coincidentRow N c n (s+u.toNNReal) p i)⁻¹) (P N) := by
  simp_rw [coincidentRow_inverseGap_shiftIntegral_eq]
  exact integrable_coincidentInverseGap_shiftIntegral N c hn i j hij s t T hT hst

theorem integral_coincidentRow_inverseGap_shiftIntegral_le
    (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N) (i j : Fin (n+1)) (hij : i < j)
    (s t T : ℝ≥0) (hT : 0 < T) (hst : s+t ≤ T) :
    (∫ p, (∫ u in Ioc (0 : ℝ) (t : ℝ),
      (coincidentRow N c n (s+u.toNNReal) p j-coincidentRow N c n (s+u.toNNReal) p i)⁻¹) ∂P N) ≤
      ∫ u in Ioc (0 : ℝ) (T : ℝ), brownianEntranceInverseGapExpectation i j c u := by
  simp_rw [coincidentRow_inverseGap_shiftIntegral_eq]
  exact integral_coincidentInverseGap_shiftIntegral_le N c hn i j hij s t T hT hst

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
