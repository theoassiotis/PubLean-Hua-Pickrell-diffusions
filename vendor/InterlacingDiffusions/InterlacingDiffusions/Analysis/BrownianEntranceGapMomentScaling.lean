module

public import InterlacingDiffusions.Analysis.BrownianEntranceGapMoment
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Brownian scaling of the inverse-gap entrance expectation, with its
integrable singularity at time zero. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions

theorem brownian_gap_vandermonde_scale {n : ℕ} (r : ℝ) (y : Fin n → ℝ) :
    vandermonde (fun i => r*y i) = (∏ k : Fin n, r^k.val) * vandermonde y := by
  have hm : Matrix.vandermonde (fun i => r*y i) =
      Matrix.of (fun i j : Fin n => r^j.val * Matrix.vandermonde y i j) := by
    ext i j
    simp [mul_pow]
  unfold vandermonde
  rw [hm,Matrix.det_mul_row]

theorem brownian_gap_normalizer_scale (n : ℕ) (r : ℝ≥0) :
    brownianEntranceNormalizer n (r^2) =
      (∏ k : Fin n, (r : ℝ)^k.val)^2 * brownianEntranceNormalizer n 1 := by
  unfold brownianEntranceNormalizer
  simp only [NNReal.coe_pow,NNReal.coe_one,one_pow,mul_one,← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  rw [← pow_mul,← pow_mul]
  rw [Nat.mul_comm 2 k.val]
  ring

theorem brownian_gap_pdf_scale (r : ℝ≥0) (hr : 0 < r) (x : ℝ) :
    gaussianPDFReal 0 (r^2) ((r : ℝ)*x) = (r : ℝ)⁻¹ * gaussianPDFReal 0 1 x := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hv : NNReal.mk ((r : ℝ)^2) (sq_nonneg _) = r^2 := by
    apply Subtype.ext
    change (r : ℝ)^2 = ((r^2 : ℝ≥0) : ℝ)
    exact (NNReal.coe_pow r 2).symm
  have h := gaussianPDFReal_inv_mul (μ := 0) (v := 1) (c := (r : ℝ)) hr' ((r : ℝ)*x)
  rw [inv_mul_cancel_left₀ hr',mul_zero,hv,mul_one,abs_of_pos (show (0 : ℝ) < r from hr)] at h
  have h' := congrArg (fun z : ℝ => (r : ℝ)⁻¹*z) h
  simpa only [inv_mul_cancel_left₀ hr'] using h'.symm

theorem brownianEntranceDensity_scale (n : ℕ) (r : ℝ≥0) (hr : 0 < r) (y : Fin n → ℝ) :
    brownianEntranceDensity n (r^2) (fun i => (r : ℝ)*y i) =
      ((r : ℝ)^n)⁻¹ * brownianEntranceDensity n 1 y := by
  have hp : (∏ k : Fin n, (r : ℝ)^k.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k hk => pow_ne_zero _ (by exact_mod_cast hr.ne'))
  unfold brownianEntranceDensity brownianEntranceWeight
  rw [brownian_gap_vandermonde_scale,brownian_gap_normalizer_scale]
  simp_rw [brownian_gap_pdf_scale r hr]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow]
  field_simp

/-- The ambient integrable chamber expression for the inverse gap. -/
def brownianGapMomentIntegrand {n : ℕ} (i j : Fin n) (v : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  (strictChamber n).indicator (fun z => brownianEntranceDensity n v z / (z j-z i)) y

theorem brownianGapMomentIntegrand_scale {n : ℕ} (i j : Fin n)
    (r : ℝ≥0) (hr : 0 < r) (y : Fin n → ℝ) :
    brownianGapMomentIntegrand i j (r^2) ((r : ℝ) • y) =
      ((r : ℝ)^n)⁻¹ * (r : ℝ)⁻¹ * brownianGapMomentIntegrand i j 1 y := by
  have hr' : (0 : ℝ) < r := hr
  have hc : ((r : ℝ) • y) ∈ strictChamber n ↔ y ∈ strictChamber n := by
    change StrictMono (fun i => (r : ℝ)*y i) ↔ StrictMono y
    simp only [StrictMono,mul_lt_mul_iff_right₀ hr']
  unfold brownianGapMomentIntegrand
  by_cases hy : y ∈ strictChamber n
  · rw [indicator_of_mem ((hc).mpr hy),indicator_of_mem hy]
    change brownianEntranceDensity n (r^2) (fun i => (r : ℝ)*y i) /
      ((r : ℝ)*y j-(r : ℝ)*y i) = _
    rw [brownianEntranceDensity_scale n r hr]
    rw [← mul_sub,div_mul_eq_div_mul_one_div]
    ring
  · rw [indicator_of_notMem (mt hc.mp hy),indicator_of_notMem hy]
    simp

theorem integral_brownianGapMomentIntegrand_scale {n : ℕ} (i j : Fin n)
    (r : ℝ≥0) (hr : 0 < r) :
    (∫ y : Fin n → ℝ, brownianGapMomentIntegrand i j (r^2) y) =
      (r : ℝ)⁻¹ * ∫ y : Fin n → ℝ, brownianGapMomentIntegrand i j 1 y := by
  have h := Measure.integral_comp_smul (volume : Measure (Fin n → ℝ))
    (brownianGapMomentIntegrand i j (r^2)) (r : ℝ)
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  simp_rw [brownianGapMomentIntegrand_scale i j r hr] at h
  rw [integral_const_mul,
    abs_of_pos (inv_pos.mpr (pow_pos (show (0 : ℝ) < r from hr) n)),smul_eq_mul] at h
  have hp : ((r : ℝ)^n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hr.ne'))
  exact mul_left_cancel₀ hp (by simpa only [mul_assoc] using h.symm)

theorem integral_inverse_gap_brownianEntranceMeasure_scale {n : ℕ}
    (i j : Fin n) (r : ℝ≥0) (hr : 0 < r) :
    (∫ y : StrictY n, (y.val j-y.val i)⁻¹
      ∂brownianEntranceMeasure n ⟨r^2,pow_pos hr 2⟩) =
      (r : ℝ)⁻¹ * ∫ y : StrictY n, (y.val j-y.val i)⁻¹
        ∂brownianEntranceMeasure n ⟨1,zero_lt_one⟩ := by
  rw [integral_inverse_gap_brownianEntranceMeasure,integral_inverse_gap_brownianEntranceMeasure]
  simpa only [brownianGapMomentIntegrand,integral_indicator (measurableSet_strictChamber n)] using
    integral_brownianGapMomentIntegrand_scale i j r hr

/-- Exact Brownian inverse-square-root scaling of the finite ordered-gap
expectation from the coalesced entrance density. -/
theorem integral_inverse_gap_brownianEntranceMeasure_time {n : ℕ}
    (i j : Fin n) (t : ℝ≥0) (ht : 0 < t) :
    (∫ y : StrictY n, (y.val j-y.val i)⁻¹ ∂brownianEntranceMeasure n ⟨t,ht⟩) =
      (Real.sqrt (t : ℝ))⁻¹ * ∫ y : StrictY n, (y.val j-y.val i)⁻¹
        ∂brownianEntranceMeasure n ⟨1,zero_lt_one⟩ := by
  have h := integral_inverse_gap_brownianEntranceMeasure_scale i j (NNReal.sqrt t)
    (NNReal.sqrt_pos.mpr ht)
  simpa only [NNReal.sq_sqrt,Real.coe_sqrt] using h

/-- Common translation does not change an ordered coordinate gap. -/
theorem integrable_inverse_gap_translatedBrownianEntranceMeasure {n : ℕ}
    (i j : Fin n) (hij : i < j) (c : ℝ) (t : PositiveBrownianTime) :
    Integrable (fun y : StrictY n => (y.val j-y.val i)⁻¹)
      (translatedBrownianEntranceMeasure n c t) := by
  have hg : Measurable (fun y : StrictY n => (y.val j-y.val i)⁻¹) :=
    (((measurable_pi_apply j).comp measurable_subtype_coe).sub
      ((measurable_pi_apply i).comp measurable_subtype_coe)).inv
  unfold translatedBrownianEntranceMeasure
  apply (integrable_map_measure hg.aestronglyMeasurable (chamberShift n c).measurable.aemeasurable).mpr
  simpa only [Function.comp_def,chamberShift_apply,add_sub_add_left_eq_sub] using
    integrable_inverse_gap_brownianEntranceMeasure i j hij t

theorem integral_inverse_gap_translatedBrownianEntranceMeasure {n : ℕ}
    (i j : Fin n) (c : ℝ) (t : PositiveBrownianTime) :
    (∫ y : StrictY n, (y.val j-y.val i)⁻¹ ∂translatedBrownianEntranceMeasure n c t) =
      ∫ y : StrictY n, (y.val j-y.val i)⁻¹ ∂brownianEntranceMeasure n t := by
  have hg : Measurable (fun y : StrictY n => (y.val j-y.val i)⁻¹) :=
    (((measurable_pi_apply j).comp measurable_subtype_coe).sub
      ((measurable_pi_apply i).comp measurable_subtype_coe)).inv
  unfold translatedBrownianEntranceMeasure
  rw [integral_map (chamberShift n c).measurable.aemeasurable hg.aestronglyMeasurable]
  simp only [chamberShift_apply,add_sub_add_left_eq_sub]

/-- The actual translated entrance expectation has exact Brownian
inverse-square-root scaling and no dependence on the common start. -/
theorem integral_inverse_gap_translatedBrownianEntranceMeasure_time {n : ℕ}
    (i j : Fin n) (c : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    (∫ y : StrictY n, (y.val j-y.val i)⁻¹
      ∂translatedBrownianEntranceMeasure n c ⟨t,ht⟩) =
      (Real.sqrt (t : ℝ))⁻¹ * ∫ y : StrictY n, (y.val j-y.val i)⁻¹
        ∂translatedBrownianEntranceMeasure n c ⟨1,zero_lt_one⟩ := by
  rw [integral_inverse_gap_translatedBrownianEntranceMeasure,
    integral_inverse_gap_translatedBrownianEntranceMeasure,
    integral_inverse_gap_brownianEntranceMeasure_time]

/-- A real-time readout of the actual inverse-gap expectation, extended
by zero outside positive times only to state ordinary time integrability. -/
def brownianEntranceInverseGapExpectation {n : ℕ} (i j : Fin n) (c t : ℝ) : ℝ :=
  if ht : 0 < t then
    ∫ y : StrictY n, (y.val j-y.val i)⁻¹
      ∂translatedBrownianEntranceMeasure n c ⟨t.toNNReal,Real.toNNReal_pos.mpr ht⟩
  else 0

theorem brownianEntranceInverseGapExpectation_eq {n : ℕ}
    (i j : Fin n) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    brownianEntranceInverseGapExpectation i j c t =
      (Real.sqrt t)⁻¹ * ∫ y : StrictY n, (y.val j-y.val i)⁻¹
        ∂translatedBrownianEntranceMeasure n c ⟨1,zero_lt_one⟩ := by
  rw [brownianEntranceInverseGapExpectation,dite_eq_left ht,
    integral_inverse_gap_translatedBrownianEntranceMeasure_time,
    Real.coe_toNNReal t ht.le]

/-- The inverse-gap entrance expectation is integrable all the way down
to the coincident initial time; its singularity is exactly `t^(-1/2)`. -/
theorem integrableOn_brownianEntranceInverseGapExpectation {n : ℕ}
    (i j : Fin n) (c : ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (brownianEntranceInverseGapExpectation i j c) (Ioc 0 T) volume := by
  have hp : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ)/2)) (Ioo 0 T) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr (by norm_num)
  have hs : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Ioo 0 T) volume := by
    apply hp.congr_fun
    · intro t ht
      dsimp only
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg ht.1.le]
      congr 1
      ring
    · exact measurableSet_Ioo
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  apply (hs.mul_const (∫ y : StrictY n, (y.val j-y.val i)⁻¹
    ∂translatedBrownianEntranceMeasure n c ⟨1,zero_lt_one⟩)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (brownianEntranceInverseGapExpectation_eq i j c ht.1).symm

end InterlacingDiffusions
