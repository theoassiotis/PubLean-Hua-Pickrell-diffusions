module

public import InterlacingDiffusions.Analysis.BrownianTranslation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Gaussian polynomial integrability after cancelling one genuine
Vandermonde difference in the Brownian entrance density. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions

theorem integrable_mvPolynomial_gaussianPDFReal {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (c : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun y : Fin n → ℝ => MvPolynomial.eval y p *
      ∏ i, gaussianPDFReal c v (y i)) volume := by
  classical
  have hm (d : Fin n →₀ ℕ) (a : ℝ) :
      Integrable (fun y : Fin n → ℝ => MvPolynomial.eval y (MvPolynomial.monomial d a) *
        ∏ i, gaussianPDFReal c v (y i)) volume := by
    have hi := Integrable.fintype_prod (fun i : Fin n =>
      integrable_gaussianPDFReal_mul_pow c hv (d i))
    have he (y : Fin n → ℝ) : MvPolynomial.eval y (MvPolynomial.monomial d a) *
        ∏ i, gaussianPDFReal c v (y i) =
        a * ∏ i, (gaussianPDFReal c v (y i) * y i ^ d i) := by
      rw [MvPolynomial.eval_monomial,d.prod_fintype _ (fun _ => pow_zero _),Finset.prod_mul_distrib]
      ring
    simp_rw [he]
    simpa only [volume_pi] using hi.const_mul a
  have he (y : Fin n → ℝ) : MvPolynomial.eval y p * ∏ i, gaussianPDFReal c v (y i) =
      ∑ d ∈ p.support, MvPolynomial.eval y (MvPolynomial.monomial d (p.coeff d)) *
        ∏ i, gaussianPDFReal c v (y i) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum,Finset.sum_mul]
  simp_rw [he]
  exact integrable_finsetSum _ (fun d hd => hm d (p.coeff d))

/-- The polynomial obtained from one Vandermonde by removing precisely
the factor indexed by `i<j`. -/
def vandermondeGapRemainder {n : ℕ} (i j : Fin n) : MvPolynomial (Fin n) ℝ :=
  (∏ k ∈ (Finset.univ : Finset (Fin n)).erase i,
    ∏ l ∈ Finset.Ioi k, (MvPolynomial.X l-MvPolynomial.X k)) *
  (∏ l ∈ (Finset.Ioi i).erase j, (MvPolynomial.X l-MvPolynomial.X i))

def vandermondePolynomial (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (MvPolynomial.X l-MvPolynomial.X k)

theorem vandermondePolynomial_eval {n : ℕ} (y : Fin n → ℝ) :
    MvPolynomial.eval y (vandermondePolynomial n) = vandermonde y := by
  simp [vandermondePolynomial,vandermonde_eq_prod]

theorem vandermonde_gap_factor {n : ℕ} (i j : Fin n) (hij : i < j) (y : Fin n → ℝ) :
    vandermonde y = (y j-y i) * MvPolynomial.eval y (vandermondeGapRemainder i j) := by
  classical
  rw [vandermonde_eq_prod,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_Ioi.mpr hij)]
  simp only [vandermondeGapRemainder,map_mul,map_prod,map_sub,MvPolynomial.eval_X]
  ring

theorem vandermonde_sq_div_gap {n : ℕ} (i j : Fin n) (hij : i < j)
    (y : Fin n → ℝ) (hy : y i ≠ y j) :
    vandermonde y ^ 2 / (y j-y i) =
      MvPolynomial.eval y (vandermondePolynomial n * vandermondeGapRemainder i j) := by
  rw [map_mul,vandermondePolynomial_eval]
  have h := vandermonde_gap_factor i j hij y
  have hne : y j-y i ≠ 0 := sub_ne_zero.mpr hy.symm
  apply (div_eq_iff hne).mpr
  rw [pow_two,h]
  ring

/-- Cancellation of exactly one ordered difference leaves a Gaussian
polynomial moment, hence an actual integrable chamber density. -/
theorem integrableOn_brownianEntranceDensity_div_gap {n : ℕ}
    (i j : Fin n) (hij : i < j) {v : ℝ≥0} (hv : v ≠ 0) :
    IntegrableOn (fun y : Fin n → ℝ => brownianEntranceDensity n v y / (y j-y i))
      (strictChamber n) volume := by
  have hp := (integrable_mvPolynomial_gaussianPDFReal
    (vandermondePolynomial n * vandermondeGapRemainder i j) 0 hv).div_const
      (brownianEntranceNormalizer n v)
  apply hp.integrableOn.congr_fun
  · intro y hy
    have hne : y i ≠ y j := ne_of_lt (hy hij)
    dsimp only
    rw [← vandermonde_sq_div_gap i j hij y hne]
    unfold brownianEntranceDensity brownianEntranceWeight
    ring
  · exact measurableSet_strictChamber n

/-- The inverse ordered gap has a finite expectation under the actual
centered Brownian entrance probability measure. -/
theorem integrable_inverse_gap_brownianEntranceMeasure {n : ℕ}
    (i j : Fin n) (hij : i < j) (v : PositiveBrownianTime) :
    Integrable (fun y : StrictY n => (y.val j-y.val i)⁻¹) (brownianEntranceMeasure n v) := by
  unfold brownianEntranceMeasure
  rw [brownianEntranceKernel_apply]
  apply (integrable_withDensity_iff_integrable_smul'
    (measurable_brownianEntranceKernel_density n).of_uncurry_left
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
  have h := integrable_chamberVolume
    (integrableOn_brownianEntranceDensity_div_gap i j hij v.property.ne')
  simpa only [ENNReal.toReal_ofReal (brownianEntranceDensity_nonneg n v.property.ne' _),
    smul_eq_mul,div_eq_mul_inv] using h

theorem integral_inverse_gap_brownianEntranceMeasure {n : ℕ}
    (i j : Fin n) (v : PositiveBrownianTime) :
    (∫ y : StrictY n, (y.val j-y.val i)⁻¹ ∂brownianEntranceMeasure n v) =
      ∫ y : Fin n → ℝ in strictChamber n, brownianEntranceDensity n v.val y / (y j-y i) := by
  unfold brownianEntranceMeasure
  rw [brownianEntranceKernel_apply,integral_withDensity_eq_integral_toReal_smul
    (measurable_brownianEntranceKernel_density n).of_uncurry_left
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (brownianEntranceDensity_nonneg n v.property.ne' _),
    smul_eq_mul,← div_eq_mul_inv]
  exact integral_chamberVolume n (fun y => brownianEntranceDensity n v.val y / (y j-y i))

end InterlacingDiffusions
