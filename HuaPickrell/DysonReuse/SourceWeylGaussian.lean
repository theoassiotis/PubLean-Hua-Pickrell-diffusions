module

/- Gaussian specialization of Weyl integration.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import HuaPickrell.DysonReuse.SourceWeyl
public import HuaPickrell.DysonReuse.GUEEntryDensity
public import HuaPickrell.DysonReuse.GUECoordinateEnergy

/-! The literal Gaussian entry density factors into its radial trace-square
weight and the external diagonal-source tilt. All constants are explicit
products of the scalar Gaussian normalizers. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory CauchyMoments
open scoped ENNReal BigOperators
namespace HuaPickrell.DysonReuse

/-- Positive real entry-density normalizer, with the diagonal-source
constant square completed. -/
def denseSourceGaussianConstant (n : ℕ) (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((∏ _ : Fin n, (Real.sqrt (2 * Real.pi * t))⁻¹) *
    ∏ _ : HermitianUpperIndex n,
      ((Real.sqrt (2 * Real.pi * (t/2)))⁻¹ * (Real.sqrt (2 * Real.pi * (t/2)))⁻¹)) *
    Real.exp (-(∑ i, (a i)^2)/(2*t))

theorem denseSourceGaussianConstant_pos (n : ℕ) (a : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) : 0 < denseSourceGaussianConstant n a t := by
  unfold denseSourceGaussianConstant
  apply mul_pos
  · apply mul_pos
    · exact Finset.prod_pos (fun _ _ => inv_pos.mpr (Real.sqrt_pos.2 (by positivity)))
    · exact Finset.prod_pos (fun _ _ => mul_pos
        (inv_pos.mpr (Real.sqrt_pos.2 (by positivity)))
        (inv_pos.mpr (Real.sqrt_pos.2 (by positivity))))
  · exact Real.exp_pos _

private theorem prod_gaussianPDFReal {ι : Type*} [Fintype ι]
    (m x : ι → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (∏ i, gaussianPDFReal (m i) (Real.toNNReal v) (x i)) =
      (∏ _ : ι, (Real.sqrt (2*Real.pi*v))⁻¹) *
        Real.exp (∑ i, -(x i-m i)^2/(2*v)) := by
  classical
  simp only [gaussianPDFReal_def, Real.coe_toNNReal _ hv,
    Finset.prod_mul_distrib, Real.exp_sum]

private theorem prod_gaussianPDFReal_pairs {ι : Type*} [Fintype ι]
    (x : ι → ℝ × ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (∏ i, gaussianPDFReal 0 (Real.toNNReal v) (x i).1 *
      gaussianPDFReal 0 (Real.toNNReal v) (x i).2) =
      (∏ _ : ι, ((Real.sqrt (2*Real.pi*v))⁻¹ * (Real.sqrt (2*Real.pi*v))⁻¹)) *
        Real.exp (∑ i, (-((x i).1)^2/(2*v) - ((x i).2)^2/(2*v))) := by
  classical
  simp only [gaussianPDFReal_def, Real.coe_toNNReal _ hv, sub_zero]
  simp_rw [show ∀ (r s A : ℝ), A*Real.exp r*(A*Real.exp s) =
    (A*A)*Real.exp (r+s) by intros; rw [Real.exp_add]; ring]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  simp only [neg_div, sub_eq_add_neg]

/-- Exact pointwise entry-density factorization on the coordinate chart. -/
theorem denseGUEEntryCoordinateDensity_factorization (n : ℕ) (a : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (c : HermitianCoordinates n) :
    denseGUEEntryCoordinateDensity n a t c =
      ENNReal.ofReal (denseSourceGaussianConstant n a t) *
        ENNReal.ofReal (Real.exp (-((∑ i, (c.1 i)^2) +
          2*∑ p : HermitianUpperIndex n, ((c.2 p).1^2+(c.2 p).2^2))/(2*t))) *
        ENNReal.ofReal (Real.exp (∑ i, (a i/t)*c.1 i)) := by
  classical
  have ht0 : t ≠ 0 := ht.ne'
  have hdiag : (∑ i, -(c.1 i-a i)^2/(2*t)) =
      -(∑ i, (c.1 i)^2)/(2*t) + (∑ i, (a i/t)*c.1 i) -
        (∑ i, (a i)^2)/(2*t) := by
    simp only [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
    ring
  have hoff : (∑ p : HermitianUpperIndex n,
      (-((c.2 p).1)^2/(2*(t/2)) - ((c.2 p).2)^2/(2*(t/2)))) =
      -(2*∑ p : HermitianUpperIndex n, ((c.2 p).1^2+(c.2 p).2^2))/(2*t) := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    field_simp
    ring
  rw [denseGUEEntryCoordinateDensity, prod_gaussianPDFReal _ _ ht.le,
    prod_gaussianPDFReal_pairs _ (by positivity : 0 ≤ t/2)]
  rw [hdiag, hoff]
  rw [← ENNReal.ofReal_mul (le_of_lt (denseSourceGaussianConstant_pos n a ht)),
    ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt (denseSourceGaussianConstant_pos n a ht))
      (le_of_lt (Real.exp_pos _)))]
  congr 1
  unfold denseSourceGaussianConstant
  have he : -(∑ i, (c.1 i)^2)/(2*t) + (∑ i, (a i/t)*c.1 i) -
      (∑ i, (a i)^2)/(2*t) +
      -(2*∑ p : HermitianUpperIndex n, ((c.2 p).1^2+(c.2 p).2^2))/(2*t) =
      -(∑ i, (a i)^2)/(2*t) +
        -((∑ i, (c.1 i)^2)+2*∑ p : HermitianUpperIndex n,
          ((c.2 p).1^2+(c.2 p).2^2))/(2*t) + (∑ i, (a i/t)*c.1 i) := by ring
  rw [show ∀ A B r s : ℝ, A*Real.exp r*(B*Real.exp s) = A*B*Real.exp (r+s)
    by intros; rw [Real.exp_add]; ring]
  rw [he, Real.exp_add, Real.exp_add]
  ring


/-- The intrinsic matrix entry density is exactly a positive finite
constant times the radial trace-square Gaussian and the literal source tilt. -/
theorem denseGUEEntryDensity_factorization (n : ℕ) (a : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (H : HermitianMatrix n) :
    denseGUEEntryDensity n a t H =
      ENNReal.ofReal (denseSourceGaussianConstant n a t) *
        ENNReal.ofReal (Real.exp (-(Matrix.trace
          ((H : Matrix (Fin n) (Fin n) ℂ)*(H : Matrix (Fin n) (Fin n) ℂ))).re/(2*t))) *
        denseSourceTilt (fun i => a i/t) H := by
  have h := denseGUEEntryCoordinateDensity_factorization n a ht (hermitianToCoordinates H)
  simpa only [denseGUEEntryDensity, hermitianToCoordinates,
    denseGUE_trace_square_coordinate_energy, denseSourceTilt] using h

/-- Exact intrinsic Gaussian matrix law in radial/source density form. -/
theorem denseGUEEntryLaw_eq_withDensity_source (n : ℕ) (a : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    denseGUEEntryLaw n a t = (hermitianEntryMeasure n).withDensity (fun H =>
      ENNReal.ofReal (denseSourceGaussianConstant n a t) *
        ENNReal.ofReal (Real.exp (-(Matrix.trace
          ((H : Matrix (Fin n) (Fin n) ℂ)*(H : Matrix (Fin n) (Fin n) ℂ))).re/(2*t))) *
        denseSourceTilt (fun i => a i/t) H) := by
  rw [denseGUEEntryLaw_eq_withDensity n a ht]
  congr 1
  funext H
  exact denseGUEEntryDensity_factorization n a ht H

/-- No unnamed normalization premise is needed: the constant is finite
and strictly positive for every dimension, source, and positive time. -/
theorem exists_denseGUEEntryDensity_factorization (n : ℕ) (a : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ H : HermitianMatrix n,
      denseGUEEntryDensity n a t H = C *
        ENNReal.ofReal (Real.exp (-(Matrix.trace
          ((H : Matrix (Fin n) (Fin n) ℂ)*(H : Matrix (Fin n) (Fin n) ℂ))).re/(2*t))) *
        denseSourceTilt (fun i => a i/t) H := by
  refine ⟨ENNReal.ofReal (denseSourceGaussianConstant n a t),
    ENNReal.ofReal_pos.mpr (denseSourceGaussianConstant_pos n a ht),
    ENNReal.ofReal_lt_top, ?_⟩
  exact denseGUEEntryDensity_factorization n a ht

end HuaPickrell.DysonReuse
