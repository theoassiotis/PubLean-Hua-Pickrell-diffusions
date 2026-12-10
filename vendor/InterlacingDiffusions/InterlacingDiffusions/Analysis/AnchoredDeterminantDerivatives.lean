module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Invertible determinant tests express increments of a vector of
functions as finite linear combinations of increments of real measures. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions

private theorem row_eq_sum_det_updateRows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (v : Fin n → ℝ) (j : Fin n) :
    v j = ∑ i, (A.updateRow i v).det / A.det * A i j := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hc (i : Fin n) : (v ᵥ* A⁻¹) i = (A.updateRow i v).det / A.det := by
    apply (eq_div_iff hA).2
    have h := congrFun (det_smul_inv_vecMul_eq_cramer_transpose A v hu) i
    rw [cramer_transpose_apply] at h
    simpa only [Pi.smul_apply,smul_eq_mul,mul_comm A.det] using h
  calc
    v j = ((v ᵥ* A⁻¹) ᵥ* A) j := by
      rw [vecMul_vecMul,nonsing_inv_mul A hu,vecMul_one]
    _ = _ := by
      change ∑ i, (v ᵥ* A⁻¹) i * A i j = _
      simp only [hc]

/-- If the row replacements of each increment are increments of finite
absolutely continuous measures, every component has an integrable
derivative on the entire open band. -/
theorem exists_integrable_primitive_of_anchoredDeterminantMeasures {n : ℕ}
    {l c : ℝ} (hlc : l < c)
    (g : Fin n → ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (sign : Fin n → ℝ) (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume)
    (hInc : ∀ s ∈ Ioo l c, ∀ t ∈ Ioo l c, s < t → ∀ i,
      (A.updateRow i (fun j => g j t - g j s)).det = sign i * (μ i).real (Ioc s t)) :
    ∃ f : Fin n → ℝ → ℝ, (∀ j, Measurable (f j) ∧ Integrable (f j)) ∧
      (∀ s ∈ Ioo l c, ∀ t ∈ Ioo l c, ∀ j, g j t = g j s + ∫ x in s..t, f j x) ∧
      (∀ᵐ x : ℝ, x ∈ Ioo l c → ∀ j, HasDerivAt (g j) (f j x) x) := by
  let w (i : Fin n) (x : ℝ) := ((μ i).rnDeriv volume x).toReal
  let coeff (i j : Fin n) := sign i / A.det * A i j
  let f (j : Fin n) (x : ℝ) := ∑ i, coeff i j * w i x
  have hw (i : Fin n) : Integrable (w i) := Measure.integrable_toReal_rnDeriv
  have hf (j : Fin n) : Integrable (f j) :=
    integrable_finsetSum _ fun i _ => (hw i).const_mul _
  have hfM (j : Fin n) : Measurable (f j) :=
    Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))
  have hMono (s : ℝ) (hs : s ∈ Ioo l c) (t : ℝ) (ht : t ∈ Ioo l c) (hst : s < t) (j : Fin n) :
      g j t - g j s = ∫ x in s..t, f j x := by
    rw [row_eq_sum_det_updateRows A hA (fun j => g j t-g j s) j]
    change _ = ∫ x in s..t, ∑ i, coeff i j * w i x
    rw [intervalIntegral.integral_finsetSum (fun i _ => ((hw i).const_mul (coeff i j)).intervalIntegrable)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hInc s hs t ht hst i,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hst.le]
    change _ = coeff i j * ∫ x in Ioc s t, ((μ i).rnDeriv volume x).toReal
    rw [Measure.setIntegral_toReal_rnDeriv (hμ i)]
    simp only [coeff]
    ring
  have hPrim (s : ℝ) (hs : s ∈ Ioo l c) (t : ℝ) (ht : t ∈ Ioo l c) (j : Fin n) :
      g j t = g j s + ∫ x in s..t, f j x := by
    rcases lt_trichotomy s t with hst | rfl | hts
    · linarith [hMono s hs t ht hst j]
    · simp
    · rw [intervalIntegral.integral_symm t s,← hMono t ht s hs hts j]
      ring
  refine ⟨f,fun j => ⟨hfM j,hf j⟩,hPrim,?_⟩
  filter_upwards [ae_all_iff.mpr (fun j : Fin n =>
    LocallyIntegrable.ae_hasDerivAt_integral (hf j).locallyIntegrable)] with x hx hxI j
  let s := (l+c)/2
  have hs : s ∈ Ioo l c := by
    change l < (l+c)/2 ∧ (l+c)/2 < c
    constructor <;> linarith
  refine ((hx j s).const_add (g j s)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo.mem_nhds hxI)] with t ht
  exact hPrim s hs t ht j

end InterlacingDiffusions
