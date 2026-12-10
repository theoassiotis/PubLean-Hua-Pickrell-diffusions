module

/- Exponential integrals on finite boxes.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import CauchyMoments.InterlacingVandermonde
public import InterlacingDiffusions.Analysis.ExponentialDeterminant

/-! The normalized exponential determinant on a strict interlacing box.
The recurrence for the exponential determinant is the checked finite-dimensional
identity from Interlacing Diffusions. The open box here is the one in the
Hermitian border formula. -/

@[expose] public section

open Set MeasureTheory CauchyMoments InterlacingDiffusions
open scoped ENNReal BigOperators

namespace HuaPickrell.DysonReuse

private theorem eigenvalueVandermonde_first {n : ℕ} (b : Fin (n + 1) → ℝ) :
    eigenvalueVandermonde b =
      (∏ i : Fin n, (b i.succ - b 0)) * eigenvalueVandermonde (fun i => b i.succ) := by
  simp only [eigenvalueVandermonde, Fin.prod_univ_succ, Fin.Ioi_zero_eq_map,
    Finset.prod_map, Fin.coe_succEmb, Fin.prod_Ioi_succ]

private theorem exponentialDet_shift_left {n : ℕ} (b x : Fin n → ℝ) (a : ℝ) :
    exponentialDet (fun i => b i + a) x =
      Real.exp (a * ∑ j, x j) * exponentialDet b x := by
  unfold exponentialDet
  have h :
      Matrix.of (fun (i j : Fin n) => Real.exp ((b i + a) * x j)) =
        Matrix.of (fun (i j : Fin n) => Real.exp (a * x j) *
          (Matrix.of (fun (i j : Fin n) => Real.exp (b i * x j))) i j) := by
    ext i j
    simp only [Matrix.of_apply, add_mul, Real.exp_add]
    ac_rfl
  rw [h, Matrix.det_mul_row, ← Real.exp_sum]
  simp only [Finset.mul_sum]

private theorem interlacingBox_ae_eq_fibre {n : ℕ} (y : Fin (n + 1) → ℝ) :
    interlacingBox y =ᵐ[volume] fibre y := by
  rw [show interlacingBox y = strictFibre y from (strictFibre_eq_pi y).symm]
  exact strictFibre_ae_eq_fibre y

/-- The scalar recurrence needed in the diagonal-source Weyl induction.
The reference measure is the actual Lebesgue measure on the strict box. -/
theorem lintegral_exponential_det_box {n : ℕ} (b : Fin (n + 1) → ℝ) (hb : StrictMono b)
    (y : Fin (n + 1) → ℝ) (hy : StrictMono y) :
    (∫⁻ x in interlacingBox y,
      ENNReal.ofReal (Real.exp (-b 0 * ∑ i, x i)) *
        ENNReal.ofReal (exponentialDet (fun i => b i.succ) x /
          eigenvalueVandermonde (fun i => b i.succ))) =
      ENNReal.ofReal (Real.exp (-b 0 * ∑ j, y j)) *
        ENNReal.ofReal (exponentialDet b y / eigenvalueVandermonde b) := by
  let tail : Fin n → ℝ := fun i => b i.succ
  let c : Fin n → ℝ := fun i => tail i - b 0
  have ht : StrictMono tail := hb.comp (fun _ _ hij => Fin.succ_lt_succ_iff.mpr hij)
  have hc : StrictMono c := fun _ _ hij => sub_lt_sub_right (ht hij) _
  have hv : 0 < eigenvalueVandermonde tail := eigenvalueVandermonde_pos_of_strictMono tail ht
  have hp : 0 < ∏ i : Fin n, c i :=
    Finset.prod_pos fun i _ => sub_pos.mpr (hb (Fin.succ_pos i))
  have hRec := exponentialDet_recurrence y b
    (fun i => (hy i.castSucc_lt_succ).le)
  rw [exponentialDet_comm y b, ← Real.exp_sum, ← Finset.sum_mul,
    ← Measure.restrict_congr_set (interlacingBox_ae_eq_fibre y)] at hRec
  change exponentialDet b y = Real.exp ((∑ j, y j) * b 0) *
    (∏ i, c i) * ∫ x in interlacingBox y, exponentialDet x c at hRec
  have hBoxComm : (∫ x in interlacingBox y, exponentialDet x c) =
      ∫ x in interlacingBox y, exponentialDet c x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => exponentialDet_comm x c)
  rw [hBoxComm] at hRec
  have hshift (x : Fin n → ℝ) :
      Real.exp (-b 0 * ∑ i, x i) * exponentialDet tail x = exponentialDet c x := by
    rw [← exponentialDet_shift_left tail x (-b 0)]
    simp only [c, sub_eq_add_neg]
  change (∫⁻ x in interlacingBox y,
      ENNReal.ofReal (Real.exp (-b 0 * ∑ i, x i)) *
        ENNReal.ofReal (exponentialDet tail x / eigenvalueVandermonde tail)) = _
  have hIntegrable : IntegrableOn (fun x => exponentialDet c x / eigenvalueVandermonde tail)
      (interlacingBox y) volume := by
    unfold IntegrableOn
    rw [Measure.restrict_congr_set (interlacingBox_ae_eq_fibre y)]
    exact ((integrableOn_exponentialDet_fibre y c).congr_fun
      (fun _ _ => exponentialDet_comm _ _) (measurableSet_fibre y)).div_const _
  have hNonneg : 0 ≤ᵐ[volume.restrict (interlacingBox y)]
      (fun x => exponentialDet c x / eigenvalueVandermonde tail) := by
    filter_upwards [ae_restrict_mem (measurableSet_interlacingBox y)] with x hx
    exact div_nonneg (exponentialDet_pos c x hc (strictMono_of_mem_interlacingBox y hy hx)).le hv.le
  calc
    _ = ∫⁻ x in interlacingBox y, ENNReal.ofReal (exponentialDet c x / eigenvalueVandermonde tail) := by
      apply lintegral_congr
      intro x
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_div_assoc, hshift]
    _ = ENNReal.ofReal ((∫ x in interlacingBox y, exponentialDet c x) /
        eigenvalueVandermonde tail) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable hNonneg, integral_div]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      rw [hRec, eigenvalueVandermonde_first]
      have hCancel :
          Real.exp (-b 0 * ∑ j, y j) * Real.exp ((∑ j, y j) * b 0) = 1 := by
        rw [← Real.exp_add]
        convert Real.exp_zero using 1
        ring
      rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, hCancel, one_mul]
      let J := ∫ x in interlacingBox y, exponentialDet c x
      change J / eigenvalueVandermonde tail =
        ((∏ i, c i) * J) / ((∏ i, c i) * eigenvalueVandermonde tail)
      field_simp [hp.ne', hv.ne']

end HuaPickrell.DysonReuse
