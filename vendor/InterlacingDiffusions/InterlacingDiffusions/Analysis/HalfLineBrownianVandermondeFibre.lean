module

public import InterlacingDiffusions.Analysis.IidVandermonde
public import InterlacingDiffusions.BrownianLink

/-! Ordinary Lebesgue integrals of the two polynomial weights in the
half-line Brownian interlacing fibres of §3.3. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InterlacingDiffusions.Analysis

private theorem integral_monomialDet_Icc {n : ℕ} (a b : Fin n → ℝ)
    (k : Fin n → ℕ) (hab : ∀ i, a i ≤ b i) :
    (∫ y in Icc a b, (Matrix.of (fun i j => (y i) ^ k j)).det) =
      (Matrix.of (fun i j => ((b i) ^ (k j+1) - (a i) ^ (k j+1)) / (k j+1 : ℝ))).det := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rw [integral_det_rows_pi _ (fun _ j t => t ^ k j)]
  · congr 1
    ext i j
    simp only [Matrix.of_apply]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab i), integral_pow]
  · intro i j
    exact (continuous_pow (k j)).continuousOn.integrableOn_compact isCompact_Icc

/-- Before inserting the constant dual speed density, the unequal fibre
normalizes the odd-column determinant by `2^n n!`. -/
theorem integral_halfLine_unequal_vandermonde {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : Monotone x) :
    (∫ y in fibre x, (∏ i, y i) * vandermonde (fun i => (y i)^2)) =
      (1 / 2 : ℝ)^n * (vandermonde (fun i => (x i)^2) / (n.factorial : ℝ)) := by
  have hdet (y : Fin n → ℝ) :
      (∏ i, y i) * vandermonde (fun i => (y i)^2) =
        (Matrix.of (fun i j : Fin n => (y i)^(2*j.val+1))).det := by
    rw [vandermonde, ← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [Matrix.of_apply,Matrix.vandermonde_apply,pow_succ]
    ring
  have hc := integral_monomialDet_Icc (lower x) (upper x) (fun j => 2*j.val+1)
    (lower_le_upper hx)
  simp only [fibre,hdet]
  rw [hc]
  let z : Fin (n+1) → ℝ := fun i => (x i)^2
  have he :
      (Matrix.of (fun i j : Fin n =>
        (upper x i ^ (2 * j.val + 1 + 1) - lower x i ^ (2 * j.val + 1 + 1)) /
          ((2 * j.val + 1 : ℕ) + 1 : ℝ))).det =
        (Matrix.of (fun i j : Fin n => (1/2 : ℝ) * integratedPowers z i j)).det := by
    congr 1
    ext i j
    have hj : 2 * j.val + 1 + 1 = 2 * (j.val+1) := by omega
    simp only [Matrix.of_apply,integratedPowers,upper,lower,z,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      Nat.cast_ofNat,← pow_mul]
    rw [hj]
    have h : (j.val : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at he ⊢
  rw [he, Matrix.det_mul_row, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    det_integratedPowers]

/-- In the half-line equal fibre, the first lower interval is `[0,x₀]`
and every subsequent lower interval lies between adjacent upper entries. -/
def halfLineEqualFibre {n : ℕ} (x : Fin (n+1) → ℝ) : Set (Fin (n+1) → ℝ) :=
  Icc (Fin.cons 0 (fun i : Fin n => x i.castSucc)) x

/-- Before inserting the constant dual speed density, the equal fibre
normalizes the even-column determinant by the product of odd degrees. -/
theorem integral_halfLine_equal_vandermonde {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : Monotone x) (hx0 : 0 ≤ x 0) :
    (∫ y in halfLineEqualFibre x, vandermonde (fun i => (y i)^2)) =
      (∏ j : Fin (n+1), (2 * (j.val : ℝ) + 1)⁻¹) *
        ((∏ i, x i) * vandermonde (fun i => (x i)^2)) := by
  let a : Fin (n+1) → ℝ := Fin.cons 0 (fun i : Fin n => x i.castSucc)
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of (fun i j => (x i)^(2*j.val+1))
  have hA (i : Fin (n+1)) : a i ≤ x i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [a,Fin.cons_zero] using hx0
    · simpa only [a,Fin.cons_succ] using hx j.castSucc_le_succ
  have hdet (y : Fin (n+1) → ℝ) :
      vandermonde (fun i => (y i)^2) =
        (Matrix.of (fun i j : Fin (n+1) => (y i)^(2*j.val))).det := by
    rw [vandermonde]
    congr 1
    ext i j
    simp [Matrix.vandermonde_apply,pow_mul]
  have hrow :
      M.det = (Matrix.of (fun i j : Fin (n+1) => x i ^ (2*j.val+1) -
        a i ^ (2*j.val+1))).det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    · intro j
      simp [M,a]
    · intro i j
      simp [M,a]
  have hmul : M.det = (∏ i, x i) * vandermonde (fun i => (x i)^2) := by
    rw [vandermonde, ← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [M,Matrix.of_apply,Matrix.vandermonde_apply,pow_succ]
    ring
  rw [halfLineEqualFibre, ← hmul, hrow]
  simp only [hdet]
  rw [integral_monomialDet_Icc a x (fun j => 2*j.val) hA, ← Matrix.det_mul_row]
  simp only [Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  ring


theorem halfLineEqualFibre_eq_interlaces {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : Monotone x) (hx0 : 0 ≤ x 0) :
    halfLineEqualFibre x = {y | equalInterlaces x y ∧ ∀ i, 0 ≤ y i} := by
  let a : Fin (n+1) → ℝ := Fin.cons 0 (fun j : Fin n => x j.castSucc)
  ext y
  change (∀ i, a i ≤ y i) ∧ (∀ i, y i ≤ x i) ↔ _
  constructor
  · rintro ⟨hL,hU⟩
    refine ⟨⟨hU,?_⟩,?_⟩
    · intro i j hij
      refine Fin.cases (fun h => ?_) (fun k h => ?_) j hij
      · simp at h
      · have hi : i = k.castSucc := Fin.ext (Nat.add_right_cancel h)
        subst i
        simpa only [a,Fin.cons_succ] using hL k.succ
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [a,Fin.cons_zero] using hL 0
      · exact hx0.trans ((hx bot_le).trans (by simpa only [a,Fin.cons_succ] using hL j.succ))
  · rintro ⟨⟨hU,hL⟩,hy0⟩
    refine ⟨?_,hU⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [a,Fin.cons_zero] using hy0 0
    · simpa only [a,Fin.cons_succ] using hL j.castSucc j.succ rfl

/-- With the source dual speed density two, the unequal normalizer is
exactly the even-column Vandermonde divided by the factorial. -/
theorem weightedNormalizer_halfLine_unequal {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : Monotone x) (hx0 : ∀ i, 0 ≤ x i) :
    weightedNormalizer (fun _ => 2)
      (fun y => ENNReal.ofReal ((∏ i, y i) * vandermonde (fun i => (y i)^2))) x =
      ENNReal.ofReal (vandermonde (fun i => (x i)^2) / (n.factorial : ℝ)) := by
  let f (y : Fin n → ℝ) := (∏ i, y i) * vandermonde (fun i => (y i)^2)
  have hf : Continuous f := by
    apply Continuous.mul
    · exact continuous_finsetProd _ fun i _ => continuous_apply i
    · exact continuous_vandermonde.comp (continuous_pi fun i => (continuous_apply i).pow 2)
  have hi : IntegrableOn f (fibre x) volume := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (fibre x)] f := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (fibre x) from measurableSet_Icc)] with y hy
    have hnon (i : Fin n) : 0 ≤ y i := (hx0 i.castSucc).trans (hy.1 i)
    have hmon := monotone_of_mem_fibre hx hy
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hnon i)
      (vandermonde_nonneg fun i j hij => pow_le_pow_left₀ (hnon i) (hmon hij) _)
  unfold weightedNormalizer
  change (∫⁻ y in fibre x, (∏ _ : Fin n, (2 : ℝ≥0∞)) * ENNReal.ofReal (f y)) = _
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hi hnn]
  change (2 : ℝ≥0∞)^n * ENNReal.ofReal
    (∫ y in fibre x, (∏ i, y i) * vandermonde (fun i => (y i)^2)) = _
  rw [integral_halfLine_unequal_vandermonde x hx, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_assoc,← mul_pow]
  norm_num

/-- The explicit polynomial normalizer is strictly positive and finite on
the ordinary half-line unequal chamber. -/
theorem weightedNormalizer_halfLine_unequal_pos_finite {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    let H := weightedNormalizer (fun _ => 2)
      (fun y => ENNReal.ofReal ((∏ i, y i) * vandermonde (fun i => (y i)^2))) x
    0 < H ∧ H < ⊤ := by
  dsimp only
  rw [weightedNormalizer_halfLine_unequal x hx.monotone hx0]
  refine ⟨ENNReal.ofReal_pos.mpr (div_pos (vandermonde_pos ?_) (by positivity)),
    ENNReal.ofReal_lt_top⟩
  intro i j hij
  exact pow_lt_pow_left₀ (hx hij) (hx0 i) (by decide : 2 ≠ 0)


/-- With the source dual speed density two, the equal normalizer on the
weak half-line fibre has the explicit odd-column product. -/
theorem lintegral_halfLine_equal_vandermonde_speedTwo {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : Monotone x) (hx0 : 0 ≤ x 0) :
    (∫⁻ y in halfLineEqualFibre x, (∏ _ : Fin (n+1), (2 : ℝ≥0∞)) *
      ENNReal.ofReal (vandermonde (fun i => (y i)^2))) =
      ENNReal.ofReal ((2 : ℝ)^(n+1) * (∏ j : Fin (n+1), (2 * (j.val : ℝ) + 1)⁻¹) *
        ((∏ i, x i) * vandermonde (fun i => (x i)^2))) := by
  let f (y : Fin (n+1) → ℝ) := vandermonde (fun i => (y i)^2)
  have hf : Continuous f :=
    continuous_vandermonde.comp (continuous_pi fun i => (continuous_apply i).pow 2)
  have hi : IntegrableOn f (halfLineEqualFibre x) volume :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (halfLineEqualFibre x)] f := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (halfLineEqualFibre x) from
      measurableSet_Icc)] with y hy
    rw [halfLineEqualFibre_eq_interlaces x hx hx0] at hy
    change equalInterlaces x y ∧ ∀ i, 0 ≤ y i at hy
    have hm : Monotone y := Fin.monotone_iff_le_succ.mpr fun i =>
      (hy.1.1 i.castSucc).trans (hy.1.2 i.castSucc i.succ rfl)
    exact vandermonde_nonneg fun i j hij => pow_le_pow_left₀ (hy.2 i) (hm hij) _
  change (∫⁻ y in halfLineEqualFibre x, (∏ _ : Fin (n+1), (2 : ℝ≥0∞)) * ENNReal.ofReal (f y)) = _
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hi hnn]
  change (2 : ℝ≥0∞)^(n+1) * ENNReal.ofReal
    (∫ y in halfLineEqualFibre x, vandermonde (fun i => (y i)^2)) = _
  rw [integral_halfLine_equal_vandermonde x hx hx0, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem lintegral_halfLine_equal_vandermonde_speedTwo_pos_finite {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : StrictMono x) (hx0 : 0 < x 0) :
    let H := ∫⁻ y in halfLineEqualFibre x, (∏ _ : Fin (n+1), (2 : ℝ≥0∞)) *
      ENNReal.ofReal (vandermonde (fun i => (y i)^2))
    0 < H ∧ H < ⊤ := by
  dsimp only
  rw [lintegral_halfLine_equal_vandermonde_speedTwo x hx.monotone hx0.le]
  have hpos (i : Fin (n+1)) : 0 < x i := hx0.trans_le (hx.monotone bot_le)
  have hV : 0 < vandermonde (fun i => (x i)^2) :=
    vandermonde_pos fun i j hij => pow_lt_pow_left₀ (hx hij) (hpos i).le (by decide : 2 ≠ 0)
  have hX : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hpos i
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity),ENNReal.ofReal_lt_top⟩

end InterlacingDiffusions.Analysis
