module

public import HuaPickrell.CayleyCoefficients
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-! The chord and density of the Cayley eigenangle coordinates in
arXiv:1703.01813v3, §6.3. -/

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace HuaPickrell.Cayley

/-- Chord distance of two Cayley eigenangles in terms of the original
real eigenvalues. -/
theorem norm_exp_angle_sub_sq (x y : ℝ) :
    ‖Complex.exp (Complex.I * angle x) - Complex.exp (Complex.I * angle y)‖ ^ 2 =
      4 * (x - y)^2 / (a x * a y) := by
  have hFactor : Complex.exp (Complex.I * angle x) - Complex.exp (Complex.I * angle y) =
      Complex.exp (Complex.I * angle y) * (Complex.exp (Complex.I * (angle x - angle y : ℝ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  have hHalf : (angle x - angle y) / 2 = Real.arctan x - Real.arctan y := by
    unfold angle
    ring
  have htrig : Real.sin (Real.arctan x - Real.arctan y) =
      (x - y) / (Real.sqrt (a x) * Real.sqrt (a y)) := by
    rw [Real.sin_sub, Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
    change x / Real.sqrt (a x) * (1 / Real.sqrt (a y)) -
      (1 / Real.sqrt (a x)) * (y / Real.sqrt (a y)) =
       (x-y) / (Real.sqrt (a x) * Real.sqrt (a y))
    have hx : 0 < Real.sqrt (a x) := Real.sqrt_pos.2 (by unfold a; positivity)
    have hy : 0 < Real.sqrt (a y) := Real.sqrt_pos.2 (by unfold a; positivity)
    field_simp [hx.ne', hy.ne']
  rw [hFactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, hHalf, htrig, Real.norm_eq_abs, sq_abs,
    mul_pow, div_pow, mul_pow, Real.sq_sqrt (by unfold a; positivity),
    Real.sq_sqrt (by unfold a; positivity)]
  norm_num
  rw [mul_div_assoc]


/-- The unnormalized CUE eigenangle weight with respect to product
Lebesgue measure on the ordered cut. -/
def cueAngleWeight {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
    ‖Complex.exp (Complex.I * θ j) - Complex.exp (Complex.I * θ i)‖ ^ 2

private theorem prod_pair_mul {n : ℕ} (f : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), f i * f j) =
      ∏ i : Fin n, f i ^ (n - 1) := by
  classical
  have hSwap :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), f j) =
        ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j), f j := by
    calc
      _ = ∏ i : Fin n, ∏ j : Fin n, if i < j then f j else 1 := by
        simp only [Finset.prod_filter]
      _ = ∏ j : Fin n, ∏ i : Fin n, if i < j then f j else 1 := Finset.prod_comm
      _ = _ := by simp only [Finset.prod_filter]
  have hCard (i : Fin n) :
      (Finset.univ.filter (i < ·)).card + (Finset.univ.filter (· < i)).card = n - 1 := by
    have hDisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) := by
      refine Finset.disjoint_left.mpr fun j h₁ h₂ => ?_
      exact (asymm (Finset.mem_filter.mp h₁).2) (Finset.mem_filter.mp h₂).2
    have hUnion : Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) =
        Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => h.lt_or_gt.elim Or.inr Or.inl⟩
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  simp only [Finset.prod_mul_distrib]
  rw [hSwap]
  simp only [Finset.prod_const, ← Finset.prod_mul_distrib, ← pow_add, hCard]

private theorem speed_zero_eq (n : ℕ) (y : ℝ) : speed 0 n y = ((a y) ^ n)⁻¹ := by
  simp only [speed, Complex.zero_re, Complex.zero_im, neg_zero, zero_sub,
    mul_zero, zero_mul, Real.exp_zero, mul_one]
  change (a y) ^ (-(n : ℝ)) = _
  rw [Real.rpow_neg (by unfold a; positivity), Real.rpow_natCast]

/-- The Cayley Jacobian and the CUE Vandermonde yield exactly the rank
squared power of two times the original Hua–Pickrell weight at s=0. -/
theorem cueAngleWeight_change (n : ℕ) (x : Chamber n) :
    cueAngleWeight (angle ∘ x.val) * (∏ i : Fin n, 2 / a (x.val i)) =
      (2 : ℝ) ^ (n*n) * hpWeight 0 n x := by
  let J (i : Fin n) : ℝ := 2 / a (x.val i)
  have hChord (i j : Fin n) :
      ‖Complex.exp (Complex.I * angle (x.val j)) - Complex.exp (Complex.I * angle (x.val i))‖ ^ 2 =
        (x.val j - x.val i)^2 * (J i * J j) := by
    rw [norm_exp_angle_sub_sq]
    unfold J
    have hi : a (x.val i) ≠ 0 := by unfold a; positivity
    have hj : a (x.val j) ≠ 0 := by unfold a; positivity
    field_simp [hi, hj]
    ring
  have hV : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (x.val j - x.val i)^2) =
      (vandermonde x.val)^2 := by
    simp only [vandermonde, Finset.prod_pow]
  have hPow (i : Fin n) : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt i.isLt))
  have hTerms : (∏ i : Fin n, J i ^ (n - 1)) * (∏ i : Fin n, J i) =
      ∏ i : Fin n, J i ^ n := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_succ, hPow i]
  calc
    _ = ((vandermonde x.val)^2 *
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), J i * J j)) *
        (∏ i : Fin n, J i) := by
      simp only [cueAngleWeight, Function.comp_apply, hChord, Finset.prod_mul_distrib, hV]
      rfl
    _ = (vandermonde x.val)^2 * (∏ i : Fin n, J i ^ n) := by
      rw [prod_pair_mul, mul_assoc, hTerms]
    _ = (2 : ℝ) ^ (n*n) * hpWeight 0 n x := by
      have h (i : Fin n) : J i ^ n = 2^n * speed 0 n (x.val i) := by
        rw [speed_zero_eq, show J i = 2 / a (x.val i) from rfl, div_pow, div_eq_mul_inv]
      simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, hpWeight]
      ring

end HuaPickrell.Cayley
