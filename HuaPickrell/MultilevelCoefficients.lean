module

public import HuaPickrell.MultilevelScalarEndpoints
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceCoefficients
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Coefficients and endpoint witnesses for the unequal reflected rows in (15). -/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal Interval
open InterlacingDiffusions InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

private theorem sigma_hasDerivAt (x : ℝ) : HasDerivAt sigma (2 * x / sigma x) x := by
  have ha : HasDerivAt (fun y : ℝ => 2 * a y) (4 * x) x := by
    convert (diffusion_hasDerivAt x).const_mul 2 using 1
    ring
  have hσ : 0 < sigma x := Real.sqrt_pos.2 (mul_pos two_pos (a_pos x))
  have hs : HasDerivAt sigma ((1 / (2 * sigma x)) * (4 * x)) x :=
    (Real.hasDerivAt_sqrt (mul_pos two_pos (a_pos x)).ne').comp x ha
  convert hs using 1
  field_simp [hσ.ne']
  ring

theorem lipschitz_sigma : LipschitzWith 2 sigma := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun y => (sigma_hasDerivAt y).differentiableAt)
  intro x
  apply NNReal.coe_le_coe.mp
  change |deriv sigma x| ≤ 2
  have hσ : 0 < sigma x := Real.sqrt_pos.2 (mul_pos two_pos (a_pos x))
  have hsq : sigma x ^ 2 = 2 * (1 + x ^ 2) := by
    exact Real.sq_sqrt (mul_pos two_pos (a_pos x)).le
  rw [(sigma_hasDerivAt x).deriv, abs_div, abs_mul, abs_of_pos hσ, abs_of_nonneg two_pos.le]
  have hbound : |x| ≤ sigma x := by
    by_contra! hlt
    have h := pow_lt_pow_left₀ hlt hσ.le (show (2 : ℕ) ≠ 0 by decide)
    rw [sq_abs, hsq] at h
    nlinarith [sq_nonneg x]
  exact (div_le_iff₀ hσ).2 (mul_le_mul_of_nonneg_left hbound two_pos.le)

theorem quadraticYW : InterlacingDiffusions.Analysis.YWModulusData (fun r => r ^ 2) where
  positive := fun _ hr => sq_pos_of_pos hr
  monotone := fun _ hx _ _ hxy => pow_le_pow_left₀ hx.le hxy 2
  reciprocal_diverges := by
    intro b hb M
    let q := b⁻¹ + |M| + 1
    have hq : 0 < q := by unfold q; positivity
    let v := q⁻¹
    have hv : 0 < v := inv_pos.mpr hq
    have hvb : v < b := (inv_lt_comm₀ hq hb).2 (by unfold q; linarith [abs_nonneg M])
    refine ⟨v, hv, hvb, ?_⟩
    have hzero : (0 : ℝ) ∉ [[v,b]] := notMem_uIcc_of_lt hv (hv.trans hvb)
    have h := integral_zpow (a := v) (b := b) (n := (-2 : ℤ))
      (Or.inr ⟨by decide, hzero⟩)
    have he : (∫ x in v..b, 1 / x ^ (2 : ℕ)) = v⁻¹ - b⁻¹ := by
      norm_num [zpow_neg, one_div] at h ⊢
      linarith only [h]
    rw [he]
    unfold v q
    rw [inv_inv]
    linarith [le_abs_self M]

theorem lipschitz_affine (c d : ℝ) : LipschitzWith ‖c‖₊ (fun x : ℝ => c * x + d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs]
  rw [show c * x + d - (c * y + d) = c * (x - y) by ring, abs_mul]

/-- Original row `n+2` has the level-`n+2` affine drift and only moving walls. -/
def rowCoefficients (s : ℂ) (n : ℕ) : MultilevelUpperCoefficients where
  σ := sigma
  b := drift s (n + 2)
  domain := univ
  eL := none
  eU := none
  ρ := fun r => r ^ 2
  modulus := quadraticYW
  K := 4
  noise_le := by
    intro x _ y _ _
    have h : |sigma x - sigma y| ≤ 2 * |x - y| := by
      simpa only [Real.dist_eq, NNReal.coe_ofNat] using lipschitz_sigma.dist_le_mul x y
    change (sigma x - sigma y) ^ 2 ≤ (4 : ℝ) * |x - y| ^ 2
    rw [← sq_abs (sigma x - sigma y)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by ring)
  L := ‖(2 - 2 * ((n + 2 : ℕ) : ℝ) - 2 * s.re : ℝ)‖₊
  drift_lipschitz := (lipschitz_affine _ _).lipschitzOnWith
  wall_order := by simp

def rowRegularity (s : ℂ) (n : ℕ) : GTSourceRowRegularity univ (rowCoefficients s n) where
  a := a
  diffusion_eq := rfl
  regular := affine_regular _ _
  domain_eq := by simp [rowCoefficients, gtPhysicalInterval]
  left_wall := by simp [rowCoefficients]
  right_wall := by simp [rowCoefficients]
  left_of_interior := by simp [rowCoefficients]
  right_of_interior := by simp [rowCoefficients]
  c := 0
  c_mem := mem_univ _
  k := 1
  k_pos := one_pos
  v := 0
  v_mem := mem_univ _
  lower_inaccessible := fun _ => (affine_feller_endpoints _ _).1
  upper_inaccessible := fun _ => (affine_feller_endpoints _ _).2

end HuaPickrell.Multilevel
