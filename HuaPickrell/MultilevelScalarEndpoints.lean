module

public import HuaPickrell.DualGenerator
public import InterlacingDiffusions.Stochastic.FellerEndpoint
import Mathlib.Tactic

/-! The full-line endpoint certificates for the scalar generators in (15). -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal
open InterlacingDiffusions

namespace HuaPickrell.Multilevel

theorem affine_regular (c d : ℝ) :
    ScalarDiffusionRegularOn a (fun x => c * x + d) univ where
  isOpen := isOpen_univ
  ordConnected := Set.ordConnected_univ
  diffusion := by unfold a; fun_prop
  positive := fun x _ => a_pos x
  drift := by fun_prop

theorem diffusion_hasDerivAt (x : ℝ) : HasDerivAt a (2 * x) x := by
  unfold a
  simpa using ((hasDerivAt_id x).pow 2).const_add 1

private theorem deriv_log_a_at (x : ℝ) :
    HasDerivAt (fun y => Real.log (a y)) (2 * x / a x) x :=
  (diffusion_hasDerivAt x).log (a_pos x).ne'

private theorem deriv_log_slope_at (x : ℝ) :
    HasDerivAt (fun y => 2 * y / a y) ((2 * a x - (2 * x) * (2 * x)) / a x ^ 2) x := by
  have h : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul 2
  exact h.div (diffusion_hasDerivAt x) (a_pos x).ne'

private theorem log_generator_bound (c d x : ℝ) :
    a x * ((2 * a x - (2 * x) * (2 * x)) / a x ^ 2) +
      (c * x + d) * (2 * x / a x) ≤ 2 + 2 * |c| + 2 * |d| := by
  have hsq : x ^ 2 ≤ a x := by unfold a; linarith
  have hx : |x| ≤ a x := by
    unfold a
    nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]
  have hc : c * x ^ 2 ≤ |c| * a x :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg x)).trans
      (mul_le_mul_of_nonneg_left hsq (abs_nonneg c))
  have hd : d * x ≤ |d| * a x :=
    ((le_abs_self (d * x)).trans_eq (abs_mul d x)).trans
      (mul_le_mul_of_nonneg_left hx (abs_nonneg d))
  calc
    _ = (2 * a x - 4 * x ^ 2 + 2 * (c * x ^ 2) + 2 * (d * x)) / a x := by
      field_simp [(a_pos x).ne']; ring
    _ ≤ _ := (div_le_iff₀ (a_pos x)).2 (by nlinarith [sq_nonneg x])

private theorem log_le_affine_potential (c d x : ℝ) :
    Real.log (a x) ≤ (2 + 2 * |c| + 2 * |d|) *
      scalarFellerPotential a (fun y => c * y + d) 0 1 0 x := by
  let b (y : ℝ) := c * y + d
  let S := scalarScaleDensity a b 0 1
  let M := scalarSpeedPrimitive a b 0 1
  let C := 2 + 2 * |c| + 2 * |d|
  let F := scalarFellerPotential a b 0 1 0
  let slope (y : ℝ) := 2 * y / a y
  let g (y : ℝ) := C * M y - slope y / S y
  let u (y : ℝ) := C * F y - Real.log (a y)
  let R := affine_regular c d
  have hS (y : ℝ) : 0 < S y := scalarScaleDensity_pos a b 0 one_pos y
  have hM' (y : ℝ) : HasDerivAt M (1 / (a y * S y)) y :=
    R.hasDerivAt_speedPrimitive (mem_univ _) (mem_univ _) one_pos
  have hg (y : ℝ) : HasDerivAt g
      ((C - (a y * ((2 * a y - (2 * y) * (2 * y)) / a y ^ 2) + b y * slope y)) /
        (a y * S y)) y := by
    have hS' : HasDerivAt S (-(b y / a y) * S y) y :=
      R.hasDerivAt_scaleDensity (mem_univ _) (mem_univ _) 1
    have h := ((hM' y).const_mul C).sub ((deriv_log_slope_at y).div hS' (hS y).ne')
    convert h using 1
    dsimp only [slope]
    field_simp [(a_pos y).ne', (hS y).ne']; ring
  have hg_mono : Monotone g := monotone_of_deriv_nonneg
    (fun y => (hg y).differentiableAt) fun y => by
      rw [(hg y).deriv]
      exact div_nonneg (sub_nonneg.mpr (log_generator_bound c d y))
        (mul_pos (a_pos y) (hS y)).le
  have hg_zero : g 0 = 0 := by simp [g, M, slope]
  have hu (y : ℝ) : HasDerivAt u (S y * g y) y := by
    have h := ((R.hasDerivAt_fellerPotential (c := 0) (k := 1) (x := 0) (z := y)
      (mem_univ _) one_pos (mem_univ _) (mem_univ _)).const_mul C).sub (deriv_log_a_at y)
    convert h using 1
    simp only [g, S, M, slope, scalarFellerIntegrand, scalarSpeedPrimitive_base, sub_zero]
    field_simp [(scalarScaleDensity_pos a b 0 one_pos y).ne']; ring
  have hu_zero : u 0 = 0 := by simp [u, F, a, scalarFellerPotential]
  have huv : 0 ≤ u x := by
    rcases le_total 0 x with hx | hx
    · have hm : MonotoneOn u (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hu y).continuousAt.continuousWithinAt)
        (fun y _ => (hu y).differentiableAt.differentiableWithinAt) (fun y hy => by
          rw [(hu y).deriv]
          have hy' : 0 ≤ y := interior_subset hy
          exact mul_nonneg (hS y).le (hg_zero ▸ hg_mono hy'))
      simpa only [hu_zero] using hm (show 0 ∈ Ici (0 : ℝ) from le_rfl) hx hx
    · have hm : AntitoneOn u (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun y _ => (hu y).continuousAt.continuousWithinAt)
        (fun y _ => (hu y).differentiableAt.differentiableWithinAt) (fun y hy => by
          rw [(hu y).deriv]
          have hy' : y ≤ 0 := @interior_subset ℝ _ (Iic 0) y hy
          exact mul_nonpos_of_nonneg_of_nonpos (hS y).le (hg_zero ▸ hg_mono hy'))
      simpa only [hu_zero] using hm hx (show 0 ∈ Iic (0 : ℝ) from le_rfl) hx
  exact sub_nonneg.mp huv

private theorem log_a_ge_anchor (u : ℝ) (hu : 0 ≤ u) (x : ℝ)
    (hx : x = Real.exp u ∨ x = -Real.exp u) : u ≤ Real.log (a x) := by
  rw [← Real.log_exp u]
  apply Real.strictMonoOn_log.monotoneOn (Real.exp_pos u) (a_pos x)
  have he : 1 ≤ Real.exp u := by simpa using Real.exp_le_exp.mpr hu
  rcases hx with rfl | rfl <;> unfold a <;> nlinarith [sq_nonneg (Real.exp u - 1)]

/-- Neither end is reachable for the whole affine-drift family with `a(x)=1+x²`.
The two Feller scale-speed quantities are infinite with anchor zero. -/
theorem affine_feller_endpoints (c d : ℝ) :
    scalarFellerLowerSigma a (fun x => c * x + d) univ 0 1 0 = ⊤ ∧
    scalarFellerUpperSigma a (fun x => c * x + d) univ 0 1 0 = ⊤ := by
  let b (x : ℝ) := c * x + d
  let C := 2 + 2 * |c| + 2 * |d|
  let F := scalarFellerPotential a b 0 1 0
  let R := affine_regular c d
  have hC : 0 ≤ C := by unfold C; positivity
  constructor
  · let test := scalarFellerLowerSigma a b univ 0 1 0
    change test = ⊤
    by_contra htest
    let u := C * test.toReal + 1
    let x := -Real.exp u
    have hx : x ≤ 0 := neg_nonpos.mpr (Real.exp_pos u).le
    have hFx : 0 ≤ F x := R.fellerPotential_nonneg (mem_univ _) one_pos (mem_univ _) (mem_univ _)
    have hsmall : ENNReal.ofReal (F x) ≤ test := by
      rw [R.ofReal_fellerPotential_lower_eq (mem_univ _) one_pos (mem_univ _) (mem_univ _) hx]
      simp only [test, scalarFellerSigma, univ_inter, scalarFellerIntegrand, ← mul_neg, neg_sub,
        mul_comm]
      exact lintegral_mono_set (Ioc_subset_Iic_self : Ioc x 0 ⊆ Iic 0)
    have hle : F x ≤ test.toReal := by simpa [ENNReal.toReal_ofReal hFx] using ENNReal.toReal_mono htest hsmall
    have hlo := log_a_ge_anchor u (by unfold u; positivity) x (Or.inr rfl)
    have hhi := (log_le_affine_potential c d x).trans (mul_le_mul_of_nonneg_left hle hC)
    linarith [hlo.trans hhi]
  · let test := scalarFellerUpperSigma a b univ 0 1 0
    change test = ⊤
    by_contra htest
    let u := C * test.toReal + 1
    let x := Real.exp u
    have hx : 0 ≤ x := (Real.exp_pos u).le
    have hFx : 0 ≤ F x := R.fellerPotential_nonneg (mem_univ _) one_pos (mem_univ _) (mem_univ _)
    have hsmall : ENNReal.ofReal (F x) ≤ test := by
      rw [R.ofReal_fellerPotential_upper_eq (mem_univ _) one_pos (mem_univ _) (mem_univ _) hx]
      unfold test scalarFellerUpperSigma
      rw [univ_inter]
      exact lintegral_mono_set fun z hz => hz.1
    have hle : F x ≤ test.toReal := by simpa [ENNReal.toReal_ofReal hFx] using ENNReal.toReal_mono htest hsmall
    have hlo := log_a_ge_anchor u (by unfold u; positivity) x (Or.inl rfl)
    have hhi := (log_le_affine_potential c d x).trans (mul_le_mul_of_nonneg_left hle hC)
    linarith [hlo.trans hhi]

end HuaPickrell.Multilevel
