module

public import HuaPickrell.Definitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The exact Itô coefficients of the Cayley eigenangle coordinate in
arXiv:1703.01813v3, §6.3, equation (18). -/

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace HuaPickrell.Cayley

/-- The eigenangle in the open cut interval corresponding to a finite
real eigenvalue. -/
def angle (x : ℝ) : ℝ := 2 * Real.arctan x

theorem angle_mem_openCut (x : ℝ) : angle x ∈ Ioo (-Real.pi) Real.pi := by
  obtain ⟨hl, hu⟩ := Real.arctan_mem_Ioo x
  exact ⟨by unfold angle; linarith only [hl], by unfold angle; linarith only [hu]⟩

theorem angle_strictMono : StrictMono angle :=
  fun _ _ h => mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by norm_num)

@[simp] theorem angle_half (x : ℝ) : angle x / 2 = Real.arctan x := by
  unfold angle
  ring

@[simp] theorem tan_half_angle (x : ℝ) : Real.tan (angle x / 2) = x := by
  rw [angle_half, Real.tan_arctan]

theorem contDiff_angle : ContDiff ℝ 2 angle :=
  contDiff_const.mul Real.contDiff_arctan

theorem hasDerivAt_angle (x : ℝ) : HasDerivAt angle (2 / a x) x := by
  unfold angle a
  simpa only [div_eq_mul_inv, one_mul] using (Real.hasDerivAt_arctan x).const_mul 2

theorem hasDerivAt_deriv_angle (x : ℝ) : HasDerivAt (deriv angle) (-4 * x / (a x)^2) x := by
  have hd : deriv angle = fun x => 2 / a x := funext fun x => (hasDerivAt_angle x).deriv
  rw [hd]
  have ha : HasDerivAt a (2 * x) x := by
    unfold a
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have hpos : 0 < a x := by unfold a; positivity
  have h := (hasDerivAt_const x (2 : ℝ)).div ha hpos.ne'
  convert h using 1
  ring

private theorem cos_half_angle_sq (x : ℝ) : Real.cos (angle x / 2)^2 = (a x)⁻¹ := by
  rw [angle_half, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  exact one_div _

private theorem sin_mul_cos_half_angle (x : ℝ) :
    Real.sin (angle x / 2) * Real.cos (angle x / 2) = x / a x := by
  rw [angle_half, Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one, ← sq,
    Real.sq_sqrt (by positivity)]
  rfl

/-- The diffusion coefficient in (18), on the same Brownian driver. -/
theorem angle_diffusion (x : ℝ) : deriv angle x * sigma x =
    2 * Real.sqrt 2 * Real.cos (angle x / 2) := by
  have ha : 0 < a x := by unfold a; positivity
  rw [(hasDerivAt_angle x).deriv, sigma, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
    angle_half, Real.cos_arctan]
  change 2 / a x * (Real.sqrt 2 * Real.sqrt (a x)) = 2 * Real.sqrt 2 * (1 / Real.sqrt (a x))
  field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']
  nlinarith only [Real.sq_sqrt ha.le]

/-- The rank-dependent circular drift with the pair interaction written in
the source's tangent coordinate. -/
def angleDrift (s : ℂ) (n : ℕ) (i : Fin n) (θ : Fin n → ℝ) : ℝ :=
  (-4 * (n : ℝ) - 4 * s.re) * Real.sin (θ i / 2) * Real.cos (θ i / 2) +
  4 * s.im * Real.cos (θ i / 2)^2 +
  ∑ j ∈ Finset.univ.erase i, 4 / (Real.tan (θ i / 2) - Real.tan (θ j / 2))

/-- Exact drift in (18), including the Itô correction and each singular
interaction term. -/
theorem angle_particleDrift (s : ℂ) (n : ℕ) (i : Fin n) (x : Chamber n) :
    deriv angle (x.val i) * particleDrift s n i x + a (x.val i) * (deriv (deriv angle) (x.val i)) =
      angleDrift s n i (angle ∘ x.val) := by
  have ha : a (x.val i) ≠ 0 := by unfold a; positivity
  simp only [angleDrift, Function.comp_apply, tan_half_angle, cos_half_angle_sq,
    (hasDerivAt_angle _).deriv, (hasDerivAt_deriv_angle _).deriv, particleDrift, mul_add, Finset.mul_sum]
  have hSum : (∑ j ∈ Finset.univ.erase i,
        2 / a (x.val i) * (2 * a (x.val i) / (x.val i - x.val j))) =
      ∑ j ∈ Finset.univ.erase i, 4 / (x.val i - x.val j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_div_assoc]
    congr 1
    field_simp [ha]
    ring
  rw [hSum, mul_assoc ((-4 : ℝ) * n - 4 * s.re), sin_mul_cos_half_angle]
  unfold drift
  field_simp [ha]
  ring

end HuaPickrell.Cayley
