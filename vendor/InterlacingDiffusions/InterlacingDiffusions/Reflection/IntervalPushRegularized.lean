module

public import InterlacingDiffusions.Reflection.IntervalPushPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Smooth interval tests for estimating actual inward contact pushes.
The denominator stays positive even on a collapsed interval. -/

@[expose] public section
noncomputable section

namespace InterlacingDiffusions.Reflection

def intervalPushWeight (ε d : ℝ) : ℝ :=
  d ^ 2 / (d ^ 2 + ε ^ 2)

def intervalPushRegularized (ε l x r : ℝ) : ℝ :=
  (x-l) * (r-x) * (r-l) / ((r-l)^2 + ε^2)

theorem intervalPushRegularized_eq_mul (ε l x r : ℝ) :
    intervalPushRegularized ε l x r =
      intervalPushPotential l x r * intervalPushWeight ε (r-l) := by
  by_cases h : r - l = 0
  · simp [intervalPushRegularized, intervalPushPotential, intervalPushWeight, h]
  · unfold intervalPushRegularized intervalPushPotential intervalPushWeight
    have hD : (r-l)^2 + ε^2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
    field_simp [h, hD]

theorem contDiff_intervalPushRegularized {ε : ℝ} (hε : ε ≠ 0) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun p : ℝ × ℝ × ℝ => intervalPushRegularized ε p.1 p.2.1 p.2.2) := by
  unfold intervalPushRegularized
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · intro p
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)).ne'

theorem intervalPushWeight_nonneg (ε d : ℝ) : 0 ≤ intervalPushWeight ε d :=
  div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem intervalPushWeight_le_one {ε d : ℝ} (hε : ε ≠ 0) :
    intervalPushWeight ε d ≤ 1 := by
  unfold intervalPushWeight
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)), one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem hasDerivAt_intervalPushWeight {ε : ℝ} (hε : ε ≠ 0) (d : ℝ) :
    HasDerivAt (intervalPushWeight ε) (2*d*ε^2 / (d^2+ε^2)^2) d := by
  have hD : 0 < d^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  have h := ((hasDerivAt_id d).pow 2).div
    (((hasDerivAt_id d).pow 2).add (hasDerivAt_const d (ε^2))) hD.ne'
  convert h using 1
  · rfl
  · simp only [Pi.add_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat]
    ring

theorem hasDerivAt_intervalPushWeight_deriv {ε : ℝ} (hε : ε ≠ 0) (d : ℝ) :
    HasDerivAt (deriv (intervalPushWeight ε))
      (2*ε^2*(ε^2-3*d^2) / (d^2+ε^2)^3) d := by
  rw [show deriv (intervalPushWeight ε) = fun u => 2*u*ε^2 / (u^2+ε^2)^2 from
    funext fun u => (hasDerivAt_intervalPushWeight hε u).deriv]
  have hD : 0 < d^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  have h := (((hasDerivAt_id d).const_mul 2).mul_const (ε^2)).div
    ((((hasDerivAt_id d).pow 2).add (hasDerivAt_const d (ε^2))).pow 2)
    (pow_ne_zero _ hD.ne')
  convert h using 1
  · rfl
  · simp only [Pi.add_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat]
    field_simp [hD.ne']
    ring

theorem intervalPushWeight_deriv_bounds {ε d : ℝ} (hε : ε ≠ 0) (hd : 0 < d) :
    |deriv (intervalPushWeight ε) d| ≤ 2/d ∧
    |deriv (deriv (intervalPushWeight ε)) d| ≤ 6/d^2 := by
  let D := d^2+ε^2
  have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  have hA : d^2 ≤ D := le_add_of_nonneg_right (sq_nonneg _)
  have hB : ε^2 ≤ D := le_add_of_nonneg_left (sq_nonneg _)
  constructor
  · rw [(hasDerivAt_intervalPushWeight hε d).deriv, abs_of_nonneg (by positivity)]
    change 2*d*ε^2 / D^2 ≤ 2/d
    rw [div_le_div_iff₀ (pow_pos hD _) hd]
    have hAB : d^2 * ε^2 ≤ D^2 := by
      simpa only [pow_two D] using (mul_le_mul hA hB (sq_nonneg _) hD.le)
    nlinarith only [hAB]
  · rw [(hasDerivAt_intervalPushWeight_deriv hε d).deriv, abs_div,
      abs_of_pos (pow_pos hD 3)]
    change |2*ε^2*(ε^2-3*d^2)| / D^3 ≤ 6/d^2
    have hsq : |ε^2-3*d^2| ≤ 3 * D := by
      apply abs_le.mpr
      dsimp [D]
      constructor <;> nlinarith [sq_nonneg ε, sq_nonneg d]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*ε^2),
      div_le_div_iff₀ (pow_pos hD _) (pow_pos hd _)]
    calc
      2 * ε^2 * |ε^2-3*d^2| * d^2 ≤ 2 * D * (3*D) * D := by gcongr
      _ = 6 * D^3 := by ring

theorem intervalPushRegularized_bounds {ε l x r : ℝ} (hε : ε ≠ 0)
    (hl : l ≤ x) (hr : x ≤ r) (hg : l < r) :
    0 ≤ intervalPushRegularized ε l x r ∧ intervalPushRegularized ε l x r ≤ (r-l)/4 := by
  rw [intervalPushRegularized_eq_mul]
  have h := intervalPushPotential_bounds hl hr hg
  exact ⟨mul_nonneg h.1 (intervalPushWeight_nonneg _ _),
    (mul_le_of_le_one_right h.1 (intervalPushWeight_le_one hε)).trans h.2⟩

theorem hasDerivAt_intervalPushRegularized_position (ε l x r : ℝ) :
    HasDerivAt (fun u => intervalPushRegularized ε l u r)
      (((l+r-2*x)/(r-l)) * intervalPushWeight ε (r-l)) x := by
  simp_rw [intervalPushRegularized_eq_mul]
  exact (hasDerivAt_intervalPushPotential_position l x r).mul_const _

theorem intervalPushRegularized_wall_contacts (ε l r : ℝ) (hg : l < r) :
    deriv (fun u => intervalPushRegularized ε l u r) l = intervalPushWeight ε (r-l) ∧
    deriv (fun u => intervalPushRegularized ε l u r) r = -intervalPushWeight ε (r-l) := by
  have hne := (sub_pos.mpr hg).ne'
  constructor
  · rw [(hasDerivAt_intervalPushRegularized_position ε l l r).deriv,
      show l+r-2*l = r-l by ring, div_self hne, one_mul]
  · rw [(hasDerivAt_intervalPushRegularized_position ε l r r).deriv,
      show l+r-2*r = -(r-l) by ring, neg_div, div_self hne, neg_one_mul]

end InterlacingDiffusions.Reflection
