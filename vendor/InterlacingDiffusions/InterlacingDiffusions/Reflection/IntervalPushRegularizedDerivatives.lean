module

public import InterlacingDiffusions.Reflection.IntervalPushRegularized

/-! Uniform first and diagonal second derivative estimates for the
globally smooth regularized interval test used to count both pushes. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

open Filter
open scoped Topology

namespace InterlacingDiffusions.Reflection

theorem hasDerivAt_intervalPushRegularized_lower {ε l x r : ℝ}
    (hε : ε ≠ 0) (hg : l < r) :
    HasDerivAt (fun u => intervalPushRegularized ε u x r)
      (deriv (fun u => intervalPushPotential u x r) l * intervalPushWeight ε (r-l) -
        intervalPushPotential l x r * deriv (intervalPushWeight ε) (r-l)) l := by
  have hF := (hasDerivAt_intervalPushPotential_lower (x := x) hg).differentiableAt.hasDerivAt
  have hQ := ((hasDerivAt_intervalPushWeight hε (r-l)).differentiableAt.hasDerivAt).comp l
    ((hasDerivAt_const l r).sub (hasDerivAt_id l))
  simp_rw [intervalPushRegularized_eq_mul]
  convert hF.mul hQ using 1 <;> (try funext u) <;>
    (try simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Function.comp_def,id_eq]) <;> ring

theorem hasDerivAt_intervalPushRegularized_upper {ε l x r : ℝ}
    (hε : ε ≠ 0) (hg : l < r) :
    HasDerivAt (fun u => intervalPushRegularized ε l x u)
      (deriv (fun u => intervalPushPotential l x u) r * intervalPushWeight ε (r-l) +
        intervalPushPotential l x r * deriv (intervalPushWeight ε) (r-l)) r := by
  have hF := (hasDerivAt_intervalPushPotential_upper (x := x) hg).differentiableAt.hasDerivAt
  have hQ := ((hasDerivAt_intervalPushWeight hε (r-l)).differentiableAt.hasDerivAt).comp r
    ((hasDerivAt_id r).sub_const l)
  simp_rw [intervalPushRegularized_eq_mul]
  convert hF.mul hQ using 1 <;> (try funext u) <;>
    (try simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Function.comp_def,id_eq]) <;> ring

theorem hasDerivAt_intervalPushRegularized_lower_deriv {ε l x r : ℝ}
    (hε : ε ≠ 0) (hg : l < r) :
    HasDerivAt (deriv (fun u => intervalPushRegularized ε u x r))
      (deriv (deriv (fun u => intervalPushPotential u x r)) l * intervalPushWeight ε (r-l) -
        2 * deriv (fun u => intervalPushPotential u x r) l * deriv (intervalPushWeight ε) (r-l) +
        intervalPushPotential l x r * deriv (deriv (intervalPushWeight ε)) (r-l)) l := by
  have hF := (hasDerivAt_intervalPushPotential_lower (x := x) hg).differentiableAt.hasDerivAt
  have hF' := (hasDerivAt_intervalPushPotential_lower_deriv (x := x) hg).differentiableAt.hasDerivAt
  have hQ := ((hasDerivAt_intervalPushWeight hε (r-l)).differentiableAt.hasDerivAt).comp l
    ((hasDerivAt_const l r).sub (hasDerivAt_id l))
  have hQ' := ((hasDerivAt_intervalPushWeight_deriv hε (r-l)).differentiableAt.hasDerivAt).comp l
    ((hasDerivAt_const l r).sub (hasDerivAt_id l))
  have h := (hF'.mul hQ).sub (hF.mul hQ')
  have hd : HasDerivAt (fun u =>
      deriv (fun v => intervalPushPotential v x r) u * intervalPushWeight ε (r-u) -
        intervalPushPotential u x r * deriv (intervalPushWeight ε) (r-u))
      (deriv (deriv (fun u => intervalPushPotential u x r)) l * intervalPushWeight ε (r-l) -
        2 * deriv (fun u => intervalPushPotential u x r) l * deriv (intervalPushWeight ε) (r-l) +
        intervalPushPotential l x r * deriv (deriv (intervalPushWeight ε)) (r-l)) l := by
    convert h using 1 <;> (try funext u) <;>
    (try simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Function.comp_def,id_eq]) <;> ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_id.continuousAt (x := l)).eventually_lt continuousAt_const hg]
    with u hu
  exact (hasDerivAt_intervalPushRegularized_lower (x := x) hε hu).deriv

theorem hasDerivAt_intervalPushRegularized_upper_deriv {ε l x r : ℝ}
    (hε : ε ≠ 0) (hg : l < r) :
    HasDerivAt (deriv (fun u => intervalPushRegularized ε l x u))
      (deriv (deriv (fun u => intervalPushPotential l x u)) r * intervalPushWeight ε (r-l) +
        2 * deriv (fun u => intervalPushPotential l x u) r * deriv (intervalPushWeight ε) (r-l) +
        intervalPushPotential l x r * deriv (deriv (intervalPushWeight ε)) (r-l)) r := by
  have hF := (hasDerivAt_intervalPushPotential_upper (x := x) hg).differentiableAt.hasDerivAt
  have hF' := (hasDerivAt_intervalPushPotential_upper_deriv (x := x) hg).differentiableAt.hasDerivAt
  have hQ := ((hasDerivAt_intervalPushWeight hε (r-l)).differentiableAt.hasDerivAt).comp r
    ((hasDerivAt_id r).sub_const l)
  have hQ' := ((hasDerivAt_intervalPushWeight_deriv hε (r-l)).differentiableAt.hasDerivAt).comp r
    ((hasDerivAt_id r).sub_const l)
  have h := (hF'.mul hQ).add (hF.mul hQ')
  have hd : HasDerivAt (fun u =>
      deriv (fun v => intervalPushPotential l x v) u * intervalPushWeight ε (u-l) +
        intervalPushPotential l x u * deriv (intervalPushWeight ε) (u-l))
      (deriv (deriv (fun u => intervalPushPotential l x u)) r * intervalPushWeight ε (r-l) +
        2 * deriv (fun u => intervalPushPotential l x u) r * deriv (intervalPushWeight ε) (r-l) +
        intervalPushPotential l x r * deriv (deriv (intervalPushWeight ε)) (r-l)) r := by
    convert h using 1 <;> (try funext u) <;>
    (try simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Function.comp_def,id_eq]) <;> ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_const.eventually_lt (continuous_id.continuousAt (x := r)) hg]
    with u hu
  exact (hasDerivAt_intervalPushRegularized_upper (x := x) hε hu).deriv

theorem hasDerivAt_intervalPushRegularized_position_deriv (ε l x r : ℝ) :
    HasDerivAt (deriv (fun u => intervalPushRegularized ε l u r))
      ((-2/(r-l)) * intervalPushWeight ε (r-l)) x := by
  have he : deriv (fun u => intervalPushRegularized ε l u r) =
      fun u => deriv (fun v => intervalPushPotential l v r) u * intervalPushWeight ε (r-l) := by
    funext u
    rw [(hasDerivAt_intervalPushRegularized_position ε l u r).deriv,
      (hasDerivAt_intervalPushPotential_position l u r).deriv]
  rw [he]
  exact (hasDerivAt_intervalPushPotential_position_deriv l x r).mul_const _

/-- Each unregularized diagonal second derivative costs at most twice
the inverse gap. -/
theorem intervalPushPotential_diagonal_second_abs_bounds {l x r : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hg : l < r) :
    |deriv (deriv (fun u => intervalPushPotential u x r)) l| ≤ 2/(r-l) ∧
    |deriv (deriv (fun u => intervalPushPotential l u r)) x| ≤ 2/(r-l) ∧
    |deriv (deriv (fun u => intervalPushPotential l x u)) r| ≤ 2/(r-l) := by
  have hp := sub_pos.mpr hg
  have hL : (r-x)^2 ≤ (r-l)^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hr),abs_of_pos hp]; linarith)
  have hR : (x-l)^2 ≤ (r-l)^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_pos hp]; linarith)
  rw [(hasDerivAt_intervalPushPotential_lower_deriv (x := x) hg).deriv,
    (hasDerivAt_intervalPushPotential_position_deriv l x r).deriv,
    (hasDerivAt_intervalPushPotential_upper_deriv (x := x) hg).deriv]
  simp only [abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (sq_nonneg (r-x)),abs_of_nonneg (sq_nonneg (x-l)),
    abs_of_pos hp,abs_of_pos (pow_pos hp 3)]
  have hLg := mul_le_mul_of_nonneg_right hL hp.le
  have hRg := mul_le_mul_of_nonneg_right hR hp.le
  refine ⟨?_,le_rfl,?_⟩ <;>
    rw [div_le_div_iff₀ (pow_pos hp 3) hp] <;> nlinarith only [hLg,hRg]

private theorem product_first_abs_bound {F A q q₁ g : ℝ}
    (hg : 0 < g) (hF₀ : 0 ≤ F) (hF : F ≤ g/4) (hA : |A| ≤ 1)
    (hq₀ : 0 ≤ q) (hq : q ≤ 1) (hq₁ : |q₁| ≤ 2/g) :
    |A*q+F*q₁| ≤ 2 := by
  have hAq : |A*q| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hq₀]
    exact (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans (by simpa using hA)
  have hFq : |F*q₁| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hF₀]
    calc
      F*|q₁| ≤ (g/4)*(2/g) := mul_le_mul hF hq₁ (abs_nonneg _) (by positivity)
      _ = (1/2 : ℝ) := by field_simp [hg.ne'] <;> ring
      _ ≤ 1 := by norm_num
  exact (abs_add_le _ _).trans (by linarith)

private theorem product_second_abs_bound {F A B q q₁ q₂ g : ℝ}
    (hg : 0 < g) (hF₀ : 0 ≤ F) (hF : F ≤ g/4)
    (hA : |A| ≤ 2/g) (hB : |B| ≤ 1)
    (hq₀ : 0 ≤ q) (hq : q ≤ 1) (hq₁ : |q₁| ≤ 2/g) (hq₂ : |q₂| ≤ 6/g^2) :
    |A*q+2*B*q₁+F*q₂| ≤ 8/g := by
  have hAq : |A*q| ≤ 2/g := by
    rw [abs_mul,abs_of_nonneg hq₀]
    exact (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans (by simpa using hA)
  have hBq : |2*B*q₁| ≤ 4/g := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |B| * |q₁| ≤ 2*1*(2/g) := by gcongr
      _ = 4/g := by ring
  have hFq : |F*q₂| ≤ 2/g := by
    rw [abs_mul,abs_of_nonneg hF₀]
    calc
      F*|q₂| ≤ (g/4)*(6/g^2) := mul_le_mul hF hq₂ (abs_nonneg _) (by positivity)
      _ = (3/2 : ℝ)/g := by field_simp [hg.ne'] <;> ring
      _ ≤ 2/g := (div_le_div_iff₀ hg hg).mpr (by nlinarith)
  calc
    |A*q+2*B*q₁+F*q₂| ≤ |A*q|+|2*B*q₁|+|F*q₂| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2/g+4/g+2/g := by gcongr
    _ = 8/g := by ring

/-- The two wall derivatives are bounded by two; the constrained
coordinate derivative retains the sharper unit bound. -/
theorem deriv_intervalPushRegularized_abs_bounds {ε l x r : ℝ}
    (hε : ε ≠ 0) (hl : l ≤ x) (hr : x ≤ r) (hg : l < r) :
    |deriv (fun u => intervalPushRegularized ε u x r) l| ≤ 2 ∧
    |deriv (fun u => intervalPushRegularized ε l u r) x| ≤ 1 ∧
    |deriv (fun u => intervalPushRegularized ε l x u) r| ≤ 2 := by
  have hF := intervalPushPotential_bounds hl hr hg
  have hd := deriv_intervalPushPotential_abs_le_one hl hr hg
  have hq := intervalPushWeight_deriv_bounds hε (sub_pos.mpr hg)
  refine ⟨?_,?_,?_⟩
  · rw [(hasDerivAt_intervalPushRegularized_lower (x := x) hε hg).deriv]
    simpa only [abs_neg,mul_neg,sub_eq_add_neg] using
      product_first_abs_bound (q₁ := -deriv (intervalPushWeight ε) (r-l))
        (sub_pos.mpr hg) hF.1 hF.2 hd.2.1 (intervalPushWeight_nonneg _ _)
        (intervalPushWeight_le_one hε) (by simpa only [abs_neg] using hq.1)
  · rw [(hasDerivAt_intervalPushRegularized_position ε l x r).deriv,
      ← (hasDerivAt_intervalPushPotential_position l x r).deriv,abs_mul,
      abs_of_nonneg (intervalPushWeight_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left (intervalPushWeight_le_one hε) (abs_nonneg _)).trans
      (by simpa only [mul_one] using hd.1)
  · rw [(hasDerivAt_intervalPushRegularized_upper (x := x) hε hg).deriv]
    exact product_first_abs_bound (sub_pos.mpr hg) hF.1 hF.2 hd.2.2
      (intervalPushWeight_nonneg _ _) (intervalPushWeight_le_one hε) hq.1

/-- Each wall diagonal second derivative costs at most eight inverse
gaps; the position diagonal costs at most two inverse gaps. -/
theorem deriv2_intervalPushRegularized_abs_bounds {ε l x r : ℝ}
    (hε : ε ≠ 0) (hl : l ≤ x) (hr : x ≤ r) (hg : l < r) :
    |deriv (deriv (fun u => intervalPushRegularized ε u x r)) l| ≤ 8/(r-l) ∧
    |deriv (deriv (fun u => intervalPushRegularized ε l u r)) x| ≤ 2/(r-l) ∧
    |deriv (deriv (fun u => intervalPushRegularized ε l x u)) r| ≤ 8/(r-l) := by
  have hF := intervalPushPotential_bounds hl hr hg
  have hd := deriv_intervalPushPotential_abs_le_one hl hr hg
  have hd₂ := intervalPushPotential_diagonal_second_abs_bounds hl hr hg
  have hq := intervalPushWeight_deriv_bounds hε (sub_pos.mpr hg)
  refine ⟨?_,?_,?_⟩
  · rw [(hasDerivAt_intervalPushRegularized_lower_deriv (x := x) hε hg).deriv]
    have h := product_second_abs_bound
      (B := -deriv (fun u => intervalPushPotential u x r) l)
      (sub_pos.mpr hg) hF.1 hF.2 hd₂.1 (by simpa only [abs_neg] using hd.2.1)
      (intervalPushWeight_nonneg ε (r-l)) (intervalPushWeight_le_one hε) hq.1 hq.2
    simpa only [mul_neg,neg_mul,sub_eq_add_neg] using h
  · rw [(hasDerivAt_intervalPushRegularized_position_deriv ε l x r).deriv,abs_mul,
      abs_of_nonneg (intervalPushWeight_nonneg _ _),abs_div,abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_pos (sub_pos.mpr hg)]
    exact mul_le_of_le_one_right (by positivity) (intervalPushWeight_le_one hε)
  · rw [(hasDerivAt_intervalPushRegularized_upper_deriv (x := x) hε hg).deriv]
    exact product_second_abs_bound (sub_pos.mpr hg) hF.1 hF.2 hd₂.2.2 hd.2.2
      (intervalPushWeight_nonneg _ _) (intervalPushWeight_le_one hε) hq.1 hq.2

/-- The independent unit-Brownian generator of the regularized test has
absolute value bounded by nine inverse gaps, uniformly in the regularizer. -/
theorem intervalPushRegularized_laplacian_abs_bound {ε l x r : ℝ}
    (hε : ε ≠ 0) (hl : l ≤ x) (hr : x ≤ r) (hg : l < r) :
    |(deriv (deriv (fun u => intervalPushRegularized ε u x r)) l +
      deriv (deriv (fun u => intervalPushRegularized ε l u r)) x +
      deriv (deriv (fun u => intervalPushRegularized ε l x u)) r)/2| ≤ 9/(r-l) := by
  obtain ⟨hL,hX,hR⟩ := deriv2_intervalPushRegularized_abs_bounds hε hl hr hg
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    |deriv (deriv (fun u => intervalPushRegularized ε u x r)) l +
        deriv (deriv (fun u => intervalPushRegularized ε l u r)) x +
        deriv (deriv (fun u => intervalPushRegularized ε l x u)) r| ≤
      |deriv (deriv (fun u => intervalPushRegularized ε u x r)) l| +
        |deriv (deriv (fun u => intervalPushRegularized ε l u r)) x| +
        |deriv (deriv (fun u => intervalPushRegularized ε l x u)) r| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 8/(r-l)+2/(r-l)+8/(r-l) := by gcongr
    _ = 9/(r-l)*2 := by ring

end InterlacingDiffusions.Reflection
