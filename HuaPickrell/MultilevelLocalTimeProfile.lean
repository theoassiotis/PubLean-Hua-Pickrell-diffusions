module

public import HuaPickrell.MultilevelContactOccupation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth tests whose curvatures squeeze the literal right occupation window.
The transition strip has width ε², and both tests have limiting unit mass
on the nonnegative half-line. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace HuaPickrell.ContactLocalTime

/-- Width of the literal one-sided occupation window. -/
def width (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem width_pos (n : ℕ) : 0 < width n := by
  unfold width
  positivity

theorem width_le_one (n : ℕ) : width n ≤ 1 := by
  unfold width
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem width_tendsto : Tendsto width atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The two continuous cutoffs end respectively at ε and ε + ε². -/
def edge (upper : Bool) (n : ℕ) : ℝ :=
  width n + if upper then width n ^ 2 else 0

theorem edge_nonneg (upper : Bool) (n : ℕ) : 0 ≤ edge upper n := by
  unfold edge
  cases upper <;> simp [le_of_lt (width_pos n), add_nonneg]

theorem edge_le (upper : Bool) (n : ℕ) : edge upper n ≤ 2 * width n := by
  have h := mul_le_mul_of_nonneg_left (width_le_one n) (width_pos n).le
  rw [← sq, mul_one] at h
  cases upper <;> simp [edge] <;> linarith only [h, (width_pos n).le]

theorem edge_tendsto (upper : Bool) : Tendsto (edge upper) atTop (𝓝 0) :=
  squeeze_zero (edge_nonneg upper) (edge_le upper) (by simpa using width_tendsto.const_mul 2)

/-- Even continuous curvature before the normalization by ε. -/
def profile (upper : Bool) (n : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 ((edge upper n - |x|) / width n ^ 2))

theorem continuous_profile (upper : Bool) (n : ℕ) : Continuous (profile upper n) :=
  continuous_const.min (continuous_const.max
    ((continuous_const.sub continuous_abs).div_const _))

theorem profile_nonneg (upper : Bool) (n : ℕ) (x : ℝ) : 0 ≤ profile upper n x :=
  le_min zero_le_one (le_max_left _ _)

theorem profile_le_one (upper : Bool) (n : ℕ) (x : ℝ) : profile upper n x ≤ 1 :=
  min_le_left _ _

theorem profile_eq_zero (upper : Bool) (n : ℕ) {x : ℝ} (hx : edge upper n ≤ |x|) :
    profile upper n x = 0 := by
  rw [profile, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)),
    min_eq_right zero_le_one]

theorem profile_eq_one (upper : Bool) (n : ℕ) {x : ℝ}
    (hx : |x| ≤ edge upper n - width n ^ 2) : profile upper n x = 1 := by
  have h : 1 ≤ (edge upper n - |x|) / width n ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos (width_pos n))).mpr (by linarith only [hx])
  exact min_eq_left (h.trans (le_max_right _ _))

theorem profile_window_sandwich (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    profile false n x ≤ (if 0 ≤ x ∧ x < width n then 1 else 0) ∧
    (if 0 ≤ x ∧ x < width n then 1 else 0) ≤ profile true n x := by
  by_cases ht : x < width n
  · rw [ite_eq_left ⟨hx, ht⟩, profile_eq_one true n]
    · exact ⟨profile_le_one false n x, le_rfl⟩
    · simpa [edge, abs_of_nonneg hx] using ht.le
  · rw [ite_eq_right (fun h => ht h.2), profile_eq_zero false n]
    · exact ⟨le_rfl, profile_nonneg true n x⟩
    · simpa [edge, abs_of_nonneg hx] using le_of_not_gt ht

/-- Right primitive of the normalized profile. It is uniformly bounded on
both sides of zero and vanishes beyond the occupied window. -/
def slope (upper : Bool) (n : ℕ) (x : ℝ) : ℝ :=
  (∫ y in x..edge upper n, profile upper n y) / width n

/-- The C² test whose curvature is the negative of the normalized profile. -/
def test (upper : Bool) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, slope upper n y

theorem hasDerivAt_slope (upper : Bool) (n : ℕ) (x : ℝ) :
    HasDerivAt (slope upper n) (-(profile upper n x / width n)) x := by
  have hc := continuous_profile upper n
  have hd := (intervalIntegral.integral_hasDerivAt_left
    (hc.intervalIntegrable x (edge upper n)) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt).div_const (width n)
  unfold slope
  simpa only [neg_div] using hd

theorem continuous_slope (upper : Bool) (n : ℕ) : Continuous (slope upper n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_slope upper n x).continuousAt

theorem hasDerivAt_test (upper : Bool) (n : ℕ) (x : ℝ) :
    HasDerivAt (test upper n) (slope upper n x) x :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_slope upper n).intervalIntegrable 0 x)
    (continuous_slope upper n).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_slope upper n).continuousAt

theorem contDiff_test (upper : Bool) (n : ℕ) : ContDiff ℝ 2 (test upper n) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_test upper n x).differentiableAt, by simp, ?_⟩
  rw [show deriv (test upper n) = slope upper n from funext fun x => (hasDerivAt_test upper n x).deriv,
    contDiff_one_iff_deriv]
  exact ⟨fun x => (hasDerivAt_slope upper n x).differentiableAt,
    (continuous_profile upper n).div_const (width n) |>.neg |> fun h => by
      rwa [show deriv (slope upper n) = fun x => -(profile upper n x / width n) from
        funext fun x => (hasDerivAt_slope upper n x).deriv]⟩

private theorem profile_integral_nonneg_le (upper : Bool) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ (∫ y in a..b, profile upper n y) ∧
    (∫ y in a..b, profile upper n y) ≤ b - a := by
  have hf : IntervalIntegrable (profile upper n) volume a b :=
    (continuous_profile upper n).intervalIntegrable a b
  refine ⟨intervalIntegral.integral_nonneg hab (fun y _ => profile_nonneg upper n y), ?_⟩
  calc
    _ ≤ ∫ y in a..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab hf intervalIntegrable_const (fun y _ => profile_le_one upper n y)
    _ = b - a := by simp

private theorem profile_integral_eq_zero_right (upper : Bool) (n : ℕ) {x : ℝ}
    (hx : edge upper n ≤ x) : (∫ y in edge upper n..x, profile upper n y) = 0 := by
  rw [intervalIntegral.integral_of_le hx]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  exact profile_eq_zero upper n ((le_of_lt hy.1).trans (le_abs_self y))

private theorem profile_integral_eq_zero_left (upper : Bool) (n : ℕ) {x : ℝ}
    (hx : x ≤ -edge upper n) : (∫ y in x.. -edge upper n, profile upper n y) = 0 := by
  rw [intervalIntegral.integral_of_le hx]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  exact profile_eq_zero upper n ((le_neg_of_le_neg hy.2).trans (neg_le_abs y))

theorem slope_eq_zero (upper : Bool) (n : ℕ) {x : ℝ} (hx : edge upper n ≤ x) :
    slope upper n x = 0 := by
  rw [slope, intervalIntegral.integral_symm, profile_integral_eq_zero_right upper n hx, neg_zero, zero_div]

theorem slope_nonneg_le_four (upper : Bool) (n : ℕ) (x : ℝ) :
    0 ≤ slope upper n x ∧ slope upper n x ≤ 4 := by
  by_cases hright : edge upper n ≤ x
  · rw [slope_eq_zero upper n hright]
    norm_num
  have hr := le_of_not_ge hright
  let a := max x (-edge upper n)
  have ha : a ≤ edge upper n := max_le hr (by linarith [edge_nonneg upper n])
  have he : (∫ y in x..edge upper n, profile upper n y) = ∫ y in a..edge upper n, profile upper n y := by
    by_cases hx : x ≤ -edge upper n
    · dsimp [a]
      rw [max_eq_right hx, ← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_profile upper n).intervalIntegrable x (-edge upper n))
        ((continuous_profile upper n).intervalIntegrable (-edge upper n) (edge upper n)),
        profile_integral_eq_zero_left upper n hx, zero_add]
    · simp [a, max_eq_left (le_of_not_ge hx)]
  rw [slope, he]
  have hp := profile_integral_nonneg_le upper n ha
  have hb : -edge upper n ≤ a := le_max_right _ _
  exact ⟨div_nonneg hp.1 (width_pos n).le, (div_le_iff₀ (width_pos n)).mpr
    (by linarith only [hp.2, hb, edge_le upper n])⟩

theorem slope_tendsto_zero (upper : Bool) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => slope upper n x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(edge_tendsto upper).eventually (eventually_lt_nhds hx)] with n hn
  exact (slope_eq_zero upper n hn.le).symm

private theorem profile_integral_plateau (upper : Bool) (n : ℕ) {b : ℝ}
    (hb₀ : 0 ≤ b) (hb : b ≤ edge upper n - width n ^ 2) :
    b ≤ (∫ y in (0 : ℝ)..edge upper n, profile upper n y) := by
  have hc := continuous_profile upper n
  have he : b ≤ edge upper n := by linarith only [hb, sq_nonneg (width n)]
  have hEq : (∫ y in (0 : ℝ)..b, profile upper n y) = b := by
    rw [intervalIntegral.integral_of_le hb₀]
    calc
      _ = ∫ y in Ioc (0 : ℝ) b, (1 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro y hy
        exact profile_eq_one upper n (by rw [abs_of_nonneg hy.1.le]; exact hy.2.trans hb)
      _ = b := by simpa using hb₀
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b)
    (hc.intervalIntegrable b (edge upper n)), hEq]
  exact le_add_of_nonneg_right (profile_integral_nonneg_le upper n he).1

theorem slope_zero_tendsto_one (upper : Bool) :
    Tendsto (fun n => slope upper n 0) atTop (𝓝 1) := by
  have hb (n : ℕ) : width n ^ 2 ≤ width n := by
    nlinarith only [mul_le_mul_of_nonneg_left (width_le_one n) (width_pos n).le]
  have hlo (n : ℕ) : 1 - width n ≤ slope upper n 0 := by
    apply (le_div_iff₀ (width_pos n)).mpr
    have hh := profile_integral_plateau upper n (sub_nonneg.mpr (hb n))
      (sub_le_sub_right (by cases upper <;> simp [edge, sq_nonneg]) (width n ^ 2))
    nlinarith only [hh]
  have hhi (n : ℕ) : slope upper n 0 ≤ 1 + width n := by
    apply (div_le_iff₀ (width_pos n)).mpr
    have hp := (profile_integral_nonneg_le upper n (edge_nonneg upper n)).2
    have he : edge upper n ≤ width n + width n ^ 2 := by
      cases upper <;> simp [edge, sq_nonneg]
    nlinarith only [hp, he]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub width_tendsto)
    (by simpa using tendsto_const_nhds.add width_tendsto) hlo hhi

theorem test_nonneg_le (upper : Bool) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ test upper n x ∧ test upper n x ≤ 4 * edge upper n := by
  have hc := continuous_slope upper n
  have ht (y : ℝ) (hy : 0 ≤ y) (hle : y ≤ edge upper n) :
      (∫ z in (0 : ℝ)..y, slope upper n z) ≤ 4 * edge upper n := by
    calc
      _ ≤ ∫ z in (0 : ℝ)..y, (4 : ℝ) :=
        intervalIntegral.integral_mono_on hy (hc.intervalIntegrable 0 y) intervalIntegrable_const
          (fun z _ => (slope_nonneg_le_four upper n z).2)
      _ = 4 * y := by simp [mul_comm]
      _ ≤ _ := by gcongr
  refine ⟨intervalIntegral.integral_nonneg hx (fun z _ => (slope_nonneg_le_four upper n z).1), ?_⟩
  by_cases h : x ≤ edge upper n
  · exact ht x hx h
  rw [test, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (edge upper n))
    (hc.intervalIntegrable (edge upper n) x), intervalIntegral.integral_of_le (le_of_not_ge h)]
  rw [setIntegral_eq_zero_of_forall_eq_zero (fun z hz => slope_eq_zero upper n hz.1.le), add_zero]
  exact ht _ (edge_nonneg upper n) le_rfl

end HuaPickrell.ContactLocalTime
