module

public import InterlacingDiffusions.Reflection.IntervalPushRegularized
public import InterlacingDiffusions.Reflection.IntervalPushRegularizedDerivatives
public import InterlacingDiffusions.Stochastic.BrownianBlockIto
import Mathlib.Tactic

/-! The actual augmented vector test for the regularized interval potential.
The time coordinate is absent; all spatial derivatives are identified with
ordinary scalar derivatives in the literal lower/position/upper variables.
This module makes no stochastic or time-zero regulator assertion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection
namespace InterlacingDiffusions.Stochastic

def intervalPushItoTest (ε : ℝ) (v : (Unit ⊕ Fin 3) → ℝ) : ℝ :=
  intervalPushRegularized ε (v (.inr 0)) (v (.inr 1)) (v (.inr 2))

/-- Genuine global C² regularity, including across collapsed intervals. -/
theorem contDiff_intervalPushItoTest {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ 2 (intervalPushItoTest ε) := by
  have hproj : ContDiff ℝ 2 (fun v : (Unit ⊕ Fin 3) → ℝ =>
      (v (.inr 0),v (.inr 1),v (.inr 2))) :=
    (contDiff_apply ℝ (fun _ => ℝ) (Sum.inr (0 : Fin 3))).prodMk
      ((contDiff_apply ℝ (fun _ => ℝ) (Sum.inr (1 : Fin 3))).prodMk
        (contDiff_apply ℝ (fun _ => ℝ) (Sum.inr (2 : Fin 3))))
  exact (contDiff_intervalPushRegularized hε 2).comp hproj

lemma intervalPushItoTest_update_time (ε : ℝ) (v : (Unit ⊕ Fin 3) → ℝ) (u : ℝ) :
    intervalPushItoTest ε (Function.update v (.inl ()) u) = intervalPushItoTest ε v := by
  simp [intervalPushItoTest]

lemma intervalPushItoTest_update_lower (ε : ℝ) (v : (Unit ⊕ Fin 3) → ℝ) (u : ℝ) :
    intervalPushItoTest ε (Function.update v (.inr 0) u) =
      intervalPushRegularized ε u (v (.inr 1)) (v (.inr 2)) := by
  simp [intervalPushItoTest]

lemma intervalPushItoTest_update_position (ε : ℝ) (v : (Unit ⊕ Fin 3) → ℝ) (u : ℝ) :
    intervalPushItoTest ε (Function.update v (.inr 1) u) =
      intervalPushRegularized ε (v (.inr 0)) u (v (.inr 2)) := by
  simp [intervalPushItoTest]

lemma intervalPushItoTest_update_upper (ε : ℝ) (v : (Unit ⊕ Fin 3) → ℝ) (u : ℝ) :
    intervalPushItoTest ε (Function.update v (.inr 2) u) =
      intervalPushRegularized ε (v (.inr 0)) (v (.inr 1)) u := by
  simp [intervalPushItoTest]

theorem intervalPushItoTest_partial_time {ε : ℝ} (hε : ε ≠ 0) (v : (Unit ⊕ Fin 3) → ℝ) :
    vectorPartial (intervalPushItoTest ε) (.inl ()) v = 0 := by
  rw [vectorPartial_eq_deriv_update _ ((contDiff_intervalPushItoTest hε).differentiable (by norm_num))]
  simp only [intervalPushItoTest_update_time,deriv_const]

theorem intervalPushItoTest_partial_lower {ε : ℝ} (hε : ε ≠ 0) (v : (Unit ⊕ Fin 3) → ℝ) :
    vectorPartial (intervalPushItoTest ε) (.inr 0) v =
      deriv (fun u => intervalPushRegularized ε u (v (.inr 1)) (v (.inr 2))) (v (.inr 0)) := by
  rw [vectorPartial_eq_deriv_update _ ((contDiff_intervalPushItoTest hε).differentiable (by norm_num))]
  simp only [intervalPushItoTest_update_lower]

theorem intervalPushItoTest_partial_position {ε : ℝ} (hε : ε ≠ 0) (v : (Unit ⊕ Fin 3) → ℝ) :
    vectorPartial (intervalPushItoTest ε) (.inr 1) v =
      deriv (fun u => intervalPushRegularized ε (v (.inr 0)) u (v (.inr 2))) (v (.inr 1)) := by
  rw [vectorPartial_eq_deriv_update _ ((contDiff_intervalPushItoTest hε).differentiable (by norm_num))]
  simp only [intervalPushItoTest_update_position]

theorem intervalPushItoTest_partial_upper {ε : ℝ} (hε : ε ≠ 0) (v : (Unit ⊕ Fin 3) → ℝ) :
    vectorPartial (intervalPushItoTest ε) (.inr 2) v =
      deriv (fun u => intervalPushRegularized ε (v (.inr 0)) (v (.inr 1)) u) (v (.inr 2)) := by
  rw [vectorPartial_eq_deriv_update _ ((contDiff_intervalPushItoTest hε).differentiable (by norm_num))]
  simp only [intervalPushItoTest_update_upper]

theorem intervalPushItoTest_second_lower {ε : ℝ} (hε : ε ≠ 0) (v : (Unit ⊕ Fin 3) → ℝ) :
    vectorSecondPartial (intervalPushItoTest ε) (.inr 0) (.inr 0) v =
      deriv (deriv (fun u => intervalPushRegularized ε u (v (.inr 1)) (v (.inr 2)))) (v (.inr 0)) := by
  rw [vectorSecondPartial_diag_eq_deriv_deriv_update _ (contDiff_intervalPushItoTest hε)]
  simp only [intervalPushItoTest_update_lower]

theorem intervalPushItoTest_second_position {ε : ℝ} (hε : ε ≠ 0) (v : (Unit ⊕ Fin 3) → ℝ) :
    vectorSecondPartial (intervalPushItoTest ε) (.inr 1) (.inr 1) v =
      deriv (deriv (fun u => intervalPushRegularized ε (v (.inr 0)) u (v (.inr 2)))) (v (.inr 1)) := by
  rw [vectorSecondPartial_diag_eq_deriv_deriv_update _ (contDiff_intervalPushItoTest hε)]
  simp only [intervalPushItoTest_update_position]

theorem intervalPushItoTest_second_upper {ε : ℝ} (hε : ε ≠ 0) (v : (Unit ⊕ Fin 3) → ℝ) :
    vectorSecondPartial (intervalPushItoTest ε) (.inr 2) (.inr 2) v =
      deriv (deriv (fun u => intervalPushRegularized ε (v (.inr 0)) (v (.inr 1)) u)) (v (.inr 2)) := by
  rw [vectorSecondPartial_diag_eq_deriv_deriv_update _ (contDiff_intervalPushItoTest hε)]
  simp only [intervalPushItoTest_update_upper]

/-- Uniform derivative bounds on the actual ordered interval. The middle
coordinate retains the sharper unit bound of the scalar calculation. -/
theorem intervalPushItoTest_partial_abs_bounds {ε : ℝ} (hε : ε ≠ 0)
    (v : (Unit ⊕ Fin 3) → ℝ) (hl : v (.inr 0) ≤ v (.inr 1))
    (hr : v (.inr 1) ≤ v (.inr 2)) (hg : v (.inr 0) < v (.inr 2)) :
    |vectorPartial (intervalPushItoTest ε) (.inr 0) v| ≤ 2 ∧
    |vectorPartial (intervalPushItoTest ε) (.inr 1) v| ≤ 1 ∧
    |vectorPartial (intervalPushItoTest ε) (.inr 2) v| ≤ 2 := by
  rw [intervalPushItoTest_partial_lower hε,intervalPushItoTest_partial_position hε,intervalPushItoTest_partial_upper hε]
  exact deriv_intervalPushRegularized_abs_bounds hε hl hr hg

theorem intervalPushItoTest_partial_abs_le_two {ε : ℝ} (hε : ε ≠ 0)
    (v : (Unit ⊕ Fin 3) → ℝ) (hl : v (.inr 0) ≤ v (.inr 1))
    (hr : v (.inr 1) ≤ v (.inr 2)) (hg : v (.inr 0) < v (.inr 2)) (i : Unit ⊕ Fin 3) :
    |vectorPartial (intervalPushItoTest ε) i v| ≤ 2 := by
  have hh := intervalPushItoTest_partial_abs_bounds hε v hl hr hg
  cases i with
  | inl u => cases u; rw [intervalPushItoTest_partial_time hε]; norm_num
  | inr i =>
    fin_cases i
    · exact hh.1
    · exact hh.2.1.trans (by norm_num)
    · exact hh.2.2

theorem intervalPushItoTest_diagonal_abs_bounds {ε : ℝ} (hε : ε ≠ 0)
    (v : (Unit ⊕ Fin 3) → ℝ) (hl : v (.inr 0) ≤ v (.inr 1))
    (hr : v (.inr 1) ≤ v (.inr 2)) (hg : v (.inr 0) < v (.inr 2)) :
    |vectorSecondPartial (intervalPushItoTest ε) (.inr 0) (.inr 0) v| ≤ 8/(v (.inr 2)-v (.inr 0)) ∧
    |vectorSecondPartial (intervalPushItoTest ε) (.inr 1) (.inr 1) v| ≤ 2/(v (.inr 2)-v (.inr 0)) ∧
    |vectorSecondPartial (intervalPushItoTest ε) (.inr 2) (.inr 2) v| ≤ 8/(v (.inr 2)-v (.inr 0)) := by
  rw [intervalPushItoTest_second_lower hε,intervalPushItoTest_second_position hε,intervalPushItoTest_second_upper hε]
  exact deriv2_intervalPushRegularized_abs_bounds hε hl hr hg

/-- The literal independent unit-Brownian generator is the scalar half
Laplacian in lower/position/upper coordinates. -/
theorem intervalPushItoTest_halfLaplacian_eq {ε : ℝ} (hε : ε ≠ 0) (v : (Unit ⊕ Fin 3) → ℝ) :
    (∑ i : Fin 3, vectorSecondPartial (intervalPushItoTest ε) (.inr i) (.inr i) v)/2 =
      (deriv (deriv (fun u => intervalPushRegularized ε u (v (.inr 1)) (v (.inr 2)))) (v (.inr 0)) +
        deriv (deriv (fun u => intervalPushRegularized ε (v (.inr 0)) u (v (.inr 2)))) (v (.inr 1)) +
        deriv (deriv (fun u => intervalPushRegularized ε (v (.inr 0)) (v (.inr 1)) u)) (v (.inr 2)))/2 := by
  rw [Fin.sum_univ_three,intervalPushItoTest_second_lower hε,intervalPushItoTest_second_position hε,
    intervalPushItoTest_second_upper hε]

/-- Actual analytic generator bound, uniform in every nonzero regularizer. -/
theorem intervalPushItoTest_halfLaplacian_abs_le {ε : ℝ} (hε : ε ≠ 0)
    (v : (Unit ⊕ Fin 3) → ℝ) (hl : v (.inr 0) ≤ v (.inr 1))
    (hr : v (.inr 1) ≤ v (.inr 2)) (hg : v (.inr 0) < v (.inr 2)) :
    |(∑ i : Fin 3, vectorSecondPartial (intervalPushItoTest ε) (.inr i) (.inr i) v)/2| ≤
      9/(v (.inr 2)-v (.inr 0)) := by
  rw [intervalPushItoTest_halfLaplacian_eq hε]
  exact intervalPushRegularized_laplacian_abs_bound hε hl hr hg

theorem intervalPushItoTest_spatial_partial_abs_le_two {ε : ℝ} (hε : ε ≠ 0)
    (v : (Unit ⊕ Fin 3) → ℝ) (hl : v (.inr 0) ≤ v (.inr 1))
    (hr : v (.inr 1) ≤ v (.inr 2)) (hg : v (.inr 0) < v (.inr 2)) (i : Fin 3) :
    |vectorPartial (intervalPushItoTest ε) (.inr i) v| ≤ 2 :=
  intervalPushItoTest_partial_abs_le_two hε v hl hr hg (.inr i)

theorem intervalPushItoTest_bounds {ε : ℝ} (hε : ε ≠ 0)
    (v : (Unit ⊕ Fin 3) → ℝ) (hl : v (.inr 0) ≤ v (.inr 1))
    (hr : v (.inr 1) ≤ v (.inr 2)) (hg : v (.inr 0) < v (.inr 2)) :
    0 ≤ intervalPushItoTest ε v ∧ intervalPushItoTest ε v ≤ (v (.inr 2)-v (.inr 0))/4 :=
  intervalPushRegularized_bounds hε hl hr hg

theorem intervalPushItoTest_position_contact_lower {ε : ℝ} (hε : ε ≠ 0)
    (v : (Unit ⊕ Fin 3) → ℝ) (hg : v (.inr 0) < v (.inr 2))
    (hc : v (.inr 1) = v (.inr 0)) :
    vectorPartial (intervalPushItoTest ε) (.inr 1) v = intervalPushWeight ε (v (.inr 2)-v (.inr 0)) := by
  rw [intervalPushItoTest_partial_position hε,hc]
  exact (intervalPushRegularized_wall_contacts ε (v (.inr 0)) (v (.inr 2)) hg).1

theorem intervalPushItoTest_position_contact_upper {ε : ℝ} (hε : ε ≠ 0)
    (v : (Unit ⊕ Fin 3) → ℝ) (hg : v (.inr 0) < v (.inr 2))
    (hc : v (.inr 1) = v (.inr 2)) :
    vectorPartial (intervalPushItoTest ε) (.inr 1) v = -intervalPushWeight ε (v (.inr 2)-v (.inr 0)) := by
  rw [intervalPushItoTest_partial_position hε,hc]
  exact (intervalPushRegularized_wall_contacts ε (v (.inr 0)) (v (.inr 2)) hg).2

end InterlacingDiffusions.Stochastic
