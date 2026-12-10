module

public import InterlacingDiffusions.Reflection.IntervalPushRegularized
public import InterlacingDiffusions.Reflection.IntervalPushContactIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The regularized contact integrals converge to the two actual accumulated
pushes, keeping the two Stieltjes measures separate. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Each genuine contact contributes the same nonnegative weight. -/
theorem TwoWallSolution.intervalPushRegularized_contact {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (hsep : ∀ t, l t < r t) (ε : ℝ) (T : ℝ≥0) :
    let f (t : ℝ≥0) := deriv (fun x => intervalPushRegularized ε (l t) x (r t)) (S.path t)
    let q (t : ℝ≥0) := intervalPushWeight ε (r t - l t)
    (∫ t in Icc 0 T, f t ∂S.lowerPush.measure) -
      (∫ t in Icc 0 T, f t ∂S.upperPush.measure) =
      (∫ t in Icc 0 T, q t ∂S.lowerPush.measure) +
        (∫ t in Icc 0 T, q t ∂S.upperPush.measure) := by
  dsimp only
  have hL : (fun t => deriv (fun x => intervalPushRegularized ε (l t) x (r t)) (S.path t))
      =ᵐ[S.lowerPush.measure.restrict (Icc 0 T)]
        (fun t => intervalPushWeight ε (r t-l t)) := by
    filter_upwards [ae_restrict_of_ae S.ae_lower_contact] with t ht
    simp only [ht, (intervalPushRegularized_wall_contacts ε (l t) (r t) (hsep t)).1]
  have hU : (fun t => deriv (fun x => intervalPushRegularized ε (l t) x (r t)) (S.path t))
      =ᵐ[S.upperPush.measure.restrict (Icc 0 T)]
        (fun t => -intervalPushWeight ε (r t-l t)) := by
    filter_upwards [ae_restrict_of_ae S.ae_upper_contact] with t ht
    simp only [ht, (intervalPushRegularized_wall_contacts ε (l t) (r t) (hsep t)).2]
  rw [integral_congr_ae hL, integral_congr_ae hU, integral_neg, sub_neg_eq_add]

private theorem tendsto_intervalPushWeight {d : ℝ} (hd : 0 < d) :
    Tendsto (fun ε => intervalPushWeight ε d) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (fun ε : ℝ => intervalPushWeight ε d) 0 := by
    unfold intervalPushWeight
    refine continuousAt_const.div
      (continuousAt_const.add (continuous_id.continuousAt.pow 2)) ?_
    simp [pow_ne_zero _ hd.ne']
  simpa [intervalPushWeight, pow_ne_zero _ hd.ne'] using h.tendsto

private theorem tendsto_intervalPushWeight_regulator
    (l r : C(ℝ≥0, ℝ)) (hsep : ∀ t, l t < r t)
    (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (hk0 : k 0 = 0) (T : ℝ≥0)
    {ε : ℕ → ℝ} (hε : ∀ n, ε n ≠ 0) (h0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Icc 0 T, intervalPushWeight (ε n) (r t-l t) ∂k.measure)
      atTop (𝓝 (k T)) := by
  have hF : ∀ n, Measurable (fun t => intervalPushWeight (ε n) (r t-l t)) := by
    intro n
    unfold intervalPushWeight
    fun_prop
  have hkfin : IsFiniteMeasure (k.measure.restrict (Icc 0 T)) := by
    constructor
    rw [Measure.restrict_apply_univ, k.measure_Icc]
    exact ENNReal.ofReal_lt_top
  have h := tendsto_integral_of_dominated_convergence
    (μ := k.measure.restrict (Icc 0 T)) (f := fun _ => (1 : ℝ)) (fun _ => 1)
    (fun n => (hF n).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (intervalPushWeight_nonneg _ _)]
      exact intervalPushWeight_le_one (hε n))
    (Eventually.of_forall fun t => (tendsto_intervalPushWeight (sub_pos.mpr (hsep t))).comp h0)
  rw [setIntegral_const, measureReal_def, k.measure_Icc,
    hk.continuousAt.continuousWithinAt.leftLim_eq, hk0, sub_zero,
    ENNReal.toReal_ofReal (hk0 ▸ k.mono (show (0 : ℝ≥0) ≤ T from zero_le)), smul_eq_mul,
    mul_one] at h
  exact h

/-- Removing the smooth regularization recovers the actual push sum at
each finite horizon of a separated restart. -/
theorem TwoWallSolution.tendsto_intervalPushRegularized_contact
    {z l r : C(ℝ≥0, ℝ)} (S : TwoWallSolution z l r) (hsep : ∀ t, l t < r t)
    (T : ℝ≥0) {ε : ℕ → ℝ} (hε : ∀ n, ε n ≠ 0) (h0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n =>
      let f (t : ℝ≥0) := deriv (fun x => intervalPushRegularized (ε n) (l t) x (r t)) (S.path t)
      (∫ t in Icc 0 T, f t ∂S.lowerPush.measure) -
        (∫ t in Icc 0 T, f t ∂S.upperPush.measure))
      atTop (𝓝 (S.lowerPush T + S.upperPush T)) := by
  have hL := tendsto_intervalPushWeight_regulator l r hsep S.lowerPush
    S.continuous_lower S.lower_zero T hε h0
  have hU := tendsto_intervalPushWeight_regulator l r hsep S.upperPush
    S.continuous_upper S.upper_zero T hε h0
  exact (hL.add hU).congr' (Eventually.of_forall fun n => (S.intervalPushRegularized_contact hsep (ε n) T).symm)

end InterlacingDiffusions.Reflection
