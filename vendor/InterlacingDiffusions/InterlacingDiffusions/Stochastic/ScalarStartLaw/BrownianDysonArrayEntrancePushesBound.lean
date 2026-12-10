module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesInterval
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntranceInverseGap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntranceMaximum
public import InterlacingDiffusions.Stochastic.IntervalPushExpectation

/-! The actual expected two-sided push bound on every positive restart. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

private theorem intervalReciprocal_coincident_eq (N : ℕ) (c : ℝ) (n : ℕ) (j : Fin n)
    (s d : ℝ≥0) : intervalReciprocal (coincidentIntervalPath N c n j s) d =
      fun p => ∫ r in Ioc (0 : ℝ) (d : ℝ),
        coincidentInverseGap N c n j.castSucc j.succ ((s : ℝ)+r) p := by
  funext p
  unfold intervalReciprocal
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hnr : 0 ≤ r := (show 0 < r from hr.1).le
  have hr' : ((s : ℝ)+r).toNNReal = s+r.toNNReal := by
    rw [Real.toNNReal_add s.coe_nonneg hnr,Real.toNNReal_coe]
  simp only [coincidentInverseGap,hr']
  rfl

/-- The actual interior pushes have finite expectation on every shifted
interval with integrable wall pushes. The gap and reciprocal-gap bounds are
uniform for all starts and horizons below the absolute time cap. -/
theorem CoincidentIntervalRestart.integral_interiorPushes_le
    {N : ℕ} {c : ℝ} {s : PositiveBrownianTime} {n : ℕ} {j : Fin n}
    {G : CoincidentRestartArray N c s} (R : CoincidentIntervalRestart N c s n j G)
    (hn : n < N) (d T : ℝ≥0) (hT : 0 < T) (hdT : s.val+d ≤ T)
    (hWalls : Integrable (intervalWallVariation R.lowerPush R.upperPush d) (P N)) :
    Integrable (fun p => R.lowerPush 1 p d + R.upperPush 1 p d) (P N) ∧
    (∫ p, R.lowerPush 1 p d + R.upperPush 1 p d ∂P N) ≤
      (∫ p, coincidentRowsDominator N c T p ∂P N)/2 +
      2*(∫ p, intervalWallVariation R.lowerPush R.upperPush d p ∂P N) +
      9*(∫ r in Ioc (0 : ℝ) (T : ℝ), brownianEntranceInverseGapExpectation j.castSucc j.succ c r) := by
  let X := coincidentIntervalPath N c n j s.val
  have hGapEq : intervalGap X d = fun p => |coincidentRow N c n (s.val+d) p j.succ -
      coincidentRow N c n (s.val+d) p j.castSucc| := by
    funext p
    symm
    exact abs_of_nonneg (sub_nonneg.mpr
      (closedGTMap_ordered (coincidentInputs N c p) n (s.val+d) (Fin.castSucc_le_succ j)))
  have hGap := integrable_gap_at_bounded_time N c hn.le hn.le j.succ j.castSucc T
    (fun _ => s.val+d) measurable_const (fun _ => hdT)
  rw [← hGapEq] at hGap
  have hRct := integrable_coincidentInverseGap_shiftIntegral N c hn.le j.castSucc j.succ
    Fin.castSucc_lt_succ s.val d T hT hdT
  have hRec := integral_coincidentInverseGap_shiftIntegral_le N c hn.le j.castSucc j.succ
    Fin.castSucc_lt_succ s.val d T hT hdT
  rw [← intervalReciprocal_coincident_eq N c n j s.val d] at hRct hRec
  have hI := integral_intervalPushes_le (coincidentIntervalDriver N n j s.val) R.brownian R.driver_adapted
    R.increment_indep R.cross_indep R.joint_indep X R.path_adapted (Eventually.of_forall R.path_continuous)
    R.lowerPush R.upperPush (fun i => Eventually.of_forall (R.continuous_lower i))
    (fun i => Eventually.of_forall (R.continuous_upper i)) (fun i => Eventually.of_forall (R.lower_zero i))
    (fun i => Eventually.of_forall (R.upper_zero i)) R.net_adapted R.unit_equation
    R.stays_in_interval R.interior_solution d hGap.1 hWalls hRct
  exact ⟨hI.1,by linarith only [hI.2,hGap.2,hRec]⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
