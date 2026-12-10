module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntranceEdgeRestarts

/-! Measurability of the actual total push of each shifted upper coordinate. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

/-- At an edge the inactive push vanishes. At an interior coordinate both
contact measures are recovered on the separated interval. In either case
the actual total push is almost surely strongly measurable. -/
theorem aestronglyMeasurable_coincidentRestart_totalPush (N : ℕ) (c : ℝ) (s : PositiveBrownianTime)
    (n : ℕ) (hn : n < N) (G : CoincidentRestartArray N c s)
    (hG : ∀ᵐ p ∂P N, ∀ k ≤ N, ∀ t, (G.ref k).path t p = coincidentRow N c k (s.val+t) p)
    (i : Fin (n+2)) (T : ℝ≥0) :
    AEStronglyMeasurable (fun p => (G.ref (n+1)).lowerPush T p i + (G.ref (n+1)).upperPush T p i)
      (P N) := by
  let H := constructedBrownianGTDriver_shiftedBasis N s.val
  let ℱ := brownianGTShiftFiltration (constructedBrownianDriverFiltration (BrownianGTDriverIndex N)) s.val
  refine Fin.cases ?_ (fun k => ?_) i
  · obtain ⟨R⟩ := G.exists_stieltjesPushReadout n hn 0 H.null_initial
    refine (((R.net_adapted T).mono (ℱ.le T)).neg.aestronglyMeasurable).congr ?_
    filter_upwards [R.readout,R.ae_zero_lower_at_first hn] with p hr h0
    change -(R.lower p T - R.upper p T) = _
    rw [← (hr T).1,← (hr T).2,h0 T]
    ring
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Fin.succ_last]
      obtain ⟨R⟩ := G.exists_stieltjesPushReadout n hn (Fin.last (n+1)) H.null_initial
      refine ((R.net_adapted T).mono (ℱ.le T)).aestronglyMeasurable.congr ?_
      filter_upwards [R.readout,R.ae_zero_upper_at_last hn] with p hr h0
      rw [← (hr T).1,← (hr T).2,h0 T,sub_zero,add_zero]
    · obtain ⟨R⟩ := exists_coincidentIntervalRestart N c s n hn j G hG
      have hm := aestronglyMeasurable_intervalPushes_total (coincidentIntervalPath N c n j s.val)
        R.path_adapted (Eventually.of_forall R.path_continuous) R.lowerPush R.upperPush
        (Eventually.of_forall (R.continuous_lower 1)) (Eventually.of_forall (R.continuous_upper 1))
        (R.net_adapted 1) (R.stays_in_interval.mono fun _ h t => (h t).2.2) R.interior_solution T
      exact hm.congr ((R.readout 1).mono fun _ h => congrArg₂ (·+·) (h T).1 (h T).2)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
