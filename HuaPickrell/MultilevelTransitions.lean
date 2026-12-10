module

public import HuaPickrell.MultilevelGibbsLaw
public import HuaPickrell.MultilevelPrimalLaw
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageMarkovTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelLiveReference

/-! The actual finite Hua–Pickrell transitions on the original reflected
array's physical strict-row carrier. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

/-- An exact strict-row observation space for the chronological finite law. -/
def hpPhysicalTransitions (s : ℂ) (n : ℕ) : MarkovTransitionFamily (GTInteriorRow univ n) :=
  (ScalarGauge.primalInteriorSemigroup s (n + 1)).transitionFamily.transport
    (fullLineInteriorEquiv (n + 1))

theorem hpPhysicalTransitions_toInterior (s : ℂ) (n : ℕ) (r t : Time)
    (x : GTInteriorRow univ n) :
    ((hpPhysicalTransitions s n).kernel r t x).map (fullLineInteriorEquiv (n + 1)) =
      (ScalarGauge.primalInteriorSemigroup s (n + 1)).kernel (t - r)
        (fullLineInteriorEquiv (n + 1) x) := by
  let e := fullLineInteriorEquiv (n + 1)
  change (transportKernelBetween e e ((ScalarGauge.primalInteriorSemigroup s (n + 1)).kernel (t - r)) x).map e = _
  rw [transportKernelBetween_apply, Measure.map_map e.measurable e.symm.measurable]
  simp [e]

theorem hpPhysicalTransitions_toChamber (s : ℂ) (n : ℕ) (r t : Time)
    (x : GTInteriorRow univ n) :
    ((hpPhysicalTransitions s n).kernel r t x).map (closedRowReadout (n + 1)) =
      (hpMarkovSemigroup s (n + 1) (Nat.succ_pos n)).kernel (t - r) (closedRowReadout (n + 1) x) := by
  change ((hpPhysicalTransitions s n).kernel r t x).map
    (Interior.toChamber ∘ fullLineInteriorEquiv (n + 1)) = _
  rw [← Measure.map_map (measurable_toChamber (n + 1)) (fullLineInteriorEquiv (n + 1)).measurable,
    hpPhysicalTransitions_toInterior, primalInterior_map_toChamber _ (Nat.succ_pos n)]
  rfl

end HuaPickrell.Multilevel
