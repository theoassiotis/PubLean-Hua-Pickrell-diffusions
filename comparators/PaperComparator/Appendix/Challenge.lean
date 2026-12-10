module

public import HuaPickrell.Prerequisites
public import HuaPickrell.ScalarGauge

public section

open HuaPickrell ScalarGauge MeasureTheory Set
open scoped ENNReal

namespace HuaPickrellComparator.Appendix

/-- Lemma 8.1 in the original real coordinate. Here k + 1 is the scalar level. -/
theorem lemma81 (s : ℂ) (k : ℕ) (t : Time) (ht : 0 < t) (x y : ℝ) :
    -deriv (fun a => ∫ z in Iic y, primalDensity s (k + 1) t a z) x =
      dualDensity s (k + 1) t y x := by
  sorry

/-- The checked positive-time, strict-endpoint formulation of (13). -/
theorem equation13_strict (s : ℂ) (k : ℕ) :
    ∃ (Q : MarkovSemigroup ℝ) (q : TransitionDensity),
      IsScalarDiffusion.{0} (dualDrift s (k + 2)) Q q ∧
      ∀ (t : Time), 0 < t → ∀ (x : Chamber (k + 2)), Strict x →
        ∀ (z : Chamber (k + 1)), Strict z →
          (∫⁻ y, ENNReal.ofReal
            (karlinMcGregor (primalDensity s (k + 2)) t x y * weightedLinkDensity s y z)
            ∂chamberVolume (k + 2)) =
          (∫⁻ y, ENNReal.ofReal (weightedLinkDensity s x y * karlinMcGregor q t y z)
            ∂chamberVolume (k + 1)) := by
  sorry

end HuaPickrellComparator.Appendix
