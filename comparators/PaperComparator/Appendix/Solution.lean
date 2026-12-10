module

public import HuaPickrell.Prerequisites
public import HuaPickrell.ScalarGauge
import HuaPickrell.FiniteLawIdentification
import HuaPickrell.ScalarGaugeConsequences
import HuaPickrell.ScalarReversal
import HuaPickrell.RawIntertwining

public section

open HuaPickrell ScalarGauge MeasureTheory Set
open scoped ENNReal

namespace HuaPickrellComparator.Appendix

/-- Lemma 8.1 in the original real coordinate. Here k + 1 is the scalar level. -/
theorem lemma81 (s : ℂ) (k : ℕ) (t : Time) (ht : 0 < t) (x y : ℝ) :
    -deriv (fun a => ∫ z in Iic y, primalDensity s (k + 1) t a z) x =
      dualDensity s (k + 1) t y x := by
  have hU := isScalarDiffusion_primal.{0} s (k + 1)
  have hQ := isScalarDiffusion_dual.{0} s (k + 1)
  have hCDF := ScalarReversal.scalarCDFDuality_of_isScalarDiffusion s (k + 1)
    _ _ _ _ hU hQ t ht
  have hContinuous (b : ℝ) : Continuous (dualDensity s (k + 1) t b) :=
    (hQ.2.1 t ht).comp (f := fun z : ℝ => (b, z)) (continuous_const.prodMk continuous_id)
  have hTail (a b : ℝ) :
      HasDerivAt (fun v => ∫ z in Ici v, dualDensity s (k + 1) t b z)
        (-dualDensity s (k + 1) t b a) a :=
    RawIntertwining.hasDerivAt_tail_integral
      (transitionDensity_integrable_mass hQ ht b).1 (hContinuous b) a
  change RawIntertwining.negativeStartDerivative
    (RawIntertwining.scalarCDF (primalDensity s (k + 1) t)) x y = _
  exact RawIntertwining.negativeStartDerivative_cdf_of_duality
    (RawIntertwining.scalarCDF (primalDensity s (k + 1) t)) (dualDensity s (k + 1) t)
    hCDF hTail x y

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
  have hUpper := isScalarDiffusion_primal.{0} s (k + 2)
  have hLower := isScalarDiffusion_primal.{0} s (k + 1)
  obtain ⟨Q, q, hQ, hA⟩ := scalarAnalyticInput.{0} s (k + 1) (Nat.succ_pos k)
    _ _ _ _ hUpper hLower
  exact ⟨Q, q, hQ, weightedIntertwining_of_finite_and_scalar
    (canonical_hasHPInteriorDensity s (k + 1) (Nat.succ_pos k))
    (canonical_hasHPInteriorDensity s (k + 2) (Nat.succ_pos (k + 1))) hUpper hQ hA⟩

end HuaPickrellComparator.Appendix
