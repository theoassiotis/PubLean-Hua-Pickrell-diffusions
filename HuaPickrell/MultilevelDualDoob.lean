module

public import HuaPickrell.MultilevelDualWeight
import Mathlib.Tactic

/-! The normalized killed dual law for the lower row in (15). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open InterlacingDiffusions

namespace HuaPickrell.Multilevel

private theorem dualDoob_density (s : ℂ) (n : ℕ) {t : Time} (ht : 0 < t)
    (x y : Interior n) :
    determinantKernel (ScalarGauge.dualDensity s (n + 1) t) x.val y.val *
      (Real.exp (-eigenvalue s (n + 1) * (t : ℝ)) *
        dualVandermondeWeight s (Interior.toChamber y) /
          dualVandermondeWeight s (Interior.toChamber x)) =
      hpDensity s (ScalarGauge.primalDensity s n) t (Interior.toChamber x) (Interior.toChamber y) := by
  let D := determinantKernel (ScalarGauge.dualDensity s (n + 1) t) x.val y.val
  let F := determinantKernel (ScalarGauge.primalDensity s n t) x.val y.val * HuaPickrell.vandermonde y.val
  let V := HuaPickrell.vandermonde x.val
  let Q := dualParticleWeight s (Interior.toChamber x)
  let e := Real.exp (-eigenvalue s (n + 1) * (t : ℝ))
  let f := Real.exp ((n : ℝ) * dualEigenvalue s n * (t : ℝ))
  have hExp : e * f = Real.exp (-eigenvalue s n * (t : ℝ)) := by
    dsimp only [e, f]
    rw [← Real.exp_add, eigenvalue_succ]
    congr 1
    ring
  have hx : V ≠ 0 := (vandermonde_pos_of_strictMono x.property).ne'
  have hQ : Q ≠ 0 := (dualParticleWeight_pos s (Interior.toChamber x)).ne'
  change D * (e * dualVandermondeWeight s (Interior.toChamber y) / (V * Q)) = _
  calc
    _ = e * (D * dualVandermondeWeight s (Interior.toChamber y)) / (V * Q) := by ring
    _ = e * ((f * Q) * F) / (V * Q) := by rw [dual_density_weight s n ht x y]
    _ = (e * f) * (F / V) := by field_simp [hx, hQ]
    _ = _ := by
      rw [hExp]
      change Real.exp (-eigenvalue s n * (t : ℝ)) * (F / V) =
        Real.exp (-eigenvalue s n * (t : ℝ)) *
          (HuaPickrell.vandermonde y.val / HuaPickrell.vandermonde x.val) *
          determinantKernel (ScalarGauge.primalDensity s n t) x.val y.val
      unfold F V
      ring

set_option maxHeartbeats 650000 in
/-- The normalized dual killed kernel is the actual strict Hua–Pickrell law
one rank below the scalar primal generator used on the upper row. -/
theorem lowerWeight_dualDoob_eq_primalInterior (s : ℂ) (n : ℕ) (t : Time) (x : Interior n) :
    (interiorKM (ScalarGauge.dualDensity s (n + 1)) n t x).withDensity
      (fun y => ENNReal.ofReal (Real.exp (-eigenvalue s (n + 1) * (t : ℝ))) *
        lowerWeight s n y / lowerWeight s n x) = (ScalarGauge.primalInteriorSemigroup s n).kernel t x := by
  let q := ScalarGauge.dualDensity s (n + 1)
  let f (y : Interior n) := ENNReal.ofReal (Real.exp (-eigenvalue s (n + 1) * (t : ℝ))) *
    lowerWeight s n y / lowerWeight s n x
  have hf : Measurable f := (measurable_const.mul (lowerWeight_measurable s n)).div_const _
  change (interiorKM q n t x).withDensity f = _
  by_cases ht : t = 0
  · have hfx : f x = 1 := by
      simp [f, ht, ENNReal.div_self (lowerWeight_pos_finite s n x).1.ne'
        (lowerWeight_pos_finite s n x).2.ne]
    rw [ht, interiorKM, ite_eq_left rfl, (ScalarGauge.primalInteriorSemigroup s n).zero, Kernel.id_apply]
    ext A hA
    rw [withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_dirac' _ (hf.indicator hA)]
    by_cases hx : x ∈ A <;> simp [hx, hfx, hA]
  have hpos := pos_of_ne_zero ht
  have hm := measurable_interiorKMDensity (n := n) (p := q) (ScalarGauge.continuous_density
    (ScalarGauge.dualSlope s (n + 1)) (ScalarGauge.dualIntercept s) t)
  have hpairs : Measurable (fun y : Interior n => (x, y)) := measurable_const.prodMk measurable_id
  have hm' : Measurable (fun y : Interior n => ENNReal.ofReal (determinantKernel (q t) x.val y.val)) := by
    change Measurable ((Function.uncurry fun z y : Interior n =>
      ENNReal.ofReal (determinantKernel (q t) z.val y.val)) ∘ fun y => (x, y))
    exact hm.comp hpairs
  let V := InterlacingDiffusions.chamberVolume n
  let D (y : Interior n) := ENNReal.ofReal (determinantKernel (q t) x.val y.val)
  have hK : interiorKM q n t x = V.withDensity D := by
    simpa only [interiorKM, ht, ite_false, interiorKMPositive] using densityKernel_apply V hm x
  have hP := ScalarGauge.primalInteriorSemigroup_density s hpos x
  rw [hK, ← withDensity_mul _ hm' hf, hP]
  have he (y : Interior n) : D y * f y = ENNReal.ofReal
      (hpDensity s (ScalarGauge.primalDensity s n) t (Interior.toChamber x) (Interior.toChamber y)) := by
    have hD : 0 ≤ determinantKernel (q t) x.val y.val :=
      ScalarGauge.karlinMcGregor_nonneg (ScalarGauge.dualSlope s (n + 1))
        (ScalarGauge.dualIntercept s) hpos x y
    have hX : 0 < dualVandermondeWeight s (Interior.toChamber x) :=
      mul_pos (vandermonde_pos_of_strictMono x.property) (dualParticleWeight_pos s _)
    dsimp only [D, f, lowerWeight]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_div_of_pos hX,
      ← ENNReal.ofReal_mul hD]
    exact congrArg ENNReal.ofReal (dualDoob_density s n hpos x y)
  exact congrArg V.withDensity (funext he)

end HuaPickrell.Multilevel
