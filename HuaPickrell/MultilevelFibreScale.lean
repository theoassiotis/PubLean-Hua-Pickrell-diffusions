module

public import HuaPickrell.MultilevelFibre
public import InterlacingDiffusions.Analysis.ScalarDiffusionScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! The anchor-zero, unit-normalization scale density for the scalar HP
generator equals exactly the dual speed appearing in the paper. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open InterlacingDiffusions

namespace HuaPickrell.Multilevel

theorem hp_scaleDensity_eq_dualSpeed (s : ℂ) (N : ℕ) (x : ℝ) :
    scalarScaleDensity a (drift s N) 0 1 x = dualSpeed s N x := by
  let F (z : ℝ) := (1 - (N : ℝ) - s.re) * Real.log (a z) +
    2 * s.im * Real.arctan z
  have hA (z : ℝ) : HasDerivAt a (2 * z) z := by
    unfold a
    simpa using ((hasDerivAt_id z).pow 2).const_add 1
  have hD (z : ℝ) : HasDerivAt F (drift s N z / a z) z := by
    have hd := (((hA z).log (a_pos z).ne').const_mul (1 - (N : ℝ) - s.re)).add
      ((Real.hasDerivAt_arctan z).const_mul (2 * s.im))
    convert hd using 1
    unfold drift a
    field_simp
  have hcont : Continuous (fun z => drift s N z / a z) := by
    apply Continuous.div
    · unfold drift
      fun_prop
    · unfold a
      fun_prop
    · exact fun z => (a_pos z).ne'
  have hInt : (∫ z in (0 : ℝ)..x, drift s N z / a z) = F x - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hD z) (hcont.intervalIntegrable 0 x)
  have hzero : F 0 = 0 := by simp [F, a]
  rw [scalarScaleDensity, one_mul, hInt, hzero, sub_zero, dualSpeed]
  change Real.exp (-F x) = (a x) ^ (s.re + (N : ℝ) - 1) *
    Real.exp (-2 * s.im * Real.arctan x)
  rw [Real.rpow_def_of_pos (a_pos x), ← Real.exp_add]
  congr 1
  dsimp [F]
  ring

end HuaPickrell.Multilevel
