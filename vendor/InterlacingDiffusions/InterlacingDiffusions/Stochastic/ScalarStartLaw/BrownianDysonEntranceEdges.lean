module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntranceMaximum
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! The two outer coordinates have classical one-wall pushes from time zero.
Their terminal pushes are integrable on the common Brownian basis. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Reflection
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

local notation "Driver" => fun N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" => fun N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

def coincidentEdgeUpperPush (N : ℕ) (c : ℝ) (n : ℕ) (t : ℝ≥0) (p : Driver N) : ℝ :=
  let D := closedGTStep (coincidentInputs N c p) n
  upperRegulator (D.input 0) (D.walls 0) t

def coincidentEdgeLowerPush (N : ℕ) (c : ℝ) (n : ℕ) (t : ℝ≥0) (p : Driver N) : ℝ :=
  let D := closedGTStep (coincidentInputs N c p) n
  lowerRegulator (D.input (Fin.last (n+1))) (D.walls (Fin.last n)) t

theorem coincidentEdgeUpperPush_eq (N : ℕ) (c : ℝ) (n : ℕ) (t : ℝ≥0) (p : Driver N) :
    coincidentEdgeUpperPush N c n t p =
      (coincidentInputs N c p).path (n+1) 0 t - coincidentRow N c (n+1) t p 0 := by
  change upperRegulator _ _ t = _ - closedGTMap _ (n+1) 0 t
  rw [closedGTMap_succ, closedUnequalReflection_zeroIndex, upperPath, upperCorrection]
  change _ = (closedGTStep (coincidentInputs N c p) n).input 0 t -
    ((closedGTStep (coincidentInputs N c p) n).input 0 t +
      -upperRegulator ((closedGTStep (coincidentInputs N c p) n).input 0) _ t)
  abel

theorem coincidentEdgeLowerPush_eq (N : ℕ) (c : ℝ) (n : ℕ) (t : ℝ≥0) (p : Driver N) :
    coincidentEdgeLowerPush N c n t p =
      coincidentRow N c (n+1) t p (Fin.last (n+1)) -
        (coincidentInputs N c p).path (n+1) (Fin.last (n+1)) t := by
  change lowerRegulator _ _ t = closedGTMap _ (n+1) (Fin.last (n+1)) t - _
  rw [closedGTMap_succ, closedUnequalReflection_last, lowerPath]
  change _ = (closedGTStep (coincidentInputs N c p) n).input (Fin.last (n+1)) t +
    lowerRegulator _ _ t - (closedGTStep (coincidentInputs N c p) n).input (Fin.last (n+1)) t
  abel

theorem coincidentEdgeUpperPush_monotone (N : ℕ) (c : ℝ) (n : ℕ) (p : Driver N) :
    Monotone (fun t => coincidentEdgeUpperPush N c n t p) :=
  monotone_upperRegulator _ _

theorem coincidentEdgeLowerPush_monotone (N : ℕ) (c : ℝ) (n : ℕ) (p : Driver N) :
    Monotone (fun t => coincidentEdgeLowerPush N c n t p) :=
  monotone_lowerRegulator _ _

theorem coincidentEdgeUpperPush_zero (N : ℕ) (c : ℝ) (n : ℕ) (p : Driver N) :
    coincidentEdgeUpperPush N c n 0 p = 0 :=
  upperRegulator_zero _ _ ((closedGTStep (coincidentInputs N c p) n).initial 0).1

theorem coincidentEdgeLowerPush_zero (N : ℕ) (c : ℝ) (n : ℕ) (p : Driver N) :
    coincidentEdgeLowerPush N c n 0 p = 0 := by
  apply lowerRegulator_zero
  simpa only [InterlacingDiffusions.upper, Fin.succ_last] using ((closedGTStep (coincidentInputs N c p) n).initial (Fin.last n)).2

private theorem integrable_coincidentInput (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin (n+1))
    (t : ℝ≥0) : Integrable (fun p => (coincidentInputs N c p).path n i t) (P N) := by
  have := constructedBrownianDriverMeasure_probability (BrownianGTDriverIndex N)
  have hb : Integrable (fun p => constructedBrownianDriver (BrownianGTDriverIndex N)
      (brownianGTDriverIndex N n i) t p) (P N) :=
    (((constructedBrownianDrivers_contract (BrownianGTDriverIndex N)).1
      (brownianGTDriverIndex N n i)).hasLaw_eval t).integrable IsGaussian.integrable_id
  exact ((integrable_const c).add hb).congr (by
    filter_upwards [coincidentInputs_ae N c] with p hp
    exact (hp n i t).symm)

private theorem integrable_coincidentCoordinate (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i : Fin (n+1)) (t : ℝ≥0) : Integrable (fun p => coincidentRow N c n t p i) (P N) := by
  have := constructedBrownianDriverMeasure_probability (BrownianGTDriverIndex N)
  exact (memLp_coincidentCoordinate_at_bounded_time N c hn i t (fun _ => t)
    measurable_const (fun _ => le_rfl)).integrable (by norm_num)

theorem integrable_coincidentEdgeUpperPush (N : ℕ) (c : ℝ) {n : ℕ} (hn : n < N) (t : ℝ≥0) :
    Integrable (coincidentEdgeUpperPush N c n t) (P N) := by
  simp only [funext (coincidentEdgeUpperPush_eq N c n t)]
  exact (integrable_coincidentInput N c (n+1) 0 t).sub
    (integrable_coincidentCoordinate N c (Nat.succ_le_of_lt hn) 0 t)

theorem integrable_coincidentEdgeLowerPush (N : ℕ) (c : ℝ) {n : ℕ} (hn : n < N) (t : ℝ≥0) :
    Integrable (coincidentEdgeLowerPush N c n t) (P N) := by
  simp only [funext (coincidentEdgeLowerPush_eq N c n t)]
  exact (integrable_coincidentCoordinate N c (Nat.succ_le_of_lt hn) _ t).sub
    (integrable_coincidentInput N c (n+1) _ t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
