module

public import InterlacingDiffusions.Reflection.ClosedUnequalReflection

/-! Comparison of the continuous closed-wall map with a supplied classical
unequal-size reflected row on the same driving paths. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace InterlacingDiffusions.Reflection

theorem LowerWallSolution.path_eq_lowerPath {z l : C(ℝ≥0, ℝ)}
    (S : LowerWallSolution z l) (t : ℝ≥0) : S.path t = lowerPath z l t := by
  let K : C(ℝ≥0, ℝ) := ⟨S.push, S.continuous_push⟩
  have he : continuousCorrectionStieltjes K S.push.mono = S.push :=
    StieltjesFunction.ext fun _ => rfl
  have hB (s : ℝ≥0) : l s ≤ z s + K s := by
    change l s ≤ z s + S.push s
    rw [← S.decomposition s]
    exact S.lower_bound s
  have hC : S.push.measure {s | l s < z s + K s} = 0 := by
    convert S.contact using 2
    ext s
    exact congrArg (l s < ·) (S.decomposition s).symm |>.to_iff
  have h := lowerRegulator_unique_at z l K S.push.mono S.push_zero hB
    (by rw [he]; exact hC) t
  exact (S.decomposition t).trans (congrArg (z t + ·) h)

theorem UpperWallSolution.path_eq_upperPath {z r : C(ℝ≥0, ℝ)}
    (S : UpperWallSolution z r) (t : ℝ≥0) : S.path t = upperPath z r t := by
  let K : C(ℝ≥0, ℝ) := ⟨S.push, S.continuous_push⟩
  have he : continuousCorrectionStieltjes K S.push.mono = S.push :=
    StieltjesFunction.ext fun _ => rfl
  have hB (s : ℝ≥0) : z s - K s ≤ r s := by
    change z s - S.push s ≤ r s
    rw [← S.decomposition s]
    exact S.upper_bound s
  have hC : S.push.measure {s | z s - K s < r s} = 0 := by
    convert S.contact using 2
    ext s
    exact congrArg (· < r s) (S.decomposition s).symm |>.to_iff
  have h := upperRegulator_unique_at z r K S.push.mono S.push_zero hB
    (by rw [he]; exact hC) t
  change S.push t = upperRegulator z r t at h
  rw [S.decomposition, upperPath, upperCorrection, sub_eq_add_neg, h]

/-- The continuous map recovers the positions of any classical global
reflection with the same input paths and walls. -/
theorem closedUnequalReflection_eq_classical {n : ℕ} (D : ClosedUnequalData n)
    (S₀ : UpperWallSolution (D.input 0) (D.walls 0))
    (S : ∀ i : Fin n, TwoWallSolution (D.input i.castSucc.succ)
      (D.walls i.castSucc) (D.walls i.succ))
    (S₁ : LowerWallSolution (D.input (Fin.last (n + 1))) (D.walls (Fin.last n))) :
    closedUnequalReflection D = Fin.cons S₀.path (Fin.snoc (fun i => (S i).path) S₁.path) := by
  funext i
  ext t
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [closedUnequalReflection_zeroIndex, Fin.cons_zero]
    exact (S₀.path_eq_upperPath t).symm
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.cons_succ, Fin.snoc_last, Fin.succ_last, closedUnequalReflection_last]
      exact (S₁.path_eq_lowerPath t).symm
    · simp only [closedUnequalReflection_interior, Fin.cons_succ, Fin.snoc_castSucc]
      exact congrArg (fun f : C(ℝ≥0, ℝ) => f t) (closedWallMap_eq_solution (D.interior k) (S k))

end InterlacingDiffusions.Reflection
