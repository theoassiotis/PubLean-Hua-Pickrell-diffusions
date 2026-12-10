module

public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalSDER
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftDriverReflection

/-! Reflection of the complete continuous record: positions, both
individual contact regulators and the original Brownian drivers. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- Spatial reflection reverses each row, swaps the two contact pushes,
and negates the original drivers. -/
def greaterYReverseReflectedValue (n : ℕ) :
    ReflectedPathValues (Fin n) (Fin (n+1)) ≃ₜ
      ReflectedPathValues (Fin n) (Fin (n+1)) where
  toFun e := ((fun i => -e.1.1 i.rev, fun j => -e.1.2 j.rev),
    (fun i => e.2.2.1 i.rev, fun i => e.2.1 i.rev, fun i => -e.2.2.2 i.rev))
  invFun e := ((fun i => -e.1.1 i.rev, fun j => -e.1.2 j.rev),
    (fun i => e.2.2.1 i.rev, fun i => e.2.1 i.rev, fun i => -e.2.2.2 i.rev))
  left_inv e := by simp
  right_inv e := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem greaterYReverseReflectedValue_upper {n : ℕ}
    (e : ReflectedPathValues (Fin n) (Fin (n+1))) (i : Fin n) :
    (greaterYReverseReflectedValue n e).1.1 i = -e.1.1 i.rev := rfl

@[simp] theorem greaterYReverseReflectedValue_lower {n : ℕ}
    (e : ReflectedPathValues (Fin n) (Fin (n+1))) (i : Fin (n+1)) :
    (greaterYReverseReflectedValue n e).1.2 i = -e.1.2 i.rev := rfl

@[simp] theorem greaterYReverseReflectedValue_lowerPush {n : ℕ}
    (e : ReflectedPathValues (Fin n) (Fin (n+1))) (i : Fin n) :
    (greaterYReverseReflectedValue n e).2.1 i = e.2.2.1 i.rev := rfl

@[simp] theorem greaterYReverseReflectedValue_upperPush {n : ℕ}
    (e : ReflectedPathValues (Fin n) (Fin (n+1))) (i : Fin n) :
    (greaterYReverseReflectedValue n e).2.2.1 i = e.2.1 i.rev := rfl

@[simp] theorem greaterYReverseReflectedValue_driver {n : ℕ}
    (e : ReflectedPathValues (Fin n) (Fin (n+1))) (i : Fin n) :
    (greaterYReverseReflectedValue n e).2.2.2 i = -e.2.2.2 i.rev := rfl

@[simp] theorem greaterYReverseReflectedValue_involutive (n : ℕ)
    (e : ReflectedPathValues (Fin n) (Fin (n+1))) :
    greaterYReverseReflectedValue n (greaterYReverseReflectedValue n e) = e := by
  simp [greaterYReverseReflectedValue]

/-- The same reflection on the full continuous trajectory record. -/
def greaterYReverseReflectedPath (n : ℕ) :
    C(ℝ≥0,ReflectedPathValues (Fin n) (Fin (n+1))) ≃ₜ
      C(ℝ≥0,ReflectedPathValues (Fin n) (Fin (n+1))) :=
  (Homeomorph.refl ℝ≥0).arrowCongr (greaterYReverseReflectedValue n)

@[simp] theorem greaterYReverseReflectedPath_apply {n : ℕ}
    (f : C(ℝ≥0,ReflectedPathValues (Fin n) (Fin (n+1)))) (t : ℝ≥0) :
    greaterYReverseReflectedPath n f t = greaterYReverseReflectedValue n (f t) := rfl

@[simp] theorem greaterYReverseReflectedPath_involutive (n : ℕ)
    (f : C(ℝ≥0,ReflectedPathValues (Fin n) (Fin (n+1)))) :
    greaterYReverseReflectedPath n (greaterYReverseReflectedPath n f) = f := by
  apply ContinuousMap.ext
  intro t
  exact greaterYReverseReflectedValue_involutive n (f t)

end InterlacingDiffusions.Stochastic
