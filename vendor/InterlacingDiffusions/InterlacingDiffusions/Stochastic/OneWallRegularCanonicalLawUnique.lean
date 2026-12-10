module

public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalPushReadout

/-! Uniqueness of the continuous canonical law at one physical reflecting wall. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]
local notation "Path" => C(ℝ≥0,ReflectedPathValues ι κ)

/-- The position law determines the full original one-wall law with both
individual regulators and the original upper Brownian paths. -/
theorem canonicalOneWallReflectedSDER_law_eq_of_position_law
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall)
    (P Q : Measure Path) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasCanonicalOneWallReflectedSDER P a b I w isLower wall)
    (hQ : HasCanonicalOneWallReflectedSDER Q a b I w isLower wall)
    (hStrictP : ∀ᵐ (p : Path) ∂P, ∀ t : ℝ≥0, StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ I)
    (hStrictQ : ∀ᵐ (p : Path) ∂Q, ∀ t : ℝ≥0, StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ I)
    (hNoContactP : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ), ∀ᵐ (p : Path) ∂P, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoContactQ : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ), ∀ᵐ (p : Path) ∂Q, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoWallP : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι), ∀ᵐ (p : Path) ∂P, (p t).1.1 i ≠ wall)
    (hNoWallQ : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι), ∀ᵐ (p : Path) ∂Q, (p t).1.1 i ≠ wall)
    (hPos : P.map canonicalReflectedPositions = Q.map canonicalReflectedPositions) : P = Q := by
  let : MeasurableSpace Bool := ⊥
  let ν (u : Bool) := cond u P Q
  let (u : Bool) : IsProbabilityMeasure (ν u) := by
    cases u
    · exact inferInstanceAs (IsProbabilityMeasure Q)
    · exact inferInstanceAs (IsProbabilityMeasure P)
  have hPositions : Measurable (fun u => (ν u).map canonicalReflectedPositions) := by
    have hEq : (fun u => (ν u).map canonicalReflectedPositions) = fun _ => P.map canonicalReflectedPositions := by
      funext u
      cases u
      · exact hPos.symm
      · rfl
    rw [hEq]
    exact measurable_const
  have hMeas := measurable_oneWallCanonicalReflectedLaw_of_position_law R w D ν
    (fun u => Bool.rec hQ hP u) (fun u => Bool.rec hStrictQ hStrictP u)
    (fun u => Bool.rec hNoContactQ hNoContactP u) (fun u => Bool.rec hNoWallQ hNoWallP u) hPositions
  ext A hA
  have hEval : Measurable[⊥] (fun u : Bool => ν u A) := (Measure.measurable_coe hA).comp hMeas
  obtain ⟨r,hr⟩ := eq_const_of_measurable_bot hEval
  exact (congrFun hr true).trans (congrFun hr false).symm

end InterlacingDiffusions.Stochastic
