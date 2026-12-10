module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! A determinant of scalar densities supported in the physical interior
has the same observation law with a full-line or interior reference. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace InterlacingDiffusions

/-- Extending only the scalar terminal density by zero restricts the
ambient determinant measure to the literal physical chamber. -/
theorem strictChamber_withDensity_terminalIndicatorDeterminant_eq
    {I : Set ℝ} (hI : MeasurableSet I) {n : ℕ}
    (p : ℝ → ℝ → ℝ) (x : Fin n → ℝ) :
    ((Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (fun r => I.indicator (p r)) x y)) =
      ((volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  let J := scalarInteriorProduct I n
  have hJ : MeasurableSet J := measurableSet_scalarInteriorProduct hI n
  have hD : (fun y => ENNReal.ofReal (determinantKernel (fun r => I.indicator (p r)) x y)) =
      J.indicator (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
    funext y
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]
      apply congrArg ENNReal.ofReal
      unfold determinantKernel
      congr 1
      ext i j
      exact indicator_of_mem (hy j) _
    · rw [indicator_of_notMem hy]
      obtain ⟨j,hj⟩ : ∃ j : Fin n, y j ∉ I := not_forall.mp hy
      have hz : determinantKernel (fun r => I.indicator (p r)) x y = 0 := by
        unfold determinantKernel
        exact Matrix.det_eq_zero_of_column_eq_zero j (fun _ => indicator_of_notMem hj _)
      rw [hz, ENNReal.ofReal_zero]
  rw [hD, withDensity_indicator hJ, ← volume_pi, Measure.restrict_restrict hJ,
    interiorStrictChamber, inter_comm]

/-- A start indicator has no effect when every starting coordinate lies
in the physical start carrier. -/
theorem strictChamber_withDensity_jointIndicatorDeterminant_eq
    {I J : Set ℝ} (hI : MeasurableSet I) {n : ℕ}
    (p : ℝ → ℝ → ℝ) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ J) :
    ((Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (fun r s =>
          (J ×ˢ I).indicator (Function.uncurry p) (r,s)) x y)) =
      ((volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  rw [← strictChamber_withDensity_terminalIndicatorDeterminant_eq hI p x]
  congr 1
  funext y
  apply congrArg ENNReal.ofReal
  unfold determinantKernel
  congr 1
  ext i j
  change (J ×ˢ I).indicator (Function.uncurry p) (x i,y j) = I.indicator (p (x i)) (y j)
  by_cases hy : y j ∈ I
  · have hxy : (x i,y j) ∈ J ×ˢ I := ⟨hx i,hy⟩
    rw [indicator_of_mem hxy, indicator_of_mem hy]
    rfl
  · have hxy : (x i,y j) ∉ J ×ˢ I := fun h => hy h.2
    rw [indicator_of_notMem hxy, indicator_of_notMem hy]

end InterlacingDiffusions
