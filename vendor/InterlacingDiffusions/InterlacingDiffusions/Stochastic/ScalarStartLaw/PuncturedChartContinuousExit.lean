module

public import InterlacingDiffusions.Stochastic.PositiveTimeChartMeasurability
public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactChartInteriorPrefix
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! The chart mask of an actual punctured row is the ordinary stopped
chart event of its continuous extension from a common interior start. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open PositiveTimePathLaw

/-- When the extended row starts inside the chart and is strictly ordered
at positive times, punctured chart survival is exactly simultaneous
survival of the original coordinate chart clocks through the observation. -/
theorem puncturedChartSurvival_puncture_iff_scalarInteriorExit
    {E : Type*} [MetricSpace E] {n : ℕ}
    (read : C(E,Fin n → ℝ)) {l u : ℝ}
    (p : C(ℝ≥0,E)) (hInit : ∀ i, read (p 0) i ∈ Ioo l u)
    (hStrict : ∀ s : ℝ≥0, 0 < s → StrictMono (read (p s)))
    {Tcap : ℝ≥0} (T : PositiveTime) (hTC : T.val < Tcap) :
    puncture p ∈ puncturedChartSurvival read (interiorStrictChamber (Ioo l u) n) T ↔
      ∀ i, T.val < scalarInteriorExit (fun t (q : C(ℝ≥0,E)) => read (q t) i) l u Tcap p := by
  let X (i : Fin n) (t : ℝ≥0) (q : C(ℝ≥0,E)) := read (q t) i
  have hCont (i : Fin n) : Continuous (fun t => X i t p) :=
    (continuous_apply i).comp (read.continuous.comp p.continuous)
  have hExit (i : Fin n) := scalarInteriorExit_survives_iff (X i) l u hTC p (hCont i)
  constructor
  · intro h i
    apply (hExit i).mpr
    intro t ht
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with he | he
    · rw [← he]
      exact hInit i
    · exact (h ⟨t,he⟩ ht).2 i
  · intro h t ht
    exact ⟨hStrict t.val t.property,fun i => (hExit i).mp (h i) t.val ht⟩

/-- The same chart-clock agreement in the real-time readout used for
the occupation integral. -/
theorem puncturedChartSurvivalReal_puncture_iff_scalarInteriorExit
    {E : Type*} [MetricSpace E] {n : ℕ}
    (read : C(E,Fin n → ℝ)) {l u : ℝ}
    (p : C(ℝ≥0,E)) (hInit : ∀ i, read (p 0) i ∈ Ioo l u)
    (hStrict : ∀ s : ℝ≥0, 0 < s → StrictMono (read (p s)))
    {Tcap : ℝ≥0} {t : ℝ} (ht : 0 < t) (hTC : t.toNNReal < Tcap) :
    puncture p ∈ puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) n) t ↔
      ∀ i, t.toNNReal < scalarInteriorExit (fun s (q : C(ℝ≥0,E)) => read (q s) i) l u Tcap p := by
  change (0 < t ∧ puncture p ∈
    puncturedChartSurvival read (interiorStrictChamber (Ioo l u) n) (positiveTimeOfReal t)) ↔ _
  rw [and_iff_right ht,positiveTimeOfReal_of_pos ht]
  exact puncturedChartSurvival_puncture_iff_scalarInteriorExit read p hInit hStrict _ hTC

end InterlacingDiffusions.Stochastic.ScalarStartLaw
