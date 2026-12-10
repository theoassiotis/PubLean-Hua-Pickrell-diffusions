module

public import InterlacingDiffusions.Kernel.NNRealKilledCarrierIdentification
public import Mathlib.Probability.Kernel.Composition.Comp

/-! The interior observation carrier can be used in deterministic-time
transition laws of a process that visits its reflecting wall along paths. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions

theorem nnrealKilledCarrierMeasure_map_at_fixed_time {Ω E A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
    {S : Set E} (P : Measure Ω) (hS : MeasurableSet S) (z₀ : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (e : E → A) (he : Measurable e) (s : ℝ≥0)
    (hZ : ∀ u, Measurable (Z u)) (hτ : MeasurableSet {ω | (s : WithTop ℝ≥0) < τ ω})
    (hLive : ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) < τ ω → Z s ω ∈ S) :
    Measure.map (fun z : S => e z.val) (nnrealKilledCarrierMeasure P z₀ Z τ s) =
      Measure.map (e ∘ Z s) (P.restrict {ω | (s : WithTop ℝ≥0) < τ ω}) := by
  have hm := liveCarrierPath_measurable hS z₀ Z hZ (s : ℝ)
  change Measure.map (e ∘ (Subtype.val : S → E)) (nnrealKilledCarrierMeasure P z₀ Z τ s) = _
  unfold nnrealKilledCarrierMeasure
  rw [Measure.map_map (he.comp measurable_subtype_coe) hm,Real.toNNReal_coe]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem hτ, ae_mono Measure.restrict_le_self hLive] with ω hω hZω
  have hz := liveCarrierPath_coe_of_mem z₀ Z (s : ℝ) ω
    (by simpa only [Real.toNNReal_coe] using hZω hω)
  exact congrArg e (hz.trans (by simp only [Real.toNNReal_coe]))

/-- Read a transition identity in a measurable embedding, at two fixed
surviving times. The measure `P` can already be restricted to any earlier
event. -/
theorem nnrealKilledCarrierMeasure_bind_of_ambient {Ω E A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
    {S : Set E} (P : Measure Ω) (hS : MeasurableSet S) (z₀ : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (e : E → A) (he : Measurable e) (hEmb : MeasurableEmbedding (fun z : S => e z.val))
    (s t : ℝ≥0) (K : Kernel S S) (H : Kernel A A)
    (hZ : ∀ u, Measurable (Z u))
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hLive : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, (u : WithTop ℝ≥0) < τ ω → Z u ω ∈ S)
    (hRows : ∀ z : S, Measure.map (fun w : S => e w.val) (K z) = H (e z.val))
    (hStep : Measure.map (e ∘ Z t) (P.restrict {ω | (t : WithTop ℝ≥0) < τ ω}) =
      (Measure.map (e ∘ Z s) (P.restrict {ω | (s : WithTop ℝ≥0) < τ ω})).bind H) :
    nnrealKilledCarrierMeasure P z₀ Z τ t = (nnrealKilledCarrierMeasure P z₀ Z τ s).bind K := by
  have hAt (u : ℝ≥0) := nnrealKilledCarrierMeasure_map_at_fixed_time P hS z₀ Z τ e he u
    hZ (hτ u) (hLive u)
  apply hEmb.map_injective
  rw [hAt t,hStep,← hAt s,Measure.bind_map hEmb.measurable.aemeasurable H.aemeasurable,
    Measure.map_bind K.aemeasurable hEmb.measurable.aemeasurable]
  simp_rw [hRows]

end InterlacingDiffusions
