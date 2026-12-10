module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualLowerRawFactorization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualWindowEstimate

/-! The measurable chart-and-exit test of the capped lower record is
the same event as the corresponding test of the genuine surviving raw
window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ContinuousMap
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open PositiveTimePathLaw ScalarStartLaw

/-- Transport the lower-window payoff to its literal raw event through
the surviving measurable decoder. -/
theorem lintegral_finiteMixedEqualLowerWindowExit_of_decoder
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (Y : ℝ≥0 → Ω → Fin (n+2) → ℝ) (τ : Ω → WithTop ℝ≥0)
    (A : Ω → C(ℝ≥0,Fin (n+2) → ℝ)) (r s ε : ℝ) (T : ℝ≥0)
    (hSurv : MeasurableSet {ω | (T : WithTop ℝ≥0) < τ ω})
    (hWin : NullMeasurableSet (mixedRawLowerWindow Y τ r s ε T) P)
    (hRead : ∀ᵐ ω ∂P.restrict {ω | (T : WithTop ℝ≥0) < τ ω},
      ∀ t, A ω t = Y (min t T) ω)
    (w : Ω → ℝ≥0∞) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ ω},
      w ω * (finiteMixedEqualLowerWindowExit (n := n) r s ε T).indicator (fun _ => (1 : ℝ≥0∞)) (A ω) ∂P) =
    ∫⁻ ω in mixedRawLowerWindow Y τ r s ε T, w ω ∂P := by
  let Alive := {ω | (T : WithTop ℝ≥0) < τ ω}
  let W := mixedRawLowerWindow Y τ r s ε T
  let E := finiteMixedEqualLowerWindowExit (n := n) r s ε T
  have hStep : ∀ᵐ ω ∂P.restrict Alive, A ω ∈ E ↔ ω ∈ W := by
    filter_upwards [ae_restrict_mem hSurv,hRead] with ω hAlive hA
    have hf (t : ℝ≥0) (ht : t ≤ T) : A ω t = Y t ω := by
      rw [hA,min_eq_left ht]
    have hz := hf 0 bot_le
    constructor
    · rintro ⟨⟨t,ht,he⟩,hTail⟩
      refine ⟨hAlive,⟨t,ht,?_⟩,?_⟩
      · change ε < dist (A ω t 0) (A ω 0 0) at he
        simpa only [hf t ht,hz,Real.dist_eq] using he
      · intro t ht
        exact hf t ht ▸ hTail t ht
    · rintro ⟨_,⟨t,ht,he⟩,hTail⟩
      constructor
      · refine ⟨t,ht,?_⟩
        change ε < dist (A ω t 0) (A ω 0 0)
        simpa only [hf t ht,hz,Real.dist_eq] using he
      · intro t ht
        exact (hf t ht).symm ▸ hTail t ht
  have hCut : ∀ᵐ ω ∂P.restrict Alive, w ω * E.indicator (fun _ => (1 : ℝ≥0∞)) (A ω) =
      W.indicator w ω := by
    filter_upwards [hStep] with ω hω
    by_cases h : A ω ∈ E
    · rw [indicator_of_mem h,indicator_of_mem (hω.mp h),mul_one]
    · rw [indicator_of_notMem h,indicator_of_notMem (hω.not.mp h),mul_zero]
  change (∫⁻ ω, w ω * E.indicator (fun _ => (1 : ℝ≥0∞)) (A ω) ∂P.restrict Alive) =
    ∫⁻ ω in W, w ω ∂P
  rw [lintegral_congr_ae hCut,lintegral_indicator₀ (hWin.mono Measure.restrict_le_self),
    Measure.restrict_restrict₀ (hWin.mono Measure.restrict_le_self),
    inter_eq_left.mpr (fun _ h => h.1)]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
