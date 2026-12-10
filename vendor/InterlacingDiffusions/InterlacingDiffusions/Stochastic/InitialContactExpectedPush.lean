module

public import InterlacingDiffusions.Reflection.InitialContactRegulatorsExtension

/-! The pathwise gluing result applies to any almost-sure version of the
total positive-time push, with one common probability-one bound. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open InterlacingDiffusions.Reflection
open scoped NNReal

namespace InterlacingDiffusions.Stochastic

theorem ae_exists_twoWallSolution_of_ae_bounded_delayedTotal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (D : Ω → ClosedWallData) (T : ℝ≥0) (hT : 0 < T)
    (A : ℕ → Ω → ℝ)
    (hD : ∀ᵐ ω ∂P, ∃ hsep : ∀ t : ℝ≥0, 0 < t → (D ω).lower t < (D ω).upper t,
      ∀ n, A n ω = (D ω).delayedLowerPush hsep n T + (D ω).delayedUpperPush hsep n T)
    (hA : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, A n ω ≤ M) :
    ∀ᵐ ω ∂P, ∃ S : TwoWallSolution (D ω).input (D ω).lower (D ω).upper,
      S.path = closedWallMap (D ω) ∧
        ∃ hsep : ∀ t : ℝ≥0, 0 < t → (D ω).lower t < (D ω).upper t,
        ∀ a : ℝ≥0, ∀ ha : 0 < a,
          (S.restart a).lowerPush = ((D ω).positiveRestart hsep a ha).lowerPush ∧
          (S.restart a).upperPush = ((D ω).positiveRestart hsep a ha).upperPush := by
  filter_upwards [hD,hA] with ω hω hAω
  obtain ⟨hsep,hEq⟩ := hω
  obtain ⟨M,hM⟩ := hAω
  have hL : BddAbove (range (fun n => (D ω).delayedLowerPush hsep n T)) := by
    refine ⟨M,?_⟩
    rintro _ ⟨n,rfl⟩
    have hnonneg : 0 ≤ (D ω).delayedUpperPush hsep n T := by
      simpa only [ClosedWallData.delayedUpperPush_zero] using
        ((D ω).delayedUpperPush hsep n).mono (show (0 : ℝ≥0) ≤ T from bot_le)
    have h := hM n
    rw [hEq] at h
    linarith
  have hU : BddAbove (range (fun n => (D ω).delayedUpperPush hsep n T)) := by
    refine ⟨M,?_⟩
    rintro _ ⟨n,rfl⟩
    have hnonneg : 0 ≤ (D ω).delayedLowerPush hsep n T := by
      simpa only [ClosedWallData.delayedLowerPush_zero] using
        ((D ω).delayedLowerPush hsep n).mono (show (0 : ℝ≥0) ≤ T from bot_le)
    have h := hM n
    rw [hEq] at h
    linarith
  obtain ⟨S,hS,hR⟩ := (D ω).exists_twoWallSolution_of_bounded_delayedPush hsep T hT hL hU
  exact ⟨S,hS,hsep,hR⟩

theorem ae_delayedTotal_monotone_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (D : Ω → ClosedWallData) (T : ℝ≥0) (A : ℕ → Ω → ℝ)
    (hD : ∀ᵐ ω ∂P, ∃ hsep : ∀ t : ℝ≥0, 0 < t → (D ω).lower t < (D ω).upper t,
      ∀ n, A n ω = (D ω).delayedLowerPush hsep n T + (D ω).delayedUpperPush hsep n T) :
    ∀ᵐ ω ∂P, Monotone (fun n => A n ω) ∧ ∀ n, 0 ≤ A n ω := by
  filter_upwards [hD] with ω hω
  obtain ⟨hsep,hEq⟩ := hω
  constructor
  · intro m n hmn
    change A m ω ≤ A n ω
    rw [hEq,hEq]
    exact add_le_add (((D ω).delayedLowerPush_control hsep).1 T hmn)
      (((D ω).delayedUpperPush_control hsep).1 T hmn)
  · intro n
    rw [hEq]
    apply add_nonneg
    · simpa only [ClosedWallData.delayedLowerPush_zero] using
        ((D ω).delayedLowerPush hsep n).mono (show (0 : ℝ≥0) ≤ T from bot_le)
    · simpa only [ClosedWallData.delayedUpperPush_zero] using
        ((D ω).delayedUpperPush hsep n).mono (show (0 : ℝ≥0) ≤ T from bot_le)

end InterlacingDiffusions.Stochastic
