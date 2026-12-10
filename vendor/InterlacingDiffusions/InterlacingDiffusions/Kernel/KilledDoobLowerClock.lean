module

public import InterlacingDiffusions.Kernel.KilledDoobYObservable
public import InterlacingDiffusions.Kernel.LiveYProjection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- The autonomous lower survival bit and its physical observation.
The fallback is used outside the strict live lower chamber. -/
def lowerClockObservation {Ω : Type*} {n : ℕ} {J : Set ℝ}
    (y₀ : interiorStrictChamber J n) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) : Ω → Bool × interiorStrictChamber J n := by
  classical
  exact fun ω => (if (T : WithTop ℝ≥0) < σ ω then true else false,liveCarrierPath y₀ Y T ω)

theorem measurable_lowerClockObservation {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    (y₀ : interiorStrictChamber J n) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hY : ∀ t, Measurable (Y t))
    (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (hσ : MeasurableSet {ω | (T : WithTop ℝ≥0) < σ ω}) :
    Measurable (lowerClockObservation y₀ Y σ T) :=
  (Measurable.ite hσ measurable_const measurable_const).prodMk
    (liveCarrierPath_measurable (isOpen_interiorStrictChamber hJ n).measurableSet y₀ Y hY T)

/-- In either interlacing convention, a lower-clock identification turns
the actual joint Doob measure into an observable lower-only tilt. -/
theorem nnrealKilledDoobMeasure_eq_lower_clock_tilt {Ω : Type*}
    [MeasurableSpace Ω] {nx ny : ℕ} {I J : Set ℝ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (P : Measure Ω) (z₀ : interlacingLiveSet weak I J)
    (Z : ℝ≥0 → Ω → (Fin nx → ℝ) × (Fin ny → ℝ))
    (τ σ : Ω → WithTop ℝ≥0)
    (hClock : τ =ᵐ[P] σ) (T : ℝ≥0)
    (hLive : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → Z T ω ∈ interlacingLiveSet weak I J)
    (h : interiorStrictChamber J ny → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) :
    let Yobs := lowerClockObservation (liveYProjection z₀) (fun u ω => (Z u ω).2) σ T
    let w (y : Bool × interiorStrictChamber J ny) :=
      if y.1 = true then ((η T)⁻¹/h (liveYProjection z₀))*h y.2 else 0
    nnrealKilledDoobMeasure P z₀ Z τ (h ∘ liveYProjection) η T = P.withDensity (w ∘ Yobs) := by
  intro Yobs w
  apply nnrealKilledDoobMeasure_eq_Y_observable_tilt
    P z₀ Z τ liveYProjection h η T Yobs
  · filter_upwards [hClock] with ω he
    unfold Yobs lowerClockObservation
    rw [he]
    by_cases hω : (T : WithTop ℝ≥0) < σ ω
    · rw [ite_eq_left hω]
      change (T : WithTop ℝ≥0) < σ ω ↔ (true : Bool) = true
      exact ⟨fun _ => rfl,fun _ => hω⟩
    · rw [ite_eq_right hω]
      simp only [hω,Bool.false_eq_true]
  · filter_upwards [hLive] with ω hS hSurv
    have hLivePair := hS hSurv
    have hLiveY : (Z T ω).2 ∈ interiorStrictChamber J ny :=
      ⟨hLivePair.2.1,hLivePair.2.2.2⟩
    apply Subtype.ext
    change (liveCarrierPath z₀ Z T ω).val.2 =
      (liveCarrierPath (liveYProjection z₀) (fun u ω => (Z u ω).2) T ω).val
    have h1 := liveCarrierPath_coe_of_mem z₀ Z T ω (by
      simpa only [Real.toNNReal_coe] using hLivePair)
    have h2 := liveCarrierPath_coe_of_mem (liveYProjection z₀) (fun u ω => (Z u ω).2) T ω (by
      simpa only [Real.toNNReal_coe] using hLiveY)
    rw [h1,h2]

end InterlacingDiffusions
