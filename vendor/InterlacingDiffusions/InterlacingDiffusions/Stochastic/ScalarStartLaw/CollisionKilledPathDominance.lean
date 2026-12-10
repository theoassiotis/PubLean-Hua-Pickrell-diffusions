module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCollision

/-! Dominance of collision-killed observations under continuation of the
original paths before the earlier coordinate deaths. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A common, surviving path prefix retains the entire closed collision
event and its terminal observation when the scalar lifetimes increase. -/
theorem lifetimeCollisionKilledLaw_le_of_surviving_prefix
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (ζ η : Fin n → Ω → WithTop ℝ≥0)
    (T : ℝ≥0) (hX : Measurable (X T)) (hY : Measurable (Y T))
    (hPrefix : ∀ᵐ ω ∂P, (∀ i, (T : WithTop ℝ≥0) < ζ i ω) →
      (∀ i, (T : WithTop ℝ≥0) < η i ω) ∧ ∀ s ≤ T, X s ω = Y s ω) :
    lifetimeCollisionKilledLaw P X ζ T ≤ lifetimeCollisionKilledLaw P Y η T := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [lifetimeCollisionKilledLaw, lifetimeCollisionKilledLaw, Measure.map_apply hX hS,
    Measure.map_apply hY hS, Measure.restrict_apply (hX hS), Measure.restrict_apply (hY hS)]
  apply measure_mono_ae
  filter_upwards [hPrefix] with ω hω hLive
  have h := hω hLive.2.2
  refine ⟨?_, ?_, h.1⟩
  · change Y T ω ∈ S
    rw [← h.2 T le_rfl]
    exact hLive.1
  · rintro ⟨s, hs, hc⟩
    apply hLive.2.1
    refine ⟨s, hs, ?_⟩
    rw [h.2 s hs]
    exact hc

end InterlacingDiffusions.Stochastic.ScalarStartLaw
