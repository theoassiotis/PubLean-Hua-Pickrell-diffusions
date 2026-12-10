module

public import InterlacingDiffusions.Kernel.EntranceHistoryPosterior
import Mathlib.Tactic

/-! Source-facing full-history law conclusion for a supplied actual pair or
array entrance process. The upper state may be coalesced at time zero on the
physical carrier, while the transition kernel is on strict interior states.
Neither entrance process construction nor zero-time regulators are asserted. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- The entrance-law Markov-functions conclusion on actual physical paths:
correct positive-time upper marginals, upper transition law given the entire
original natural past, and the full latent posterior given the entire upper
history. Actual right continuity only recovers the zero-time observation;
the conditional kernels are asserted at strictly positive conditioning times. -/
theorem entranceHistory_ambient_full_history
    {Ω A B E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ≥0 → Measure A)
    (hν : ∀ e : ℝ≥0, 0 < e → IsProbabilityMeasure (ν e))
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, 0 < s → s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hTyped : ∀ t, StronglyMeasurable (φ ∘ Z t))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z (fun e => Λ ∘ₘ ν e) Q)
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (ι : A → E) (hι : Measurable ι) (r : E → A) (hr : Measurable r)
    (hLeft : Function.LeftInverse r ι)
    (hEq : ∀ t : ℝ≥0, 0 < t → ι ∘ φ ∘ Z t =ᵐ[μ] X t)
    (hc : ∀ ω, ContinuousAt (fun t => X t ω) 0) :
    (∀ t : ℝ≥0, 0 < t → μ.map (X t) = (ν t).map ι) ∧
      (∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ f : E → ℝ, Measurable f →
        ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
          μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
            fun ω => ∫ a, f (ι a) ∂P.kernel s t (r (X s ω))) ∧
      ∀ s : ℝ≥0, 0 < s →
        HasCondDistrib (Z s) (fun ω (u : Iic s) => X u.val ω)
          ((Λ.comap r hr).comap (fun p : Iic s → E => p ⟨s,le_rfl⟩) (measurable_pi_apply _)) μ := by
  refine ⟨entranceHistory_ambient_marginal μ ν hν Q Λ φ hφ hsupport Z hZ hFDD X ι hι hEq,?_,?_⟩
  · intro s t hs hst f hf C hC
    rw [← entranceHistorySpace_eq_natural_of_initial_measurable X hX s
      (measurable_initial_entranceHistorySpace_of_continuousAt X s hs hc)]
    exact entranceHistory_ambient_markov μ ν hν P Q Λ φ hφ hsupport hintertwine Z hZ hTyped hFDD
      X hX ι hι r hr hLeft hEq s t hs hst f hf C hC
  · intro s hs
    apply hasCondDistrib_of_natural_posterior μ X hX s (Z s) (hZ s) (Λ.comap r hr)
    intro f hf C hC
    rw [← entranceHistorySpace_eq_natural_of_initial_measurable X hX s
      (measurable_initial_entranceHistorySpace_of_continuousAt X s hs hc)]
    exact entranceHistory_ambient_posterior μ ν hν P Q Λ φ hφ hsupport hintertwine Z hZ hFDD
      X hX ι hι r hr hLeft hEq s hs f hf C hC

end InterlacingDiffusions
