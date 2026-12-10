module

public import InterlacingDiffusions.Kernel.EntranceHistoryIntertwining
public import InterlacingDiffusions.Kernel.EarlierEventFiniteLaws
import Mathlib.Tactic

/-! Feed a supplied actual positive-time latent Markov law and its actual
entrance marginals into entrance-history intertwining. These are full latent
transition identities on earlier-filtration events, with no observed law in
the input. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

def entranceShiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (e : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq s := ℱ (e+s)
  mono' _ _ h := ℱ.mono (by simpa only [add_comm] using add_le_add_left h e)
  le' s := ℱ.le (e+s)

/-- Actual positive-time earlier-event transition laws imply all the shifted
full-state FDD used by the entrance-history Markov-functions theorem. -/
theorem hasEntranceFiniteDimensionalLaws_of_earlier_event
    {Ω B : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace B]
    (μ : Measure Ω) (η : ℝ≥0 → Measure B) (Q : MarkovTransitionFamily B)
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → B)
    (hZ : ∀ t : ℝ≥0, 0 < t → Measurable[ℱ t] (Z t))
    (hMarg : ∀ t : ℝ≥0, 0 < t → μ.map (Z t) = η t)
    (hTransition : ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ C, MeasurableSet[ℱ s] C →
      (μ.restrict C).map (Z t) = Q.kernel s t ∘ₘ (μ.restrict C).map (Z s)) :
    HasEntranceFiniteDimensionalLaws μ Z η Q := by
  intro e he
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event μ (η e) (entranceShiftTransitions Q e)
    (entranceShiftFiltration ℱ e) (fun u => Z (e+u))
  · intro u
    exact hZ (e+u) (by positivity)
  · simpa only [add_zero] using hMarg e he
  · intro s t hst C hC
    exact hTransition (e+s) (e+t) (by positivity)
      (by simpa only [add_comm] using add_le_add_left hst e) C hC

/-- Source-ready supplied-process entrance intertwining. Its premises concern
only the actual latent pair/array law, actual linked entrance marginal, fibre
support and kernel intertwining; the observed Markov law is the conclusion. -/
theorem entranceHistory_markovFunctions_of_earlier_event
    {Ω A B : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ≥0 → Measure A)
    (hν : ∀ e : ℝ≥0, 0 < e → IsProbabilityMeasure (ν e))
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, 0 < s → s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hZa : ∀ t : ℝ≥0, 0 < t → Measurable[ℱ t] (Z t))
    (hX : ∀ t, StronglyMeasurable (fun ω => φ (Z t ω)))
    (hMarg : ∀ t : ℝ≥0, 0 < t → μ.map (Z t) = Λ ∘ₘ ν t)
    (hTransition : ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ C, MeasurableSet[ℱ s] C →
      (μ.restrict C).map (Z t) = Q.kernel s t ∘ₘ (μ.restrict C).map (Z s)) :
    (∀ t : ℝ≥0, 0 < t → μ.map (fun ω => φ (Z t ω)) = ν t) ∧
      HasEntranceHistoryMarkovProperty μ (fun t ω => φ (Z t ω)) P :=
  entranceHistory_markovFunctions μ ν hν P Q Λ φ hφ hsupport hintertwine Z hZ hX
    (hasEntranceFiniteDimensionalLaws_of_earlier_event μ _ Q ℱ Z hZa hMarg hTransition)

end InterlacingDiffusions
