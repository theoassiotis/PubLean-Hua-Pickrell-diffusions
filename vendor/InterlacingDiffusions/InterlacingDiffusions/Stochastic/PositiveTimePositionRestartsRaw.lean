module

public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel

/-! Continuous entrance paths can retain the physical reflecting wall
when the typed Markov observations live in the interior at each
deterministic time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

open ContinuousPathHorizon

variable {S E : Type*} [TopologicalSpace S] [MetrizableSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Consistent continuous restarts determine an entrance law on positive
continuous paths. The exact elapsed restart is recovered at every
positive time from deterministic-time agreement of the physical and
typed observations. -/
theorem exists_entrance_of_continuous_positionRestarts_ae_readout
    (obs : E → S) (hObs : Measurable obs) (z₀ : S) (φ : S → E) (hφ : Measurable φ)
    (M : MarkovTransitionFamily S) (η : ℝ≥0 → Measure S) (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (hCons : ∀ s t, 0 < s → s ≤ t → M.kernel s t ∘ₘ η s = η t)
    (μ : ℝ≥0 → Measure C(ℝ≥0,E)) (hProb : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hRead : ∀ (t : ℝ≥0), 0 < t → ∀ (r : ℝ≥0),
      (fun p => φ (obs (p r))) =ᵐ[μ t] fun p => p r)
    (hFDD : ∀ (t : ℝ≥0), 0 < t → HasMarkovFiniteDimensionalLaws (μ t)
      (fun r p => obs (p r)) (η t) (entranceShiftTransitions M t))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0)) :
    ∃ ν : Measure C(PositiveTime,E), IsProbabilityMeasure ν ∧
      (∀ t : PositiveTime, ν.map (restrict t) = μ t.val) ∧
      HasEntranceFiniteDimensionalLaws ν (observe obs z₀) η M := by
  let : Nonempty E := ⟨φ z₀⟩
  let (n : ℕ) : IsProbabilityMeasure (μ (a n)) := hProb _ (hPos n)
  obtain ⟨ν,hν,hTail,hLaw⟩ := exists_continuous_positive_time_entrance obs hObs M η hη hCons
    a hAnti hPos (fun n => μ (a n)) (fun n => hFDD _ (hPos n)) hLim
    φ hφ (fun n => hRead _ (hPos n))
  refine ⟨ν,hν,?_,hasEntranceFiniteDimensionalLaws_of_restrict ν η M obs hObs z₀ hLaw⟩
  intro t
  let : IsProbabilityMeasure (ν.map (restrict t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrict _).aemeasurable).2 hν
  let : IsProbabilityMeasure (μ t.val) := hProb _ t.property
  have hZ (r : ℝ≥0) : Measurable (fun p : C(ℝ≥0,E) => obs (p r)) :=
    hObs.comp (ContinuousMap.measurable_eval r)
  have hReadTail (r : ℝ≥0) :
      (fun p : C(ℝ≥0,E) => φ (obs (p r))) =ᵐ[ν.map (restrict t)] fun p => p r := by
    obtain ⟨n,hn⟩ := exists_restart_lt a hLim t
    rw [show restrict t = shift (t.val-a n) ∘ restrict ⟨a n,hPos n⟩ from
      funext (restrict_eq_shift_restrict ⟨a n,hPos n⟩ t hn.le),
      ← Measure.map_map (measurable_shift _) (measurable_restrict _),hTail n]
    have hMeas : MeasurableSet {p : C(ℝ≥0,E) | φ (obs (p r)) = p r} :=
      measurableSet_eq_fun (hφ.comp (hZ r)) (ContinuousMap.measurable_eval r)
    apply (ae_map_iff (measurable_shift (t.val-a n)).aemeasurable hMeas).2
    exact hRead (a n) (hPos n) (t.val-a n+r)
  exact measure_eq_of_common_markovFDD_readout (ν.map (restrict t)) (μ t.val)
    (fun r p => obs (p r)) (fun r p => obs (p r)) hZ hZ φ hφ hReadTail
    (hRead _ t.property) (η t.val) (entranceShiftTransitions M t.val) (hLaw t) (hFDD _ t.property)

/-- Mix continuous raw restart paths over a measurable initial parameter,
retaining the actual typed entrance and exact restart laws. -/
theorem exists_entrance_of_mixed_continuous_positionKernel_ae_readout
    {Xi : Type*} [MeasurableSpace Xi]
    (obs : E → S) (hObs : Measurable obs) (z₀ : S) (φ : S → E) (hφ : Measurable φ)
    (P : Kernel Xi C(ℝ≥0,E)) [IsMarkovKernel P]
    (Λ : Kernel Xi S) (M : MarkovTransitionFamily S)
    (hShift : ∀ t, entranceShiftTransitions M t = M)
    (hRead : ∀ x (r : ℝ≥0), (fun p => φ (obs (p r))) =ᵐ[P x] fun p => p r)
    (hFDD : ∀ x, HasMarkovFiniteDimensionalLaws (P x) (fun r p => obs (p r)) (Λ x) M)
    (ξ : ℝ≥0 → Measure Xi) (hξ : ∀ t > 0, IsProbabilityMeasure (ξ t))
    (hη : ∀ t > 0, IsProbabilityMeasure (Λ ∘ₘ ξ t))
    (hCons : ∀ s t, 0 < s → s ≤ t → M.kernel s t ∘ₘ (Λ ∘ₘ ξ s) = Λ ∘ₘ ξ t)
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0)) :
    ∃ ν : Measure C(PositiveTime,E), IsProbabilityMeasure ν ∧
      (∀ t : PositiveTime, ν.map (restrict t) = P ∘ₘ ξ t.val) ∧
      HasEntranceFiniteDimensionalLaws ν (observe obs z₀) (fun t => Λ ∘ₘ ξ t) M := by
  let μ (t : ℝ≥0) := P ∘ₘ ξ t
  have hProb (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (μ t) := by
    let : IsProbabilityMeasure (ξ t) := hξ t ht
    exact inferInstanceAs (IsProbabilityMeasure (P ∘ₘ ξ t))
  have hZ (r : ℝ≥0) : Measurable (fun p : C(ℝ≥0,E) => obs (p r)) :=
    hObs.comp (ContinuousMap.measurable_eval r)
  have hReadMix (t : ℝ≥0) (_ : 0 < t) (r : ℝ≥0) :
      (fun p : C(ℝ≥0,E) => φ (obs (p r))) =ᵐ[μ t] fun p => p r :=
    Measure.ae_comp_of_ae_ae
      (measurableSet_eq_fun (hφ.comp (hZ r)) (ContinuousMap.measurable_eval r))
      (Eventually.of_forall fun x => hRead x r)
  have hFDDMix (t : ℝ≥0) (_ : 0 < t) :
      HasMarkovFiniteDimensionalLaws (μ t) (fun r p => obs (p r)) (Λ ∘ₘ ξ t)
        (entranceShiftTransitions M t) := by
    rw [hShift]
    exact hasMarkovFiniteDimensionalLaws_initialMixture (ξ t) P Λ _ hZ M (Eventually.of_forall hFDD)
  exact exists_entrance_of_continuous_positionRestarts_ae_readout obs hObs z₀ φ hφ M (fun t => Λ ∘ₘ ξ t)
    hη hCons μ hProb hReadMix hFDDMix a hAnti hPos hLim

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
