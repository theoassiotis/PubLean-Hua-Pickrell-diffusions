module

public import InterlacingDiffusions.Stochastic.PositiveTimeObservedRowRestart

/-! The projected punctured Markov row has the same restarted continuous
position law as the mixture of its deterministic-start physical rows. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

open PositiveTimePathLaw

/-- A projected punctured row with actual Markov finite-dimensional laws
after a positive time has the literal deterministic-start mixture as its
continuous tail. Other coordinates of the original carrier are unused. -/
theorem observedPuncturedPath_tail_eq_comp_of_markovFDD
    {E H : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {S : Set E} (hS : MeasurableSet S) (z₀ : S)
    (κ : Kernel S C(ℝ≥0,E)) [IsMarkovKernel κ]
    (M : MarkovTransitionFamily S)
    (hFDD : ∀ y : S, HasMarkovFiniteDimensionalLaws (κ y)
      (fun t p => observationIn z₀ id (p t)) (Measure.dirac y) M)
    (hLive : ∀ y : S, ∀ᵐ p ∂κ y, ∀ t, p t ∈ S)
    (P : Measure C(PositiveTime,H)) [IsProbabilityMeasure P]
    (read : C(H,E)) (s : PositiveTime)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (Z : ℝ≥0 → C(ℝ≥0,H) → S)
    (hLaw : HasMarkovFiniteDimensionalLaws (P.map (PositiveTimePathLaw.restrict s)) Z ν M)
    (hRead : ∀ t, (fun p => (Z t p).val) =ᵐ[P.map (PositiveTimePathLaw.restrict s)] fun p => read (p t)) :
    ((P.map (fun p : C(PositiveTime,H) => read.comp p)).map (PositiveTimePathLaw.restrict s)) = κ ∘ₘ ν := by
  let Q := P.map (PositiveTimePathLaw.restrict s)
  let F (p : C(ℝ≥0,H)) := read.comp p
  let F₀ (p : C(PositiveTime,H)) := read.comp p
  have hF : Measurable F := (read.continuous_postcomp (X := ℝ≥0)).measurable
  have hF₀ : Measurable F₀ := (read.continuous_postcomp (X := PositiveTime)).measurable
  let O (t : ℝ≥0) (p : C(ℝ≥0,E)) := observationIn z₀ id (p t)
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hReadIn (t : ℝ≥0) : ∀ᵐ p ∂Q, read (p t) ∈ S := (hRead t).mono fun p hp => by
    change (Z t p).val = read (p t) at hp
    rw [← hp]
    exact (Z t p).property
  have hEq (t : ℝ≥0) : Z t =ᵐ[Q] O t ∘ F := ((hRead t).and (hReadIn t)).mono fun p hp => by
    apply Subtype.ext
    change (Z t p).val = (observationIn z₀ id (read (p t))).val
    rw [observationIn_coe_of_mem z₀ id _ hp.2]
    exact hp.1
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (PositiveTimePathLaw.measurable_restrict s).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (Q.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hLeft : HasMarkovFiniteDimensionalLaws (Q.map F) O ν M :=
    (hLaw.congr_observations hEq).map_base F hF (fun t => (hO t).comp hF) hO (fun _ _ => rfl)
  have hRight : HasMarkovFiniteDimensionalLaws (κ ∘ₘ ν) O ν M := by
    simpa only [Measure.map_id] using continuousPath_mixture_markovFDD hS z₀
      (fun y => κ y) id measurable_id M (Kernel.measurable _) hFDD ν
  have hEqMeas (t : ℝ≥0) : MeasurableSet {p : C(ℝ≥0,E) | (O t p).val = p t} :=
    measurableSet_eq_fun (measurable_subtype_coe.comp (hO t)) (ContinuousMap.measurable_eval t)
  have hQL (t : ℝ≥0) : ∀ᵐ p ∂Q.map F, (O t p).val = p t := by
    rw [ae_map_iff hF.aemeasurable (hEqMeas t)]
    exact (hReadIn t).mono fun p hp => observationIn_coe_of_mem z₀ id _ hp
  have hQR (t : ℝ≥0) : ∀ᵐ p ∂(κ ∘ₘ ν), (O t p).val = p t :=
    Measure.ae_comp_of_ae_ae (hEqMeas t) (ae_of_all _ fun y =>
      (hLive y).mono fun p hp => observationIn_coe_of_mem z₀ id _ (hp t))
  have hL := measure_eq_of_common_markovFDD_readout
    (Q.map F) (κ ∘ₘ ν) O O hO hO Subtype.val measurable_subtype_coe hQL hQR ν M hLeft hRight
  have hComm : PositiveTimePathLaw.restrict s ∘ F₀ = F ∘ PositiveTimePathLaw.restrict s := by
    funext p
    ext t
    rfl
  change (P.map F₀).map (PositiveTimePathLaw.restrict s) = _
  rw [Measure.map_map (PositiveTimePathLaw.measurable_restrict s) hF₀, hComm,
    ← Measure.map_map hF (PositiveTimePathLaw.measurable_restrict s)]
  exact hL

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
