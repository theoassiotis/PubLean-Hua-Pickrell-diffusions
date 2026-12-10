module

public import InterlacingDiffusions.Stochastic.PositiveTimeMarkovPathLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture

/-! The full continuous law of an observed Markov row, restarted at a
deterministic time, is the mixture of its actual fixed-start path laws. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

open PositiveTimePathLaw

/-- The row path kernel obtained by a continuous spatial projection. -/
def observedPathKernel {A E H : Type*} [MeasurableSpace A]
    [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace H] [MeasurableSpace H]
    (κ : Kernel A C(ℝ≥0,H)) (read : C(H,E)) : Kernel A C(ℝ≥0,E) :=
  κ.map (fun p => read.comp p)

theorem observedPathKernel_apply {A E H : Type*} [MeasurableSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (κ : Kernel A C(ℝ≥0,H)) (read : C(H,E)) (x : A) :
    observedPathKernel κ read x = (κ x).map (fun p => read.comp p) :=
  Kernel.map_apply _ (read.continuous_postcomp (X := ℝ≥0)).measurable _

instance observedPathKernel_isMarkov {A E H : Type*} [MeasurableSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (κ : Kernel A C(ℝ≥0,H)) [IsMarkovKernel κ] (read : C(H,E)) :
    IsMarkovKernel (observedPathKernel κ read) :=
  Kernel.IsMarkovKernel.map _ (read.continuous_postcomp (X := ℝ≥0)).measurable

/-- The law of the shifted observed row is the actual mixture from the
elapsed Markov transition. The starting carrier can contain other rows. -/
theorem observedPathKernel_shift_eq_comp
    {E H : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {S : Set E} (hS : MeasurableSet S) (z₀ : S)
    (κ : Kernel S C(ℝ≥0,H)) [IsMarkovKernel κ] (read : C(H,E))
    (Y : S → ℝ≥0 → C(ℝ≥0,H) → S)
    (hRead : ∀ x t, (fun p => (Y x t p).val) =ᵐ[κ x] fun p => read (p t))
    (M : MarkovTransitionFamily S) (hShift : ∀ d, entranceShiftTransitions M d = M)
    (hFDD : ∀ x, HasMarkovFiniteDimensionalLaws (κ x) (Y x) (Measure.dirac x) M)
    (x : S) (s : ℝ≥0) :
    ((observedPathKernel κ read) x).map (shift s) =
      observedPathKernel κ read ∘ₘ (M.kernel 0 s) x := by
  let F (p : C(ℝ≥0,H)) := read.comp p
  have hF : Measurable F := (read.continuous_postcomp (X := ℝ≥0)).measurable
  let κ' := observedPathKernel κ read
  let O (t : ℝ≥0) (p : C(ℝ≥0,E)) := observationIn z₀ id (p t)
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hTyped (y : S) (t : ℝ≥0) : ∀ᵐ p ∂κ y, read (p t) ∈ S :=
    (hRead y t).mono fun p hp => by
      change (Y y t p).val = read (p t) at hp
      rw [← hp]
      exact (Y y t p).property
  have hEqMeas (t : ℝ≥0) : MeasurableSet {p : C(ℝ≥0,E) | (O t p).val = p t} :=
    measurableSet_eq_fun (measurable_subtype_coe.comp (hO t)) (ContinuousMap.measurable_eval t)
  have hLaw (y : S) : HasMarkovFiniteDimensionalLaws (κ' y) O (Measure.dirac y) M := by
    have hEq (t : ℝ≥0) : Y y t =ᵐ[κ y] O t ∘ F := ((hRead y t).and (hTyped y t)).mono fun p hp => by
      apply Subtype.ext
      change (Y y t p).val = (observationIn z₀ id (read (p t))).val
      rw [observationIn_coe_of_mem z₀ id _ hp.2]
      exact hp.1
    rw [show κ' y = (κ y).map F from observedPathKernel_apply κ read y]
    exact ((hFDD y).congr_observations hEq).map_base F hF (fun t => (hO t).comp hF) hO (fun _ _ => rfl)
  have hVal (y : S) (t : ℝ≥0) : ∀ᵐ p ∂κ' y, (O t p).val = p t := by
    rw [show κ' y = (κ y).map F from observedPathKernel_apply κ read y,
      ae_map_iff hF.aemeasurable (hEqMeas t)]
    exact (hTyped y t).mono fun p hp => observationIn_coe_of_mem z₀ id _ hp
  let ν := (M.kernel 0 s) x
  let : IsMarkovKernel (M.kernel 0 s) := M.markov 0 s
  let : IsProbabilityMeasure ν := inferInstance
  let P := (κ' x).map (shift s)
  let Q := κ' ∘ₘ ν
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_shift s).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure Q := inferInstance
  have hLeft := hasMarkovFiniteDimensionalLaws_time_shift (κ' x) (Measure.dirac x) M O
    (fun t => (hO t).stronglyMeasurable) (hLaw x) s
  rw [hShift s,show M.kernel 0 s ∘ₘ Measure.dirac x = ν from
    Measure.dirac_bind (Kernel.measurable _) x] at hLeft
  have hLP : HasMarkovFiniteDimensionalLaws P O ν M :=
    hLeft.map_base (shift s) (measurable_shift s) (fun t => hO (s+t)) hO (fun _ _ => rfl)
  have hRQ : HasMarkovFiniteDimensionalLaws Q O ν M := by
    simpa only [Measure.map_id] using continuousPath_mixture_markovFDD hS z₀
      (fun y => κ' y) id measurable_id M (Kernel.measurable _) hLaw ν
  have hLRead (t : ℝ≥0) : ∀ᵐ p ∂P, (O t p).val = p t := by
    change ∀ᵐ p ∂(κ' x).map (shift s), (O t p).val = p t
    rw [ae_map_iff (measurable_shift s).aemeasurable (hEqMeas t)]
    exact hVal x (s+t)
  have hRRead (t : ℝ≥0) : ∀ᵐ p ∂Q, (O t p).val = p t :=
    Measure.ae_comp_of_ae_ae (hEqMeas t) (ae_of_all _ fun y => hVal y t)
  exact measure_eq_of_common_markovFDD_readout P Q O O hO hO Subtype.val measurable_subtype_coe
    hLRead hRRead ν M hLP hRQ

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
