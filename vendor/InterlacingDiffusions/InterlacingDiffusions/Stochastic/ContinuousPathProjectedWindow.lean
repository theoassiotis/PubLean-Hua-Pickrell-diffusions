module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel
public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import InterlacingDiffusions.Kernel.EarlierEventFiniteLaws
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageMarkovTransport

/-! Projection of a continuous Markov path to its finite deterministic time window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

/-- Apply a spatial observation and retain only the segment through `T`,
recording it as a path constant after `T`. -/
def observeThrough {E D : Type*} [TopologicalSpace E] [TopologicalSpace D]
    (f : C(E,D)) (T : ℝ≥0) (p : C(ℝ≥0,E)) : C(ℝ≥0,D) :=
  f.comp (p.comp ⟨fun t => min t T,continuous_id.min continuous_const⟩)

@[simp] theorem observeThrough_apply {E D : Type*} [TopologicalSpace E] [TopologicalSpace D]
    (f : C(E,D)) (T : ℝ≥0) (p : C(ℝ≥0,E)) (t : ℝ≥0) :
    observeThrough f T p t = f (p (min t T)) := rfl

theorem measurable_observeThrough {E D : Type*}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    (f : C(E,D)) (T : ℝ≥0) : Measurable (observeThrough f T) :=
  ((f.continuous_postcomp (X := ℝ≥0)).comp
    (ContinuousMap.continuous_precomp ⟨fun t => min t T,continuous_id.min continuous_const⟩)).measurable

set_option backward.isDefEq.respectTransparency false in
/-- A deterministic projection of the joint transitions gives the Markov
finite-dimensional laws of the projected capped process. -/
theorem markovFDD_project_through {Ω S A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [TopologicalSpace S] [MetrizableSpace S] [BorelSpace S]
    [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S) [IsProbabilityMeasure ν]
    (Z : ℝ≥0 → Ω → S) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily S) (hFDD : HasMarkovFiniteDimensionalLaws P Z ν M)
    (φ : S → A) (hφ : Measurable φ) (T : ℝ≥0) (N : MarkovTransitionFamily A)
    (hProj : ∀ s t, s ≤ t →
      Kernel.deterministic φ hφ ∘ₖ M.kernel (min s T) (min t T) =
        N.kernel s t ∘ₖ Kernel.deterministic φ hφ) :
    HasMarkovFiniteDimensionalLaws P (fun t => φ ∘ Z (min t T)) (ν.map φ) N := by
  let ℱ := Filtration.natural Z hZ
  have hMarkov := hasNaturalMarkovProperty_of_markovFDD P ν M Z hZ hFDD
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event P (ν.map φ) N ℱ _
  · intro t
    exact hφ.comp (((Filtration.stronglyAdapted_natural hZ (min t T)).measurable).mono
      (ℱ.mono (min_le_left _ _)) le_rfl)
  · rw [min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le), ← Measure.map_map hφ (hZ 0).measurable,
      hFDD.initial]
  intro s t hst U hU
  have hStep : (P.restrict U).map (Z (min t T)) =
      M.kernel (min s T) (min t T) ∘ₘ (P.restrict U).map (Z (min s T)) := by
    by_cases hsT : s ≤ T
    · simpa only [min_eq_left hsT] using
        natural_markov_future_law P M Z hZ hMarkov s (min t T) (le_min hst hsT) U hU
    · have hTs := le_of_not_ge hsT
      simp only [min_eq_right hTs,min_eq_right (hTs.trans hst), M.identity, Measure.id_comp]
  rw [← Measure.map_map hφ (hZ (min t T)).measurable,
    ← Measure.map_map hφ (hZ (min s T)).measurable, hStep,
    ← Measure.deterministic_comp_eq_map hφ, ← Measure.deterministic_comp_eq_map hφ,
    Measure.comp_assoc, hProj s t hst, ← Measure.comp_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Identify the full observed finite window via the projected Markov
laws and the fixed-start spatial path kernel, allowing the reflecting
endpoint to occur between fixed deterministic evaluation times. -/
theorem observeThrough_law_eq_projected_pathMixture {E D S : Type*}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace S] [TopologicalSpace S] [MetrizableSpace S] [BorelSpace S]
    {U : Set D} (hU : MeasurableSet U) (yRef : U)
    (P : Measure C(ℝ≥0,E)) [IsProbabilityMeasure P] (ν : Measure S) [IsProbabilityMeasure ν]
    (Z : ℝ≥0 → C(ℝ≥0,E) → S) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily S) (hFDD : HasMarkovFiniteDimensionalLaws P Z ν M)
    (φ : S → U) (hφ : Measurable φ) (f : C(E,D))
    (hRead : ∀ t, (fun p => (φ (Z t p)).val) =ᵐ[P] fun p => f (p t))
    (T : ℝ≥0) (κ : Kernel U C(ℝ≥0,D)) [IsMarkovKernel κ] (N : MarkovTransitionFamily U)
    (hProj : ∀ s t, s ≤ t →
      Kernel.deterministic φ hφ ∘ₖ M.kernel (min s T) (min t T) =
        N.kernel s t ∘ₖ Kernel.deterministic φ hφ)
    (hRows : ∀ y,
      (∀ t, ∀ᵐ p ∂κ y, p t ∈ U) ∧
      HasMarkovFiniteDimensionalLaws (κ y) (fun t p => observationIn yRef id (p t))
        (Measure.dirac y) N) :
    P.map (observeThrough f T) = κ ∘ₘ ν.map φ := by
  let O (t : ℝ≥0) (p : C(ℝ≥0,D)) := observationIn yRef id (p t)
  have hO (t : ℝ≥0) : Measurable (O t) := (measurable_observationIn hU yRef measurable_id).comp
    (ContinuousMap.measurable_eval t)
  let F := observeThrough f T
  have hF : Measurable F := measurable_observeThrough f T
  let L := P.map F
  let Q := κ ∘ₘ ν.map φ
  have : IsProbabilityMeasure (ν.map φ) := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2
    inferInstance
  have : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2
    inferInstance
  have : IsProbabilityMeasure Q := inferInstance
  have hTyped (t : ℝ≥0) : ∀ᵐ p ∂P, f (p t) ∈ U := (hRead t).mono fun p hp => by
    change (φ (Z t p)).val = f (p t) at hp
    rw [← hp]
    exact (φ (Z t p)).property
  have hEq (t : ℝ≥0) : φ ∘ Z (min t T) =ᵐ[P] O t ∘ F :=
    ((hRead (min t T)).and (hTyped (min t T))).mono fun p hp => by
      apply Subtype.ext
      change (φ (Z (min t T) p)).val = (observationIn yRef id (f (p (min t T)))).val
      rw [observationIn_coe_of_mem yRef id _ hp.2]
      exact hp.1
  have hL := markovFDD_project_through P ν Z hZ M hFDD φ hφ T N hProj
  have hLFDD : HasMarkovFiniteDimensionalLaws L O (ν.map φ) N :=
    (hL.congr_observations hEq).map_base F hF (fun t => (hO t).comp hF) hO (fun _ _ => rfl)
  have hQFDD : HasMarkovFiniteDimensionalLaws Q O (ν.map φ) N := by
    simpa only [Measure.map_id] using continuousPath_mixture_markovFDD hU yRef
      (fun y => κ y) id measurable_id N κ.measurable (fun y => (hRows y).2) (ν.map φ)
  have hB (t : ℝ≥0) : MeasurableSet {p : C(ℝ≥0,D) | (O t p).val = p t} :=
    measurableSet_eq_fun (measurable_subtype_coe.comp (hO t)) (ContinuousMap.measurable_eval t)
  have hLRead (t : ℝ≥0) : ∀ᵐ p ∂L, (O t p).val = p t := by
    rw [show L = P.map F from rfl, ae_map_iff hF.aemeasurable (hB t)]
    exact (hTyped (min t T)).mono fun p hp => observationIn_coe_of_mem yRef id _ hp
  have hQRead (t : ℝ≥0) : ∀ᵐ p ∂Q, (O t p).val = p t :=
    Measure.ae_comp_of_ae_ae (hB t) (ae_of_all _ fun y =>
      ((hRows y).1 t).mono fun p hp => observationIn_coe_of_mem yRef id _ hp)
  exact measure_eq_of_common_markovFDD_readout L Q O O hO hO Subtype.val measurable_subtype_coe
    hLRead hQRead (ν.map φ) N hLFDD hQFDD

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
