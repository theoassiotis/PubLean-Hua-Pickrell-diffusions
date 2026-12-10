module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonOpenEvent

/-! A continuous physical observation can agree at each deterministic
time with a typed Markov observation, even if the typed version uses a
fallback state when the physical path visits a boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

open ScalarStartLaw PositiveTimePathLaw

/-- Equality of continuous segments uses the deterministic-time agreement
with the typed states, while continuity is taken from the raw observations. -/
theorem exists_map_rawSegment_eq_of_common_markovFDD_through
    {Ω A E H : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Ppath : Measure C(ℝ≥0,H)) [IsProbabilityMeasure Ppath] (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (Y : ℝ≥0 → C(ℝ≥0,H) → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (φ : A → E) (hφ : Measurable φ) (read : C(H,E))
    (raw : ℝ≥0 → Ω → E) (hRaw : ∀ t, Measurable (raw t))
    (hRawEq : ∀ t, raw t =ᵐ[Q] fun ω => φ (Z t ω))
    (hCont : ∀ᵐ ω ∂Q, Continuous (fun t => raw t ω))
    (hRead : ∀ t, (fun p => φ (Y t p)) =ᵐ[Ppath] fun p => read (p t))
    (x : A) (hInit : Q.map (Z 0) = Measure.dirac x)
    {M L : MarkovTransitionFamily A}
    (hMarkov : HasNaturalMarkovProperty Q Z hZ M)
    (hFDD : HasMarkovFiniteDimensionalLaws Ppath Y (Measure.dirac x) L)
    (hML : ∀ s t, s ≤ t → t ≤ T → M.kernel s t = L.kernel s t) :
    ∃ F : Ω → C(Iic T,E), Measurable F ∧
      (∀ᵐ ω ∂Q, ∀ t : Iic T, F ω t = raw t.val ω) ∧
      Q.map F = Ppath.map (fun p => read.comp (p.restrict (Iic T))) := by
  let : Nonempty E := ⟨φ x⟩
  have hIT : IsCompact (Iic T : Set ℝ≥0) :=
    isCompact_Icc.of_isClosed_subset isClosed_Iic (fun t ht => ⟨bot_le,ht⟩)
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp hIT
  obtain ⟨F,hF,hEq⟩ := exists_measurable_lowerContinuousPath Q raw hRaw hCont
  let F' (ω : Ω) := (F ω).restrict (Iic T)
  let G (p : C(ℝ≥0,H)) := read.comp (p.restrict (Iic T))
  have hFm : Measurable F' := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t.val).comp hF
  have hGm : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun t =>
    read.continuous.measurable.comp (ContinuousMap.measurable_eval t.val)
  have hM' := hasNaturalMarkovProperty_of_markovFDD Ppath (Measure.dirac x) L Y hY hFDD
  refine ⟨F',hFm,hEq.mono (fun ω hω t => hω t.val),?_⟩
  exact map_continuousSegment_eq_of_common_markov_through Q Ppath T F' G hFm hGm
    Z hZ Y hY φ hφ (fun t => (hRawEq t.val).symm.trans
      (hEq.mono fun ω hω => (hω t.val).symm))
    (fun t => hRead t.val) (hInit.trans hFDD.initial.symm) hMarkov hM' hML

/-- A chart-survival bound for the raw reference is an exit bound for a
continuous restart having the same typed Markov observations. -/
theorem elapsedExit_measure_eq_of_common_markovFDD_raw_through
    {Ω A E H : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Ppath : Measure C(ℝ≥0,H)) [IsProbabilityMeasure Ppath] (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (Y : ℝ≥0 → C(ℝ≥0,H) → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (φ : A → E) (hφ : Measurable φ) (read : C(H,E))
    (raw : ℝ≥0 → Ω → E) (hRaw : ∀ t, Measurable (raw t))
    (hRawEq : ∀ t, raw t =ᵐ[Q] fun ω => φ (Z t ω))
    (hCont : ∀ᵐ ω ∂Q, Continuous (fun t => raw t ω))
    (hRead : ∀ t, (fun p => φ (Y t p)) =ᵐ[Ppath] fun p => read (p t))
    (x : A) (hInit : Q.map (Z 0) = Measure.dirac x)
    {M L : MarkovTransitionFamily A}
    (hMarkov : HasNaturalMarkovProperty Q Z hZ M)
    (hFDD : HasMarkovFiniteDimensionalLaws Ppath Y (Measure.dirac x) L)
    (hML : ∀ s t, s ≤ t → t ≤ T → M.kernel s t = L.kernel s t)
    (z : E) (ε : ℝ) :
    Ppath (elapsedExit read z ε T) = 1 - Q (openPathSurvival (Metric.ball z ε) raw T) := by
  obtain ⟨F,hFm,hEq,hMap⟩ := exists_map_rawSegment_eq_of_common_markovFDD_through
    Q Ppath T Z hZ Y hY φ hφ read raw hRaw hRawEq hCont hRead x hInit hMarkov hFDD hML
  have hIT : IsCompact (Iic T : Set ℝ≥0) :=
    isCompact_Icc.of_isClosed_subset isClosed_Iic (fun t ht => ⟨bot_le,ht⟩)
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp hIT
  let G (p : C(ℝ≥0,H)) := read.comp (p.restrict (Iic T))
  have hGm : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun t =>
    read.continuous.measurable.comp (ContinuousMap.measurable_eval t.val)
  let D : Set C(Iic T,E) := {f | MapsTo f univ (Metric.ball z ε)}
  have hD : MeasurableSet D :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Metric.isOpen_ball).measurableSet
  have hLeft : openPathSurvival (Metric.ball z ε) raw T =ᵐ[Q] F ⁻¹' D := by
    filter_upwards [hEq] with ω hω
    change (∀ t ≤ T, raw t ω ∈ Metric.ball z ε) =
      (∀ s : Iic T, s ∈ univ → F ω s ∈ Metric.ball z ε)
    exact propext ⟨fun h s _ => (hω s) ▸ h s.val s.property,
      fun h t ht => (hω ⟨t,ht⟩) ▸ h ⟨t,ht⟩ (mem_univ _)⟩
  have hRight : elapsedExit read z ε T = (G ⁻¹' D)ᶜ := by
    ext p
    change (∃ t ≤ T, ε ≤ dist (read (p t)) z) ↔
      ¬ ∀ s : Iic T, s ∈ univ → read (p s.val) ∈ Metric.ball z ε
    simp only [mem_univ, true_implies, Metric.mem_ball, not_forall, not_lt]
    exact ⟨fun ⟨t,ht,he⟩ => ⟨⟨t,ht⟩,he⟩,fun ⟨t,he⟩ => ⟨t.val,t.property,he⟩⟩
  rw [hRight,measure_compl (hGm hD) (measure_ne_top _ _),measure_univ,
    measure_congr hLeft,← Measure.map_apply hFm hD,hMap,Measure.map_apply hGm hD]

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
