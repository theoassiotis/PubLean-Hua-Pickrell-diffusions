module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonClampMarkov
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobInputLaw
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltReferenceKilling
public import InterlacingDiffusions.Stochastic.PositiveTimeZeroLimit

/-! Transport whole-prefix chart events from a strict Doob reference to
a continuous path law having the same projected finite-dimensional laws. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

open ScalarStartLaw PositiveTimePathLaw

/-- A strict reference with a.e. continuous observations induces the same
observed continuous segment as any continuous path law having its actual
Markov finite-dimensional laws through the chosen horizon. The second
carrier can contain extra coordinates, related to the common state by
the given observation equality. -/
theorem exists_map_observedSegment_eq_of_common_markovFDD_through
    {Ω A E H : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Ppath : Measure C(ℝ≥0,H)) [IsProbabilityMeasure Ppath] (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (Y : ℝ≥0 → C(ℝ≥0,H) → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (φ : A → E) (hφ : Measurable φ) (read : C(H,E))
    (hCont : ∀ᵐ ω ∂Q, Continuous (fun t => φ (Z t ω)))
    (hRead : ∀ t, (fun p => φ (Y t p)) =ᵐ[Ppath] fun p => read (p t))
    (x : A) (hInit : Q.map (Z 0) = Measure.dirac x)
    {M L : MarkovTransitionFamily A}
    (hMarkov : HasNaturalMarkovProperty Q Z hZ M)
    (hFDD : HasMarkovFiniteDimensionalLaws Ppath Y (Measure.dirac x) L)
    (hML : ∀ s t, s ≤ t → t ≤ T → M.kernel s t = L.kernel s t) :
    ∃ F : Ω → C(Iic T,E), Measurable F ∧
      (∀ᵐ ω ∂Q, ∀ t : Iic T, F ω t = φ (Z t.val ω)) ∧
      Q.map F = Ppath.map (fun p => read.comp (p.restrict (Iic T))) := by
  let : Nonempty E := ⟨φ x⟩
  have hIT : IsCompact (Iic T : Set ℝ≥0) :=
    isCompact_Icc.of_isClosed_subset isClosed_Iic (fun t ht => ⟨bot_le,ht⟩)
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp hIT
  obtain ⟨F,hF,hEq⟩ := exists_measurable_lowerContinuousPath Q
    (fun t ω => φ (Z t ω)) (fun t => hφ.comp (hZ t).measurable) hCont
  let F' (ω : Ω) := (F ω).restrict (Iic T)
  let G (p : C(ℝ≥0,H)) := read.comp (p.restrict (Iic T))
  have hFm : Measurable F' := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t.val).comp hF
  have hGm : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun t =>
    read.continuous.measurable.comp (ContinuousMap.measurable_eval t.val)
  have hM' := hasNaturalMarkovProperty_of_markovFDD Ppath (Measure.dirac x) L Y hY hFDD
  refine ⟨F',hFm,hEq.mono (fun ω hω t => hω t.val),?_⟩
  exact map_continuousSegment_eq_of_common_markov_through Q Ppath T F' G hFm hGm
    Z hZ Y hY φ hφ (fun t => hEq.mono fun ω hω => (hω t.val).symm)
    (fun t => hRead t.val) (hInit.trans hFDD.initial.symm) hMarkov hM' hML

private theorem openPathSurvival_ae_eq_preimage_segment
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] (Q : Measure Ω)
    {T : ℝ≥0} (X : ℝ≥0 → Ω → E) (F : Ω → C(Iic T,E))
    (hEq : ∀ᵐ ω ∂Q, ∀ t : Iic T, F ω t = X t.val ω)
    (V : Set E) :
    openPathSurvival V X T =ᵐ[Q] F ⁻¹' {f : C(Iic T,E) | MapsTo f univ V} := by
  filter_upwards [hEq] with ω hω
  change (∀ t ≤ T, X t ω ∈ V) = (∀ u : Iic T, u ∈ univ → F ω u ∈ V)
  apply propext
  constructor
  · intro hw u _
    exact (hω u) ▸ hw u.val u.property
  · intro hw t ht
    have h := hw ⟨t,ht⟩ (mem_univ _)
    rw [hω ⟨t,ht⟩] at h
    exact h

/-- Read the exact open-prefix survival probability or its exit
complement on the continuous path carrier. -/
theorem openPathSurvival_measure_eq_of_common_markovFDD_through
    {Ω A E H : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Ppath : Measure C(ℝ≥0,H)) [IsProbabilityMeasure Ppath] (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (Y : ℝ≥0 → C(ℝ≥0,H) → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (φ : A → E) (hφ : Measurable φ) (read : C(H,E))
    (hCont : ∀ᵐ ω ∂Q, Continuous (fun t => φ (Z t ω)))
    (hRead : ∀ t, (fun p => φ (Y t p)) =ᵐ[Ppath] fun p => read (p t))
    (x : A) (hInit : Q.map (Z 0) = Measure.dirac x)
    {M L : MarkovTransitionFamily A}
    (hMarkov : HasNaturalMarkovProperty Q Z hZ M)
    (hFDD : HasMarkovFiniteDimensionalLaws Ppath Y (Measure.dirac x) L)
    (hML : ∀ s t, s ≤ t → t ≤ T → M.kernel s t = L.kernel s t) :
    (∀ V : Set E, IsOpen V →
      let X := fun t ω => φ (Z t ω)
      let Y' := fun (t : ℝ≥0) (p : C(ℝ≥0,H)) => read (p t)
      Q (openPathSurvival V X T) = Ppath (openPathSurvival V Y' T) ∧
        Q (openPathSurvival V X T)ᶜ = Ppath (openPathSurvival V Y' T)ᶜ) ∧
    ∀ (z : E) (ε : ℝ),
      Ppath (elapsedExit read z ε T) =
        Q (openPathSurvival (Metric.ball z ε) (fun t ω => φ (Z t ω)) T)ᶜ := by
  obtain ⟨F,hFm,hEq,hMap⟩ := exists_map_observedSegment_eq_of_common_markovFDD_through
    Q Ppath T Z hZ Y hY φ hφ read hCont hRead x hInit hMarkov hFDD hML
  have hIT : IsCompact (Iic T : Set ℝ≥0) :=
    isCompact_Icc.of_isClosed_subset isClosed_Iic (fun t ht => ⟨bot_le,ht⟩)
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp hIT
  let G (p : C(ℝ≥0,H)) := read.comp (p.restrict (Iic T))
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun t =>
    read.continuous.measurable.comp (ContinuousMap.measurable_eval t.val)
  have hEvents (V : Set E) (hV : IsOpen V) :
      let X := fun t ω => φ (Z t ω)
      let Y' := fun (t : ℝ≥0) (p : C(ℝ≥0,H)) => read (p t)
      Q (openPathSurvival V X T) = Ppath (openPathSurvival V Y' T) ∧
        Q (openPathSurvival V X T)ᶜ = Ppath (openPathSurvival V Y' T)ᶜ := by
    intro X Y'
    let D : Set C(Iic T,E) := {f | MapsTo f univ V}
    have hD : MeasurableSet D :=
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hV).measurableSet
    have hLeft : openPathSurvival V X T =ᵐ[Q] F ⁻¹' D :=
      openPathSurvival_ae_eq_preimage_segment Q X F hEq V
    have hRight : openPathSurvival V Y' T = G ⁻¹' D := by
      ext p
      change (∀ t ≤ T, Y' t p ∈ V) ↔ (∀ u : Iic T, u ∈ univ → read (p u.val) ∈ V)
      exact ⟨fun h u _ => h u.val u.property,fun h t ht => h ⟨t,ht⟩ (mem_univ _)⟩
    constructor
    · rw [measure_congr hLeft,hRight,← Measure.map_apply hFm hD,hMap,Measure.map_apply hG hD]
    · rw [measure_congr hLeft.compl,hRight,← preimage_compl,← preimage_compl,
        ← Measure.map_apply hFm hD.compl,hMap,Measure.map_apply hG hD.compl]
  refine ⟨hEvents,?_⟩
  intro z ε
  have hExit : elapsedExit read z ε T =
      (openPathSurvival (Metric.ball z ε) (fun t p => read (p t)) T)ᶜ := by
    ext p
    simp only [elapsedExit,openPathSurvival,mem_ofPred_eq,mem_compl_iff,Metric.mem_ball]
    push Not
    rfl
  rw [hExit]
  exact (hEvents _ Metric.isOpen_ball).2.symm

/-- The same observed segment equality identifies the actual chart-survivor
terminal submeasure, followed by any Borel terminal readout. -/
theorem map_restrict_openPathSurvival_eq_of_common_markovFDD_through
    {Ω A E H B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Ppath : Measure C(ℝ≥0,H)) [IsProbabilityMeasure Ppath] (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (Y : ℝ≥0 → C(ℝ≥0,H) → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (φ : A → E) (hφ : Measurable φ) (read : C(H,E))
    (hCont : ∀ᵐ ω ∂Q, Continuous (fun t => φ (Z t ω)))
    (hRead : ∀ t, (fun p => φ (Y t p)) =ᵐ[Ppath] fun p => read (p t))
    (x : A) (hInit : Q.map (Z 0) = Measure.dirac x)
    {M L : MarkovTransitionFamily A}
    (hMarkov : HasNaturalMarkovProperty Q Z hZ M)
    (hFDD : HasMarkovFiniteDimensionalLaws Ppath Y (Measure.dirac x) L)
    (hML : ∀ s t, s ≤ t → t ≤ T → M.kernel s t = L.kernel s t)
    {V : Set E} (hV : IsOpen V) (g : E → B) (hg : Measurable g) :
    let X := fun t ω => φ (Z t ω)
    let Y' := fun (t : ℝ≥0) (p : C(ℝ≥0,H)) => read (p t)
    (Q.restrict (openPathSurvival V X T)).map (g ∘ X T) =
      (Ppath.restrict (openPathSurvival V Y' T)).map (g ∘ Y' T) := by
  intro X Y'
  obtain ⟨F,hFm,hEq,hMap⟩ := exists_map_observedSegment_eq_of_common_markovFDD_through
    Q Ppath T Z hZ Y hY φ hφ read hCont hRead x hInit hMarkov hFDD hML
  have hIT : IsCompact (Iic T : Set ℝ≥0) :=
    isCompact_Icc.of_isClosed_subset isClosed_Iic (fun t ht => ⟨bot_le,ht⟩)
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp hIT
  let G (p : C(ℝ≥0,H)) := read.comp (p.restrict (Iic T))
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun t =>
    read.continuous.measurable.comp (ContinuousMap.measurable_eval t.val)
  let D : Set C(Iic T,E) := {f | MapsTo f univ V}
  have hD : MeasurableSet D :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hV).measurableSet
  have hLeft : openPathSurvival V X T =ᵐ[Q] F ⁻¹' D :=
    openPathSurvival_ae_eq_preimage_segment Q X F hEq V
  have hRight : openPathSurvival V Y' T = G ⁻¹' D := by
    ext p
    change (∀ t ≤ T, Y' t p ∈ V) ↔ (∀ u : Iic T, u ∈ univ → read (p u.val) ∈ V)
    exact ⟨fun h u _ => h u.val u.property,fun h t ht => h ⟨t,ht⟩ (mem_univ _)⟩
  let J (p : C(Iic T,E)) := g (p ⟨T,le_rfl⟩)
  have hJ : Measurable J := hg.comp (ContinuousMap.measurable_eval _)
  have hEnd : (g ∘ X T) =ᵐ[Q] J ∘ F := hEq.mono fun ω hω =>
    congrArg g (hω ⟨T,le_rfl⟩).symm
  rw [Measure.restrict_congr_set hLeft, Measure.map_congr (ae_restrict_of_ae hEnd),hRight]
  change ((Q.restrict (F ⁻¹' D)).map (J ∘ F)) = ((Ppath.restrict (G ⁻¹' D)).map (J ∘ G))
  rw [← Measure.map_map hJ hFm, ← Measure.map_map hJ hG,
    ← Measure.restrict_map hFm hD, ← Measure.restrict_map hG hD, hMap]

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
