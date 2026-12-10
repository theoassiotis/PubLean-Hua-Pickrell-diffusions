module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonRawObservation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobUniformLocalization
public import InterlacingDiffusions.Analysis.ScalarDiffusionEndpoint

/-! Chart-event transport for actual continuous raw observations.  The typed
interior observation need only agree at each fixed time. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open ScalarStartLaw PositiveTimePathLaw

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

theorem map_restrict_rawSurvival_eq_of_common_markovFDD_through
    {Ω A E H B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Ppath : Measure C(ℝ≥0,H)) [IsProbabilityMeasure Ppath] (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (Y : ℝ≥0 → C(ℝ≥0,H) → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (φ : A → E) (hφ : Measurable φ) (read : C(H,E))
    (raw : ℝ≥0 → Ω → E) (hraw : ∀ t, Measurable (raw t))
    (hReadQ : ∀ t, (fun ω => φ (Z t ω)) =ᵐ[Q] raw t)
    (hCont : ∀ᵐ ω ∂Q, Continuous (fun t => raw t ω))
    (hRead : ∀ t, (fun p => φ (Y t p)) =ᵐ[Ppath] fun p => read (p t))
    (x : A) (hInit : Q.map (Z 0) = Measure.dirac x)
    {M L : MarkovTransitionFamily A}
    (hMarkov : HasNaturalMarkovProperty Q Z hZ M)
    (hFDD : HasMarkovFiniteDimensionalLaws Ppath Y (Measure.dirac x) L)
    (hML : ∀ s t, s ≤ t → t ≤ T → M.kernel s t = L.kernel s t)
    {V : Set E} (hV : IsOpen V) (g : E → B) (hg : Measurable g) :
    let X := raw
    let Y' := fun (t : ℝ≥0) (p : C(ℝ≥0,H)) => read (p t)
    (Q.restrict (openPathSurvival V X T)).map (g ∘ X T) =
      (Ppath.restrict (openPathSurvival V Y' T)).map (g ∘ Y' T) := by
  intro X Y'
  obtain ⟨F,hFm,hEq,hMap⟩ := exists_map_rawSegment_eq_of_common_markovFDD_through
    Q Ppath T Z hZ Y hY φ hφ read raw hraw (fun t => (hReadQ t).symm) hCont hRead x hInit hMarkov hFDD hML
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
