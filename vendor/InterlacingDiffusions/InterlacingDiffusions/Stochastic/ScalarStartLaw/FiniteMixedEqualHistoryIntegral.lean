module

public import InterlacingDiffusions.Kernel.EntranceHistoryPosterior
public import InterlacingDiffusions.Stochastic.PositiveTimeChartMeasurability
public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel

/-! Nonnegative posterior tests on any event in the actual observed history. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- A true conditional-distribution certificate gives nonnegative terminal
integration over every event in the observation sigma algebra. -/
theorem hasCondDistrib_setLIntegral_eq
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → A) (hH : Measurable H) (Y : Ω → B)
    (K : Kernel A B) [IsMarkovKernel K] (hCond : HasCondDistrib Y H K μ)
    (D : Set Ω) (hD : MeasurableSet[MeasurableSpace.comap H inferInstance] D)
    (f : B → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω in D, f (Y ω) ∂μ) = ∫⁻ ω in D, (∫⁻ y, f y ∂K (H ω)) ∂μ := by
  obtain ⟨S,hS,rfl⟩ := hD
  let g : A × B → ℝ≥0∞ := (S ×ˢ univ).indicator (fun q => f q.2)
  have hg : Measurable g := (hf.comp measurable_snd).indicator (hS.prod MeasurableSet.univ)
  have he := hCond.lintegral_comp hg.aemeasurable
  have hLeft : (∫⁻ ω, g (H ω,Y ω) ∂μ) = ∫⁻ ω in H ⁻¹' S, f (Y ω) ∂μ := by
    rw [← lintegral_indicator (hH hS)]
    congr 1
    funext ω
    by_cases hω : H ω ∈ S <;> simp [g,hω]
  rw [hLeft,Measure.lintegral_compProd hg] at he
  have hInner (a : A) : (∫⁻ b, g (a,b) ∂K a) = S.indicator (fun a => ∫⁻ b, f b ∂K a) a := by
    by_cases ha : a ∈ S <;> simp [g,ha]
  simp_rw [hInner] at he
  rw [lintegral_indicator hS,setLIntegral_map hS (hf.lintegral_kernel) hH] at he
  exact he

end InterlacingDiffusions

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open ContinuousPathHorizon ScalarStartLaw
open scoped Topology

/-- The actual punctured chart-survival event belongs to the whole positive
physical observation history. Evaluations generate the Borel structure
of the continuous path. -/
theorem measurableSet_puncturedChartSurvival_entranceHistory
    {E H : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (read : C(H,E)) (fallback : E) {V : Set E} (hV : IsOpen V) (t : PositiveTime) :
    MeasurableSet[entranceHistorySpace (observe read fallback) t.val]
      (puncturedChartSurvival read V t) := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let m := entranceHistorySpace (observe read fallback) t.val
  let clamp : C(PositiveTime,PositiveTime) :=
    ⟨fun r => ⟨min r.val t.val,lt_min r.property t.property⟩,
      (continuous_subtype_val.min continuous_const).subtype_mk _⟩
  let F (p : C(PositiveTime,H)) : C(PositiveTime,E) := read.comp (p.comp clamp)
  have hF : Measurable[m] F := ContinuousMap.measurable_iff_eval.mpr fun r => by
    let s : Ioc (0 : ℝ≥0) t.val := ⟨min r.val t.val,lt_min r.property t.property,min_le_right _ _⟩
    have hm : Measurable[m] (observe read fallback s.val) :=
      measurable_observationSpace (fun u : Ioc (0 : ℝ≥0) t.val => observe read fallback u.val) s
    have hp : 0 < min r.val t.val := lt_min r.property t.property
    change Measurable[m] (fun p => read (p (clamp r)))
    convert hm using 1
    funext p
    exact (observe_pos read fallback ⟨s.val,s.property.1⟩ p).symm
  have hA : MeasurableSet (puncturedChartSurvival (ContinuousMap.id E) V t) :=
    (measurableSet_puncturedChartSurvival (ContinuousMap.id E) hV).preimage
      (measurable_const.prodMk measurable_id)
  have he : puncturedChartSurvival read V t = F ⁻¹' puncturedChartSurvival (ContinuousMap.id E) V t := by
    ext p
    change (∀ r : PositiveTime, r.val ≤ t.val → read (p r) ∈ V) ↔
      (∀ r : PositiveTime, r.val ≤ t.val → F p r ∈ V)
    have hArg (r : PositiveTime) (hr : r.val ≤ t.val) : clamp r = r :=
      Subtype.ext (min_eq_left hr)
    constructor <;> intro h r hr <;> simpa only [F,ContinuousMap.comp_apply,hArg r hr,ContinuousMap.id_apply]
      using h r hr
  rw [he]
  exact hA.preimage hF

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
