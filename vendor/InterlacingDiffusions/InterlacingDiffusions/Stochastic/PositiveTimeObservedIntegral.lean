module

public import InterlacingDiffusions.Stochastic.PositiveTimeChartMeasurability
public import Mathlib.MeasureTheory.Integral.Prod

/-! Pull back localized punctured observables from a projected position
law to the original continuous entrance carrier. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- Joint time-path integrability of a chart-surviving observable for
the projected path law is joint integrability on the original carrier,
with equality of the actual expected accumulated observables. -/
theorem puncturedChart_timeIntegral_of_observedLaw
    {E H : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure C(PositiveTime,H)) [IsFiniteMeasure P]
    (read : C(H,E)) {V : Set E} (hV : IsOpen V) (f : E → ℝ) (hf : Measurable f)
    (T : ℝ) :
    let ν := volume.restrict (Ioc 0 T)
    let F (p : C(PositiveTime,H)) := read.comp p
    let W₀ (t : ℝ) (p : C(PositiveTime,E)) :=
      (puncturedChartSurvivalReal (ContinuousMap.id E) V t).indicator
        (fun q => f (q (positiveTimeOfReal t))) p
    let W (t : ℝ) (p : C(PositiveTime,H)) :=
      (puncturedChartSurvivalReal read V t).indicator
        (fun q => f (read (q (positiveTimeOfReal t)))) p
    Integrable (fun q : ℝ × C(PositiveTime,E) => W₀ q.1 q.2) (ν.prod (P.map F)) →
      Integrable (fun q : ℝ × C(PositiveTime,H) => W q.1 q.2) (ν.prod P) ∧
      Integrable (fun p => ∫ t in Ioc 0 T, W t p) P ∧
      (∫ p, (∫ t in Ioc 0 T, W t p) ∂P) =
        ∫ q, (∫ t in Ioc 0 T, W₀ t q) ∂P.map F := by
  intro ν F W₀ W hInt
  have hF : Measurable F := (read.continuous_postcomp (X := PositiveTime)).measurable
  let G : ℝ × C(PositiveTime,H) → ℝ × C(PositiveTime,E) := Prod.map id F
  have hG : Measurable G := measurable_id.prodMap hF
  have hW₀ : Measurable (fun q : ℝ × C(PositiveTime,E) => W₀ q.1 q.2) := by
    change Measurable ({q : ℝ × C(PositiveTime,E) |
      q.2 ∈ puncturedChartSurvivalReal (ContinuousMap.id E) V q.1}.indicator
        (fun q => f (q.2 (positiveTimeOfReal q.1))))
    exact (hf.comp (measurable_positiveTime_eval.comp
      ((measurable_positiveTimeOfReal.comp measurable_fst).prodMk measurable_snd))).indicator
        (measurableSet_puncturedChartSurvivalReal (ContinuousMap.id E) hV)
  let : IsFiniteMeasure (P.map F) := Measure.isFiniteMeasure_map P F
  have hProduct : (ν.prod P).map G = ν.prod (P.map F) := by
    rw [show G = Prod.map id F from rfl,← Measure.map_prod_map ν P measurable_id hF,Measure.map_id]
  have hMask (t : ℝ) (p : C(PositiveTime,H)) :
      p ∈ puncturedChartSurvivalReal read V t ↔
        F p ∈ puncturedChartSurvivalReal (ContinuousMap.id E) V t := by
    rfl
  have hVal (t : ℝ) (p : C(PositiveTime,H)) : W t p = W₀ t (F p) := by
    by_cases hp : p ∈ puncturedChartSurvivalReal read V t
    · rw [show W t = (puncturedChartSurvivalReal read V t).indicator _ from rfl,
        show W₀ t = (puncturedChartSurvivalReal (ContinuousMap.id E) V t).indicator _ from rfl,
        indicator_of_mem hp, indicator_of_mem ((hMask t p).mp hp)]
      rfl
    · rw [show W t = (puncturedChartSurvivalReal read V t).indicator _ from rfl,
        show W₀ t = (puncturedChartSurvivalReal (ContinuousMap.id E) V t).indicator _ from rfl,
        indicator_of_notMem hp, indicator_of_notMem (mt (hMask t p).mpr hp)]
  have hPull :
      Integrable (fun q : ℝ × C(PositiveTime,H) => W q.1 q.2) (ν.prod P) := by
    have h := (integrable_map_measure hW₀.aestronglyMeasurable hG.aemeasurable).mp (hProduct.symm ▸ hInt)
    exact h.congr (Eventually.of_forall fun q => (hVal q.1 q.2).symm)
  refine ⟨hPull,hPull.integral_prod_right,?_⟩
  have hPath := hInt.integral_prod_right
  rw [integral_map hF.aemeasurable hPath.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => integral_congr_ae (Eventually.of_forall fun t => hVal t p)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
