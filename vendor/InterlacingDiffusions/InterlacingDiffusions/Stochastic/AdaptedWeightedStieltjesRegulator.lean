module

public import InterlacingDiffusions.Reflection.WeightedStieltjesRegulator
public import InterlacingDiffusions.Stochastic.RegulatorAdapted
public import InterlacingDiffusions.Stochastic.FullMeasureTrace

/-! Adaptation of the actual primitive of an individual weighted regulator. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic

open Reflection

/-- A nonnegative adapted weight gives an adapted increasing Stieltjes
regulator. On one common full event this is the actual weighted primitive
at every time, and its measure is the original regulator measure with the
literal weight. -/
theorem exists_adapted_weightedStieltjesRegulator
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 m)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (k : Ω → StieltjesFunction ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hk : StronglyAdapted ℱ (fun t ω => k ω t)) (hw : StronglyAdapted ℱ w)
    (hkc : ∀ᵐ ω ∂P, Continuous (k ω))
    (hwc : ∀ᵐ ω ∂P, Continuous (fun t => w t ω))
    (hw₀ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ w t ω) :
    ∃ K : Ω → StieltjesFunction ℝ≥0,
      (∀ ω, Continuous (K ω)) ∧ (∀ ω, K ω 0 = 0) ∧
      StronglyAdapted ℱ (fun t ω => K ω t) ∧
      ∀ᵐ ω ∂P, (∀ t, K ω t = stieltjesPrimitive (k ω) (fun r => w r ω) t) ∧
        (K ω).measure = (k ω).measure.withDensity (fun t => ENNReal.ofReal (w t ω)) := by
  classical
  obtain ⟨G,hG,hfull,hGdata⟩ := exists_measurable_full_set (hkc.and (hwc.and hw₀))
  have hG₀ : MeasurableSet[ℱ 0] G := by
    have hGc : MeasurableSet[ℱ 0] Gᶜ := hNull _ hG.compl (ae_iff.mp hfull)
    simpa only [compl_compl] using hGc.compl
  let K (ω : Ω) : StieltjesFunction ℝ≥0 :=
    if h : ω ∈ G then
      weightedStieltjesRegulator (k ω) (hGdata ω h).1 _ (hGdata ω h).2.1 (hGdata ω h).2.2
    else 0
  refine ⟨K,?_,?_,?_,?_⟩
  · intro ω
    by_cases hω : ω ∈ G
    · simpa only [K,dite_eq_left hω] using continuous_weightedStieltjesRegulator
        (k ω) (hGdata ω hω).1 _ (hGdata ω hω).2.1 (hGdata ω hω).2.2
    · change Continuous (fun t => K ω t)
      simpa only [K,dite_eq_right hω,StieltjesFunction.zero_apply] using
        (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  · intro ω
    by_cases hω : ω ∈ G <;> simp [K,hω]
  · intro T
    let : MeasurableSpace Ω := ℱ T
    let f (j : ℕ) := G.indicator (signedStieltjesMeshSum k (fun _ => 0) w T j)
    have hM (j : ℕ) : StronglyMeasurable (f j) :=
      (stronglyMeasurable_signedStieltjesMeshSum_of_adapted ℱ k (fun _ => 0) w hw.adapted
        (by simpa only [StieltjesFunction.zero_apply,sub_zero] using hk.adapted) T j).indicator
        (ℱ.mono zero_le G hG₀)
    refine stronglyMeasurable_of_tendsto atTop hM (tendsto_pi_nhds.mpr fun ω => ?_)
    by_cases hω : ω ∈ G
    · have h := tendsto_uniformStieltjesNetSum (k ω) (0 : StieltjesFunction ℝ≥0)
        (hGdata ω hω).1 (by
          change Continuous (fun t : ℝ≥0 => (0 : StieltjesFunction ℝ≥0) t)
          simp only [StieltjesFunction.zero_apply,continuous_const]) ((hGdata ω hω).2.1.continuousOn) (T := T)
      simpa only [f,indicator_of_mem hω,K,dite_eq_left hω,weightedStieltjesRegulator_apply,
        signedStieltjesMeshSum,uniformStieltjesSum,StieltjesFunction.zero_apply,StieltjesFunction.measure_zero,
        Measure.restrict_zero,integral_zero_measure,sub_zero,stieltjesPrimitive] using h
    · simpa only [f,indicator_of_notMem hω,K,dite_eq_right hω,StieltjesFunction.zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · filter_upwards [hfull] with ω hω
    simp only [K,dite_eq_left hω,weightedStieltjesRegulator_apply,forall_const,true_and]
    exact weightedStieltjesRegulator_measure
      (k ω) (hGdata ω hω).1 _ (hGdata ω hω).2.1 (hGdata ω hω).2.2

end InterlacingDiffusions.Stochastic
