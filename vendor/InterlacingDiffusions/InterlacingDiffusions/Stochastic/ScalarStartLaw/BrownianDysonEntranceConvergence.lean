module

public import InterlacingDiffusions.Analysis.BrownianEntranceLimit
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Identify the law of a physical coincident-start observation from a
common-space limit of strict Dyson observations. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw


/-- The entrance limit also applies to random strict starts whose laws
concentrate in every neighborhood of the given common point. -/
theorem tendsto_integral_gaussianDyson_mixture_coalescence
    {α : Type*} {l : Filter α} {n : ℕ} (c : ℝ) (t : PositiveBrownianTime)
    (ν : α → Measure (StrictY n)) [∀ a, IsProbabilityMeasure (ν a)]
    (hν : ∀ U ∈ 𝓝 (fun _ : Fin n => c),
      ∀ᶠ a in l, ∀ᵐ z ∂ν a, z.val ∈ U)
    {f : StrictY n → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Tendsto (fun a => ∫ y, f y ∂(gaussianDyson n t.val ∘ₘ ν a)) l
      (𝓝 (∫ y, f y ∂translatedBrownianEntranceMeasure n c t)) := by
  let κ := gaussianDyson n t.val
  let d := ∫ y, f y ∂translatedBrownianEntranceMeasure n c t
  let e (z : StrictY n) := ∫ y, f y ∂κ z
  have hem : Measurable e := hf.stronglyMeasurable.integral_kernel.measurable
  have h : Tendsto e (comap (Subtype.val : StrictY n → Fin n → ℝ) (𝓝 fun _ => c)) (𝓝 d) :=
    tendsto_integral_gaussianDyson_coalescence c t id map_comap_le hf hC
  have he (a : α) : (∫ y, f y ∂(κ ∘ₘ ν a)) - d = ∫ z, (e z - d) ∂ν a := by
    have hκ : Integrable f (κ ∘ₘ ν a) := Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC y)
    have hνe : Integrable e (ν a) := by
      apply Integrable.of_bound hem.aestronglyMeasurable C
      refine Eventually.of_forall fun z => ?_
      simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, mul_one] using
        norm_integral_le_of_norm_le_const (μ := κ z) (f := f)
          (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hC y)
    rw [integral_sub hνe (integrable_const d), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    congr 1
    rw [Measure.comp_eq_comp_const_apply (κ := κ) (μ := ν a)]
    apply Kernel.integral_comp
    simpa only [← Measure.comp_eq_comp_const_apply (κ := κ) (μ := ν a)] using hκ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : {z | dist (e z) d < ε / 2} ∈
      comap (Subtype.val : StrictY n → Fin n → ℝ) (𝓝 fun _ => c) :=
    Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε)
  obtain ⟨U, hU, hsub⟩ := mem_comap.mp hε'
  filter_upwards [hν U hU] with a ha
  rw [Real.dist_eq, he]
  have hb : ∀ᵐ z ∂ν a, ‖e z - d‖ ≤ ε / 2 := ha.mono fun z hz => by
    change dist (e z) d ≤ ε / 2
    exact le_of_lt (hsub hz)
  have hE := norm_integral_le_of_norm_le_const hb
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at hE
  exact hE.trans_lt (half_lt_self hε)

/-- A physical observation which is the almost-sure limit of the strict
Dyson observations has the actual translated entrance law. -/
theorem hasLaw_brownianEntrance_of_approximation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (c : ℝ) (t : PositiveBrownianTime)
    (z : ℕ → StrictY n) (hz : Tendsto (fun k => (z k).val) atTop (𝓝 (fun _ => c)))
    (X : Ω → Fin n → ℝ) (hX : Measurable X)
    (Y : ℕ → Ω → StrictY n) (hY : ∀ k, HasLaw (Y k) (gaussianDyson n t.val (z k)) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => (Y k ω).val) atTop (𝓝 (X ω))) :
    HasLaw X ((translatedBrownianEntranceMeasure n c t).map Subtype.val) P := by
  refine ⟨hX.aemeasurable, ?_⟩
  have hMeas : Measurable (Subtype.val : StrictY n → Fin n → ℝ) := measurable_subtype_coe
  let : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((translatedBrownianEntranceMeasure n c t).map
      (Subtype.val : StrictY n → Fin n → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).mpr inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hX.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hMeas.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hDCT : Tendsto (fun k => ∫ ω, f (Y k ω).val ∂P) atTop (𝓝 (∫ ω, f (X ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖f‖)
    · intro k
      exact (f.continuous.measurable.comp_aemeasurable
        (hMeas.comp_aemeasurable (hY k).aemeasurable)).aestronglyMeasurable
    · exact integrable_const _
    · intro _
      exact Eventually.of_forall fun ω => f.norm_coe_le_norm _
    · filter_upwards [hlim] with ω hω
      exact f.continuous.continuousAt.tendsto.comp hω
  have hfC : Measurable (fun y : StrictY n => f y.val) := f.continuous.measurable.comp hMeas
  have hDyson := tendsto_integral_gaussianDyson_coalescence c t z hz hfC (fun y => by
    simpa only [← Real.norm_eq_abs] using f.norm_coe_le_norm y.val)
  have hEq (k : ℕ) : (∫ y, f y.val ∂gaussianDyson n t.val (z k)) =
      ∫ ω, f (Y k ω).val ∂P := by
    rw [← (hY k).map_eq, integral_map (hY k).aemeasurable hfC.aestronglyMeasurable]
  exact tendsto_nhds_unique hDCT (hDyson.congr' (Eventually.of_forall hEq))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
