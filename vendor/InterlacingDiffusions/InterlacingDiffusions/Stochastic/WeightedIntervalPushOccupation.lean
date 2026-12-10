module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushBayes

/-! A single majorant on the observation horizon dominates occupations at
all shorter original stopping times. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- A jointly measurable nonnegative cost on a stopped prefix is
integrable in mean when dominated by one product-integrable majorant.
The almost-everywhere comparison tolerates the exit endpoint itself. -/
theorem integrable_stopped_occupation_le_of_majorant
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (ρ : Ω → ℝ≥0) (hρ : Measurable ρ) (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    (c : ℝ → Ω → ℝ) (hc : Measurable (Function.uncurry c))
    (M : ℝ × Ω → ℝ) (hM : Measurable M) (hM₀ : ∀ q, 0 ≤ M q)
    (hMI : Integrable M ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod Q))
    (hDom : ∀ᵐ ω ∂Q, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)),
      0 ≤ c r ω ∧ c r ω ≤ M (r,ω)) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c r ω) Q ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c r ω) ∂Q) ≤
      ∫ q, M q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod Q) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (T : ℝ))
  let A := {q : ℝ × Ω | q.1 ∈ Ioc (0 : ℝ) (ρ q.2 : ℝ)}
  let f := A.indicator (Function.uncurry c)
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst
        (NNReal.continuous_coe.measurable.comp (hρ.comp measurable_snd)))
  have hfm : Measurable f := hc.indicator hAm
  have hPath : ∀ᵐ ω ∂Q, ∀ᵐ r ∂μ, 0 ≤ f (r,ω) ∧ f (r,ω) ≤ M (r,ω) := by
    filter_upwards [hDom] with ω hω
    have h := (ae_restrict_iff' measurableSet_Ioc).mp hω
    filter_upwards [ae_restrict_of_ae h] with r hr
    by_cases ha : r ∈ Ioc (0 : ℝ) (ρ ω : ℝ)
    · simpa only [f,indicator_of_mem (show (r,ω) ∈ A from ha),Function.uncurry_apply_pair]
        using hr ha
    · simp only [f,indicator_of_notMem (show (r,ω) ∉ A from ha)]
      exact ⟨le_rfl,hM₀ _⟩
  have hSet : MeasurableSet {q : ℝ × Ω | 0 ≤ f q ∧ f q ≤ M q} :=
    (measurableSet_le measurable_const hfm).inter (measurableSet_le hfm hM)
  have hPoint : ∀ᵐ q ∂μ.prod Q, 0 ≤ f q ∧ f q ≤ M q :=
    (Measure.ae_prod_iff_ae_ae hSet).mpr ((Measure.ae_ae_comm hSet).mpr hPath)
  have hfi : Integrable f (μ.prod Q) :=
    hMI.mono_nonneg hfm.aestronglyMeasurable (hPoint.mono fun _ h => h.1)
      (hPoint.mono fun _ h => h.2)
  have hEq (ω : Ω) : (∫ r, f (r,ω) ∂μ) = ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c r ω := by
    change (∫ r in Ioc (0 : ℝ) (T : ℝ), (Ioc (0 : ℝ) (ρ ω : ℝ)).indicator
      (fun s => c s ω) r) = _
    simp only [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc,max_self,min_eq_left (show (ρ ω : ℝ) ≤ (T : ℝ) from hρT ω)]
  refine ⟨by simpa only [hEq] using hfi.integral_prod_right,?_⟩
  simp_rw [← hEq]
  rw [← integral_prod_symm f hfi]
  exact integral_mono_ae hfi hMI (hPoint.mono fun _ h => h.2)

end InterlacingDiffusions.Stochastic
