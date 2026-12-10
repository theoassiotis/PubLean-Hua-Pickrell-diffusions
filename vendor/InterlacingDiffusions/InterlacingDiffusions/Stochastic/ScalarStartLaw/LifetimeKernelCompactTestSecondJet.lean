module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelCompactTestJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeUniformTimeLaw

/-! The scalar generator identifies the second small-time derivative of
an interior compact test without any additional coefficient smoothness. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "ν" => scalarSpeedMeasure a b I c k
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "A" => actualKernelL2Action F R hNull hc hk
local notation "L" => scalarDiffusionGenerator a b

include R in
private lemma continuous_generator_compactTest
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) :
    Continuous (L f) ∧ HasCompactSupport (L f) := by
  have hZero (x : ℝ) (hx : x ∉ tsupport f) : L f x = 0 := by
    unfold scalarDiffusionGenerator
    have hx' : x ∉ tsupport (deriv f) := fun h => hx (tsupport_deriv_subset h)
    rw [deriv_of_notMem_tsupport hx, deriv_of_notMem_tsupport hx',mul_zero,mul_zero,add_zero]
  have hSecond : Continuous (deriv (deriv f)) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hf.continuous_iteratedDeriv (m := 2) le_rfl
  have hC : ContinuousOn (L f) I :=
    (R.diffusion.continuousOn.mul hSecond.continuousOn).add
      (R.drift.mul (hf.continuous_deriv (by norm_num)).continuousOn)
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ I
    · exact (hC x hx).continuousAt (R.isOpen.mem_nhds hx)
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr_of_eventuallyEq
      have hx' : x ∉ tsupport f := fun h => hx (hKI h)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with z hz using hZero z hz
  · apply hK.of_isClosed_subset isClosed_closure
    exact closure_minimal (fun x hx => by by_contra he; exact hx (hZero x he)) isClosed_closure

/-- Continuous compact tests of an actual scalar row have their usual
pointwise initial trace. -/
theorem tendsto_realTimeKernel_integral_compactTest
    (f : ℝ → ℝ) (hf : Continuous f) (hK : HasCompactSupport f) (x : I) :
    Tendsto (fun t : ℝ => ∫ y, f y ∂F.realTimeKernel R t.toNNReal x.val)
      (𝓝[Ioi 0] 0) (𝓝 (f x.val)) := by
  have hZero : ∀ y ∉ tsupport f, f y = 0 := fun _ hy =>
    notMem_support.mp (fun h => hy (subset_closure h))
  obtain ⟨M,hBound⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hB (y : ℝ) : ‖f y‖ ≤ max 0 M := by
    by_cases hy : y ∈ tsupport f
    · exact (hBound y hy).trans (le_max_right _ _)
    · rw [hZero y hy,norm_zero]
      exact le_max_left _ _
  have hT : Tendsto Real.toNNReal (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [Real.toNNReal_zero] using
      continuous_real_toNNReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  exact (F.realTimeKernel_integral_tendsto_at_zero R x f hf.measurable hf.continuousAt
    (max 0 M) (le_max_left _ _) hB).comp hT

/-- The pointwise backward time derivative of an interior compact test
is the action on its scalar generator. -/
theorem actualKernelL2Action_time_deriv_eq_action_of_graph
    {t : ℝ} (ht : 0 < t) {J K : Lp ℂ 2 ν}
    (hGraph : (deriv (fun r : ℝ => actualLifetimeL2Operator F R
      (fun N _ hN => hNull N hN) hc hk r.toNNReal) t) J =
      actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk t.toNNReal K) :
    EqOn (fun x => deriv (fun r => A r x J) t) (fun x => A t x K) I := by
  have hd := actualKernelL2Action_time_deriv_ae F R hNull hc hk ht J
  rw [hGraph] at hd
  have he := hd.trans (actualKernelL2Action_ae F R hNull hc hk ht K).symm
  have hAC := volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk
  exact Measure.eqOn_open_of_ae_eq (he.filter_mono hAC.ae_le) R.isOpen
    (actualKernelL2Action_time_deriv_continuousOn F R hNull hc hk ht J)
    (actualKernelL2Action_continuousOn F R hNull hc hk ht K)

set_option maxHeartbeats 1200000 in
/-- The second starting derivative of the tested source density recovers
the second derivative of the compact C² test as time decreases to zero. -/
theorem actualLifetimeRegularDensity_integral_compactTest_tendsto_second_deriv
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I)
    {x : ℝ} (hx : x ∈ I) :
    Tendsto (fun t : ℝ => ∫ y, f y * deriv (deriv (fun z => p t z y)) x)
      (𝓝[Ioi 0] 0) (𝓝 (deriv (deriv f) x)) := by
  obtain ⟨J,K,hJ,hKRep,hG⟩ := exists_actualLifetimeL2Operator_compactTest_graph F R hNull hc hk f hf hK hKI
  have hPos : ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 < t := (self_mem_nhdsWithin : Ioi 0 ∈ 𝓝[Ioi (0:ℝ)] 0)
  have hGenerator := continuous_generator_compactTest R f hf hK hKI
  have hTime : Tendsto (fun t : ℝ => (deriv (fun r => A r x J) t).re) (𝓝[Ioi 0] 0) (𝓝 (L f x)) := by
    refine (tendsto_realTimeKernel_integral_compactTest F R (L f) hGenerator.1 hGenerator.2
      ⟨x,hx⟩).congr' ?_
    filter_upwards [hPos] with t ht
    have he : deriv (fun r => A r x J) t = A t x K :=
      actualKernelL2Action_time_deriv_eq_action_of_graph F R hNull hc hk ht (hG t ht) hx
    rw [he,
      actualKernelL2Action_eq_evaluation F R hNull hc hk ht hx,
      actualKernelL2Evaluation_apply_of_ae_eq F R hNull hc hk ⟨x,hx⟩ (Real.toNNReal_pos.mpr ht)
        K (fun y => (L f y : ℂ)) hKRep, integral_complex_ofReal,Complex.ofReal_re]
  have hD₁ := (actualLifetimeRegularDensity_integral_compactTest_tendsto_value_deriv
    F R hNull hc hk f hf hK hKI hx).2
  have hLimit := (hTime.sub (hD₁.const_mul (b x))).div_const (a x)
  have hAtZero : (L f x - b x * deriv f x) / a x = deriv (deriv f) x := by
    unfold scalarDiffusionGenerator
    field_simp [(R.positive x hx).ne']
    ring
  rw [hAtZero] at hLimit
  apply hLimit.congr'
  filter_upwards [hPos] with t ht
  let U (z : ℝ) := ∫ y, f y * p t z y
  have hEq : U =ᶠ[𝓝 x] (fun z => (A t z J).re) := by
    filter_upwards [R.isOpen.mem_nhds hx] with z hz using
      (actualKernelL2Action_re_eq_integral_density F R hNull hc hk ht hz J f hJ).symm
  have hD := actualLifetimeRegularDensity_integral_compactTest_derivatives F R hNull hc hk
    hK hKI f hf.continuous.continuousOn subset_closure ht
  have hD₁' : deriv U x = ∫ y, f y * deriv (fun z => p t z y) x := (hD.1 x hx).deriv
  have hD₂' : deriv (deriv U) x = ∫ y, f y * deriv (deriv (fun z => p t z y)) x := (hD.2 x hx).deriv
  have hE := (actualKernelL2Action_backward F R hNull hc hk J ht).2 hx
  change L (fun z => (A t z J).re) x = (deriv (fun r => A r x J) t).re at hE
  have hEq₁ := hEq.deriv_eq
  have hEq₂ := hEq.deriv.deriv_eq
  rw [← hE, scalarDiffusionGenerator, ← hEq₁, ← hEq₂, ← hD₁', ← hD₂']
  field_simp [(R.positive x hx).ne']
  ring

/-- The actual scalar density has the initial compact-test jet property
through order two under the source regularity. -/
theorem actualLifetimeRegularDensity_compactTest_iteratedDeriv_le_two
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I)
    {x : ℝ} (hx : x ∈ I) {i : ℕ} (hi : i ≤ 2) :
    (∀ t > 0, Integrable (fun y => iteratedDeriv i (fun z => p t z y) x * f y) volume) ∧
    Tendsto (fun t : ℝ => ∫ y, iteratedDeriv i (fun z => p t z y) x * f y)
      (𝓝[Ioi 0] 0) (𝓝 (iteratedDeriv i f x)) := by
  have hInt (t : ℝ) (ht : 0 < t) : Integrable
      (fun y => iteratedDeriv i (fun z => p t z y) x * f y) volume := by
    have hCont₀ : ContinuousOn (p t x) I := by
      intro y hy
      let e₀ (z : ℝ) : ℝ × ℝ × ℝ := (t,x,z)
      have he₀ : Continuous e₀ := continuous_const.prodMk (continuous_const.prodMk continuous_id)
      have hp := actualLifetimeRegularDensityReal_continuousAt F R hNull hc hk
        (z := e₀ y) ht hx hy
      exact (hp.comp (he₀.continuousAt (x := y))).continuousWithinAt
    let e (y : ℝ) : (ℝ × ℝ) × ℝ := ((t,y),x)
    have he : Continuous e := (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hm : MapsTo e I ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := fun _ hy => ⟨⟨ht,hy⟩,hx⟩
    obtain ⟨h₁,h₂⟩ := actualLifetimeRegularDensityReal_joint_start_derivs F R hNull hc hk
    have hCont₁ : ContinuousOn (fun y => deriv (fun z => p t z y) x) I := by
      simpa only [Function.comp_def,e] using h₁.comp (f := e) he.continuousOn hm
    have hCont₂ : ContinuousOn (fun y => deriv (deriv (fun z => p t z y)) x) I := by
      simpa only [Function.comp_def,e] using h₂.comp (f := e) he.continuousOn hm
    have hCont : ContinuousOn (fun y => iteratedDeriv i (fun z => p t z y) x) I := by
      interval_cases i
      · simpa only [iteratedDeriv_zero] using hCont₀
      · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hCont₁
      · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hCont₂
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport f) ?_).mp
      (((hCont.mono hKI).mul hf.continuous.continuousOn).integrableOn_compact hK)
    intro y hy
    by_contra hn
    have hf₀ : f y = 0 := notMem_support.mp fun h => hn (subset_closure h)
    exact hy (by simp [hf₀])
  refine ⟨hInt,?_⟩
  have hFirst := actualLifetimeRegularDensity_integral_compactTest_tendsto_value_deriv F R hNull hc hk
    f hf hK hKI hx
  interval_cases i
  · simpa only [iteratedDeriv_zero,mul_comm] using hFirst.1
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,mul_comm] using hFirst.2
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,mul_comm] using
      actualLifetimeRegularDensity_integral_compactTest_tendsto_second_deriv F R hNull hc hk f hf hK hKI hx

end InterlacingDiffusions.Stochastic.ScalarStartLaw
