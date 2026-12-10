module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelCompactTestGraph
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJets
public import InterlacingDiffusions.Analysis.C12IntegralOn

/-! Compact terminal tests against the canonical killed scalar density. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
set_option backward.isDefEq.respectTransparency false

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

/-- The continuous representative is the Lebesgue action of the actual
positive-time density on a prescribed terminal representative. -/
theorem actualKernelL2Action_re_eq_integral_density {t x : ℝ} (ht : 0 < t) (hx : x ∈ I)
    (J : Lp ℂ 2 ν) (f : ℝ → ℝ) (hJ : (fun y => J y) =ᵐ[ν] fun y => (f y : ℂ)) :
    (A t x J).re = ∫ y, f y * p t x y := by
  let X : I := ⟨x,hx⟩
  let T := t.toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr ht
  obtain ⟨hRow,hNonneg,_,_⟩ := actualLifetimeRegularDensity_properties F R hNull hc hk hT
  rw [actualKernelL2Action_eq_evaluation F R hNull hc hk ht hx,
    actualKernelL2Evaluation_apply_of_ae_eq F R hNull hc hk X hT J (fun y => (f y : ℂ)) hJ,
    integral_complex_ofReal,Complex.ofReal_re]
  change (∫ y, f y ∂F.realTimeKernel R T X.val) = _
  rw [show F.realTimeKernel R T X.val = F.kernel R (X,T) from
    F.realStartKernel_apply_of_mem R (X.val,T) X.property,(hRow X).2]
  rw [integral_withDensity_eq_integral_toReal_smul₀
    ((hRow X).1.aemeasurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change (ENNReal.ofReal (p t x y)).toReal • f y = f y * p t x y
    have hp : 0 ≤ p t x y := hNonneg X y
    rw [ENNReal.toReal_ofReal hp, smul_eq_mul, mul_comm]

private lemma integral_compactTest_eq_subtype {K : Set ℝ} (hK : MeasurableSet K)
    {f : ℝ → ℝ} (hSupport : Function.support f ⊆ K) (g : ℝ → ℝ) :
    (∫ y : K, f y.val * g y.val ∂(volume.comap Subtype.val)) = ∫ y, f y * g y := by
  rw [integral_subtype_comap hK (fun y => f y * g y)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hZero : f y = 0 := notMem_support.mp (fun h => hy (hSupport h))
  rw [hZero,zero_mul]

private lemma compactTest_integral_hasDerivAt
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K)
    {f : ℝ → ℝ} (hf : ContinuousOn f K) (hSupport : Function.support f ⊆ K)
    {g g' : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (uncurry g) (I ×ˢ K))
    (hg' : ContinuousOn (uncurry g') (I ×ˢ K))
    (hD : ∀ x ∈ I, ∀ y ∈ K, HasDerivAt (fun z => g z y) (g' x y) x)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun z => ∫ y, f y * g z y) (∫ y, f y * g' x y) x := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μ : Measure K := volume.comap Subtype.val
  let _ : IsFiniteMeasure μ := Analysis.isFiniteMeasure_compactSubtype volume hK
  let e (w : ℝ × K) : ℝ × ℝ := (w.1,w.2.val)
  have he : Continuous e := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hMaps : MapsTo e (I ×ˢ univ) (I ×ˢ K) := fun q hq => ⟨hq.1,q.2.property⟩
  have hF : Continuous (fun q : ℝ × K => f q.2.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_snd
  let v (z : ℝ) (y : K) := f y.val * g z y.val
  let v' (z : ℝ) (y : K) := f y.val * g' z y.val
  have hV : ContinuousOn (uncurry v) (I ×ˢ univ) :=
    hF.continuousOn.mul (hg.comp he.continuousOn hMaps)
  have hV' : ContinuousOn (uncurry v') (I ×ˢ univ) :=
    hF.continuousOn.mul (hg'.comp he.continuousOn hMaps)
  have h := Analysis.CompactParametricIntegral.hasDerivAt_integral (f := v) (df := v') μ hI hV hV'
    (fun z hz y => (hD z hz y.val y.property).const_mul (f y.val)) hx
  have hEq : (fun z => ∫ y, v z y ∂μ) = fun z => ∫ y, f y * g z y :=
    funext fun z => integral_compactTest_eq_subtype hK.measurableSet hSupport (g z)
  have hEq' : (∫ y, v' x y ∂μ) = ∫ y, f y * g' x y :=
    integral_compactTest_eq_subtype hK.measurableSet hSupport (g' x)
  simpa only [hEq,hEq'] using h

set_option maxHeartbeats 900000 in
/-- Both starting derivatives of the actual density can be integrated
against an interior continuous compact test. -/
theorem actualLifetimeRegularDensity_integral_compactTest_derivatives
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (f : ℝ → ℝ)
    (hf : ContinuousOn f K) (hSupport : Function.support f ⊆ K) {t : ℝ} (ht : 0 < t) :
    let u (x : ℝ) := ∫ y, f y * p t x y
    (∀ x ∈ I, HasDerivAt u (∫ y, f y * deriv (fun z => p t z y) x) x) ∧
    (∀ x ∈ I, HasDerivAt (deriv u) (∫ y, f y * deriv (deriv (fun z => p t z y)) x) x) := by
  let g (x y : ℝ) := p t x y
  let g₁ (x y : ℝ) := deriv (fun z => p t z y) x
  let g₂ (x y : ℝ) := deriv (deriv (fun z => p t z y)) x
  have hG : ContinuousOn (uncurry g) (I ×ˢ K) := by
    intro w hw
    let e (z : ℝ × ℝ) : ℝ × ℝ × ℝ := (t,z.1,z.2)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hh := actualLifetimeRegularDensityReal_continuousAt F R hNull hc hk
      (z := e w) ht hw.1 (hKI hw.2)
    exact (hh.comp (he.continuousAt (x := w))).continuousWithinAt
  let e (w : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((t,w.2),w.1)
  have he : Continuous e := (continuous_const.prodMk continuous_snd).prodMk continuous_fst
  have hMaps : MapsTo e (I ×ˢ K) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) :=
    fun q hq => ⟨⟨ht,hKI hq.2⟩,hq.1⟩
  obtain ⟨hJ₁,hJ₂⟩ := actualLifetimeRegularDensityReal_joint_start_derivs F R hNull hc hk
  have hG₁ : ContinuousOn (uncurry g₁) (I ×ˢ K) := by
    have h := hJ₁.comp (f := e) he.continuousOn hMaps
    change ContinuousOn (fun q : ℝ × ℝ => g₁ q.1 q.2) (I ×ˢ K)
    simpa only [Function.comp_def,e,g₁] using h
  have hG₂ : ContinuousOn (uncurry g₂) (I ×ˢ K) := by
    have h := hJ₂.comp (f := e) he.continuousOn hMaps
    change ContinuousOn (fun q : ℝ × ℝ => g₂ q.1 q.2) (I ×ˢ K)
    simpa only [Function.comp_def,e,g₂] using h
  have hD (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ K) :
      HasDerivAt (fun z => g z y) (g₁ x y) x := by
    have hP := (actualLifetimeRegularDensityReal_backward F R hNull hc hk ⟨y,hKI hy⟩ ht).1
    exact ((hP.differentiableOn (by norm_num) x hx).differentiableAt
      (R.isOpen.mem_nhds hx)).hasDerivAt
  have hD₁ (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ K) :
      HasDerivAt (fun z => g₁ z y) (g₂ x y) x := by
    have hP := (actualLifetimeRegularDensityReal_backward F R hNull hc hk ⟨y,hKI hy⟩ ht).1
    have hP₁ : ContDiffAt ℝ 1 (deriv (fun z => p t z y)) x :=
      (hP.contDiffAt (R.isOpen.mem_nhds hx)).derivWithin (by norm_num)
    have hP₁' : DifferentiableAt ℝ (deriv (fun z => p t z y)) x := hP₁.differentiableAt (by norm_num)
    exact hP₁'.hasDerivAt
  have hh (x : ℝ) (hx : x ∈ I) := compactTest_integral_hasDerivAt R.isOpen hK hf hSupport
    (g := g) (g' := g₁) hG hG₁ hD hx
  refine ⟨hh,?_⟩
  intro x hx
  have hd := compactTest_integral_hasDerivAt R.isOpen hK hf hSupport (g := g₁) (g' := g₂) hG₁ hG₂ hD₁ hx
  apply hd.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds hx] with z hz using (hh z hz).deriv

/-- The first two scalar jet actions of the source density tend to the
value and first derivative of the terminal test. -/
theorem actualLifetimeRegularDensity_integral_compactTest_tendsto_value_deriv
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I)
    {x : ℝ} (hx : x ∈ I) :
    Tendsto (fun t : ℝ => ∫ y, f y * p t x y) (𝓝[Ioi 0] 0) (𝓝 (f x)) ∧
    Tendsto (fun t : ℝ => ∫ y, f y * deriv (fun z => p t z y) x)
      (𝓝[Ioi 0] 0) (𝓝 (deriv f x)) := by
  obtain ⟨J,hJ,hLimit⟩ := compactTest_actualKernelL2Action_tendsto_value_deriv F R hNull hc hk f hf hK hKI
  have hPos : ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 < t := (self_mem_nhdsWithin : Ioi 0 ∈ 𝓝[Ioi (0:ℝ)] 0)
  refine ⟨(hLimit x hx).1.congr' (hPos.mono fun t ht =>
    actualKernelL2Action_re_eq_integral_density F R hNull hc hk ht hx J f hJ),?_⟩
  apply (hLimit x hx).2.congr'
  filter_upwards [hPos] with t ht
  have hD := (actualLifetimeRegularDensity_integral_compactTest_derivatives F R hNull hc hk
    hK hKI f hf.continuous.continuousOn subset_closure ht).1 x hx
  have hEq : (fun z => ∫ y, f y * p t z y) =ᶠ[𝓝 x] fun z => (A t z J).re := by
    filter_upwards [R.isOpen.mem_nhds hx] with z hz using
      (actualKernelL2Action_re_eq_integral_density F R hNull hc hk ht hz J f hJ).symm
  exact (hD.congr_of_eventuallyEq hEq.symm).deriv

end InterlacingDiffusions.Stochastic.ScalarStartLaw
