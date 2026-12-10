module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralEigenpairDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralEndpointFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConservativeLifetimeDynkin
public import InterlacingDiffusions.Stochastic.FellerEndpoint
import InterlacingDiffusions.Stochastic.FellerNonarrival

/-! Conservative finite-speed eigenfunctions have zero endpoint scale
flux. The kernel step uses actual bounded-test Dynkin and detailed
balance. Both inaccessible ends are supplied by the existing Feller
nonarrival theorem on the genuine lifetime diffusion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

set_option maxHeartbeats 900000 in
/-- Both signed speed-tail formulas in the conservative finite-speed
setting. The bounded-test Dynkin premise is the actual probabilistic
identity for smooth steps, with no eigenfunction-domain premise. -/
theorem scaleFlux_tails_of_conservative_transition_eigenfunction
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hSpeedFinite : scalarSpeedMeasure a b I c k univ < ⊤)
    (K : Kernel (ℝ × ℝ≥0) ℝ) (hMass : ∀ q, K q univ ≤ 1)
    (hConservative : ∀ᵐ x ∂scalarSpeedMeasure a b I c k, K (x,1) univ = 1)
    (hRev : ∀ t, Measure.map Prod.swap
      (scalarSpeedMeasure a b I c k ⊗ₘ scalarTimeSliceKernel K t) =
        scalarSpeedMeasure a b I c k ⊗ₘ scalarTimeSliceKernel K t)
    (hDynkin : ∀ p q : ℝ, p < q → Icc p q ⊆ I →
      ∀ᵐ x ∂scalarSpeedMeasure a b I c k,
        (∫ y, scalarSmoothStep p q y ∂K (x,1)) - scalarSmoothStep p q x =
          ∫ s in Ioc (0 : ℝ) 1, ∫ y,
            scalarDiffusionGenerator a b (scalarSmoothStep p q) y ∂K (x,s.toNNReal))
    (φ : ℝ → ℝ) (hφM : Measurable φ) (hφC : ContDiffOn ℝ 2 φ I)
    (hφL2 : MemLp φ 2 (scalarSpeedMeasure a b I c k))
    (rate : ℝ) (hEigen : EqOn (scalarDiffusionGenerator a b φ) (fun x => -rate * φ x) I)
    (hEig : ∀ t : ℝ≥0, (fun x => ∫ y, φ y ∂K (x,t)) =ᵐ[scalarSpeedMeasure a b I c k]
      fun x => Real.exp (-rate*(t:ℝ)) * φ x) :
    ∀ y ∈ I, scalarScaleFlux a b c k φ y =
      rate * ∫ x in Ioi y, φ x ∂scalarSpeedMeasure a b I c k ∧
      scalarScaleFlux a b c k φ y =
        -rate * ∫ x in Iic y, φ x ∂scalarSpeedMeasure a b I c k := by
  let μ := scalarSpeedMeasure a b I c k
  let : IsFiniteMeasure μ := ⟨hSpeedFinite⟩
  have hφi : Integrable φ μ := hφL2.integrable (by norm_num)
  have hStepPair (p q : ℝ) (hpq : p < q) (hI : Icc p q ⊆ I) :
      (∫ x, φ x * scalarDiffusionGenerator a b (scalarSmoothStep p q) x ∂μ) =
        -rate * ∫ x, φ x * scalarSmoothStep p q x ∂μ := by
    let f := scalarSmoothStep p q
    have hf := scalarSmoothStep_contDiff p q
    obtain ⟨_,_,_,_,_,g,_,hGC,_,D,_,hBound,_,hGen⟩ :=
      R.exists_global_bounded_generator_test p q hpq.le hI f hf
        (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).1)
        (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).2)
    have hev : ∀ᵐ x ∂μ, (∫ y, f y ∂K (x,1)) - f x =
        ∫ s in Ioc (0 : ℝ) 1, ∫ y, g y ∂K (x,s.toNNReal) := by
      filter_upwards [hDynkin p q hpq hI] with x h
      simpa only [hGen,f] using h
    have h := reversible_eigenfunction_pairing_of_dynkin μ K hMass hRev φ hφM hφi rate hEig
      f g hf.continuous.measurable hGC.measurable 1 D
      (by simpa only [NNReal.coe_one] using norm_scalarSmoothStep_le_one p q) hBound hev
    simpa only [hGen,f] using h
  have hMassZero : rate * ∫ x, φ x ∂μ = 0 := by
    have hev : ∀ᵐ x ∂μ, (∫ _ : ℝ, (1 : ℝ) ∂K (x,1)) - 1 =
        ∫ s in Ioc (0 : ℝ) 1, ∫ _ : ℝ, (0 : ℝ) ∂K (x,s.toNNReal) := by
      filter_upwards [hConservative] with x h
      simp only [integral_const,measureReal_def,h,ENNReal.toReal_one,
        one_smul,sub_self,smul_zero]
    have h := reversible_eigenfunction_pairing_of_dynkin μ K hMass hRev φ hφM hφi rate hEig
      (fun _ => 1) (fun _ => 0) measurable_const measurable_const 1 0
      (by simp) (by simp) hev
    apply neg_eq_zero.mp
    simpa only [mul_zero,mul_one,integral_zero,neg_mul] using h.symm
  intro y hy
  have hU := scaleFlux_eq_upperTail_of_eigenfunction_pairing R hc hk φ hφC hφi rate
    hEigen hStepPair hy
  exact ⟨hU,scaleFlux_eq_lowerTail_of_rate_mul_integral_eq_zero hφi hMassZero hU⟩

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

include hc hk in
/-- The actual conservative scalar kernel under the two Feller tests
gives both signed speed-tail formulas and hence the endpoint flux
control needed for the differentiated eigenfunction. -/
theorem scaleFlux_tails_of_inaccessible_endpoints
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {v : ℝ} (hv : v ∈ I)
    (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤)
    (hSpeedFinite : scalarSpeedMeasure a b I c k univ < ⊤)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (hφC : ContDiffOn ℝ 2 φ I)
    (hφL2 : MemLp φ 2 (scalarSpeedMeasure a b I c k))
    (rate : ℝ) (hEigen : EqOn (scalarDiffusionGenerator a b φ) (fun x => -rate * φ x) I)
    (hEig : ∀ t : ℝ≥0, ∀ x : I, (∫ y, φ y ∂F.kernel R (x,t)) =
      Real.exp (-rate*(t:ℝ)) * φ x.val) :
    ∀ y ∈ I, scalarScaleFlux a b c k φ y =
      rate * ∫ x in Ioi y, φ x ∂scalarSpeedMeasure a b I c k ∧
      scalarScaleFlux a b c k φ y =
        -rate * ∫ x in Iic y, φ x ∂scalarSpeedMeasure a b I c k := by
  let μ := scalarSpeedMeasure a b I c k
  let K := F.realStartKernel R
  have hAlive (x : I) : ∀ᵐ sample ∂P, (F.interior x).lifetime sample = ⊤ :=
    (F.interior x).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R hc hk hv hL hU
  have hConservative : ∀ᵐ x ∂μ, K (x,1) univ = 1 := by
    filter_upwards [ae_mem_scalarSpeedMeasure R c k] with x hx
    have hLive : ∀ᵐ sample ∂P, sample ∈
        {sample | ((1 : ℝ≥0) : WithTop ℝ≥0) < (F.interior ⟨x,hx⟩).lifetime sample} := by
      filter_upwards [hAlive ⟨x,hx⟩] with sample h
      change ((1 : ℝ≥0) : WithTop ℝ≥0) < (F.interior ⟨x,hx⟩).lifetime sample
      rw [h]
      exact WithTop.coe_lt_top 1
    have hm : Measurable ((F.interior ⟨x,hx⟩).path 1) :=
      (((F.interior ⟨x,hx⟩).path_adapted 1).mono (ℱ.le 1)).measurable
    change F.realStartKernel R (x,1) univ = _
    rw [F.realStartKernel_apply_of_mem R (x,1) hx]
    change ((F.interior ⟨x,hx⟩).killedLaw 1) univ = 1
    rw [ScalarInteriorFamily.killedLaw,
      Measure.restrict_eq_self_of_ae_mem hLive,Measure.map_apply hm MeasurableSet.univ,
      preimage_univ,measure_univ]
  refine scaleFlux_tails_of_conservative_transition_eigenfunction R hc hk hSpeedFinite K
    (F.realStartKernel_mass_le_one R) hConservative ?_ ?_ φ hφM hφC hφL2 rate hEigen ?_
  · intro t
    exact F.speedPairMeasure_swap R (fun N _ hN => hNull N hN) hc hk t
  · intro p q hpq hI
    let f := scalarSmoothStep p q
    have hf := scalarSmoothStep_contDiff p q
    obtain ⟨_,_,_,_,_,g,_,hGC,_,D,_,hBound,_,hGen⟩ :=
      R.exists_global_bounded_generator_test p q hpq.le hI f hf
        (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).1)
        (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).2)
    filter_upwards [ae_mem_scalarSpeedMeasure R c k] with x hx
    have hD := (F.interior ⟨x,hx⟩).killedLaw_dynkin_of_conservative R (hAlive ⟨x,hx⟩)
      f g hf hGC.measurable 1 D
      (by simpa only [NNReal.coe_one] using norm_scalarSmoothStep_le_one p q) hBound
      (fun y _ => hGen y) 1
    change (∫ y, f y ∂F.realStartKernel R (x,1)) - f x =
      ∫ s in Ioc (0 : ℝ) 1, ∫ y,
        scalarDiffusionGenerator a b f y ∂F.realStartKernel R (x,s.toNNReal)
    have hK (s : ℝ≥0) : F.realStartKernel R (x,s) = (F.interior ⟨x,hx⟩).killedLaw s :=
      F.realStartKernel_apply_of_mem R (x,s) hx
    simp_rw [hK]
    simpa only [NNReal.coe_one,hGen] using hD
  · intro t
    filter_upwards [ae_mem_scalarSpeedMeasure R c k] with x hx
    change (∫ y, φ y ∂F.realStartKernel R (x,t)) = _
    rw [F.realStartKernel_apply_of_mem R (x,t) hx]
    exact hEig t ⟨x,hx⟩

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
