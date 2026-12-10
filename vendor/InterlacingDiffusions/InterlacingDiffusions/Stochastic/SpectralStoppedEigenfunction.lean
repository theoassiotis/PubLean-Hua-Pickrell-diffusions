module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscount
import Mathlib.Tactic

/-! The actual compact C¹,² Itô identity at a deterministic observation
stopped at the compact exit. The eigenfunction drift term cancels. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b l u x T)

set_option maxHeartbeats 1200000 in
/-- The genuinely stopped exponential eigenfunction has constant expected
value, at every deterministic cap of the original compact solution. -/
theorem stopped_discounted_eigen_mean
    (C : ℝ≥0) (hC : ∀ᵐ sample ∂P, ∀ t, ‖S.noise t sample‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ y ∈ Icc l u, 0 ≤ a y)
    {I : Set ℝ} (hI : IsOpen I) (hSeg : Icc l u ⊆ I)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f I) (rate : ℝ)
    (hEig : EqOn (scalarDiffusionGenerator a b f) (fun y => -rate * f y) I) (t : ℝ≥0) :
    let τ := fun sample => min t (scalarInteriorExit S.path l u T sample)
    let Y := fun sample => Real.exp (rate * (τ sample : ℝ)) * f (S.path (τ sample) sample)
    Integrable Y P ∧ (∫ sample, Y sample ∂P) = f x := by
  intro τ Y
  obtain ⟨g,hgc,_,_,hge⟩ := exists_scalar_C2_segment_extension hI hf (hlx.trans hxu).le hSeg
  let J := discountedScalarJets (-rate) g hgc
  obtain ⟨E⟩ := (J.on univ).exists_extension isOpen_univ (scalarTimeSpaceCarrier_compact l u T)
    (subset_univ _)
  obtain ⟨C₁,C₂,h₁,h₂⟩ := E.bounded_partials
  obtain ⟨M,hMM,hMC,hM₀,hIto⟩ :=
    S.exit_c12_ito_representation C hC hT hlx hxu ha E.jets C₁ C₂ h₁ h₂
  have hValue (s : ℝ≥0) (hs : s ≤ T) (y : ℝ) (hy : y ∈ Icc l u) :
      E.value s (fun _ : Unit => y) = Real.exp (rate * (s:ℝ)) * f y := by
    have h := E.eqOn_value (E.subset_neighborhood (mem_scalarTimeSpaceCarrier l u y T s hs hy))
    change E.value s (fun _ => y) = Real.exp (-(-rate)*(s:ℝ)) * g y at h
    simpa only [neg_neg,(hge y hy).self_of_nhds] using h
  have hGenerator (s : ℝ≥0) (hs : s ≤ T) (y : ℝ) (hy : y ∈ Icc l u) :
      scalarC12Generator E.jets a b s y = 0 := by
    have hMem := E.subset_neighborhood (mem_scalarTimeSpaceCarrier l u y T s hs hy)
    have h0 : E.jets.time s (fun _ : Unit => y) = J.time s (fun _ => y) :=
      E.eqOn_time hMem
    have h1 : E.jets.partial () s (fun _ : Unit => y) = J.partial () s (fun _ => y) :=
      congrArg (fun A : (Unit → ℝ) →L[ℝ] ℝ => A (Pi.single () 1)) (E.eqOn_space hMem)
    have h2 : E.jets.secondPartial () () s (fun _ : Unit => y) =
        J.secondPartial () () s (fun _ => y) :=
      congrArg (fun A : (Unit → ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) =>
        A (Pi.single () 1) (Pi.single () 1)) (E.eqOn_hessian hMem)
    have hLift : scalarC12Generator E.jets a b s y = scalarC12Generator J a b s y := by
      unfold scalarC12Generator
      rw [h0,h1,h2]
    rw [hLift,discountedScalarJets_generator]
    simp only [scalarDiffusionGenerator,(hge y hy).self_of_nhds,
      (hge y hy).deriv_eq,(hge y hy).deriv.deriv_eq]
    rw [← scalarDiffusionGenerator,hEig (hSeg hy),sub_self,mul_zero]
  have hClock (sample : Ω) : τ sample ≤ scalarInteriorExit S.path l u T sample := min_le_right _ _
  have hCap (sample : Ω) : scalarInteriorExit S.path l u T sample ≤ T :=
    boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T sample
  have hIcc (sample : Ω) : S.path (τ sample) sample ∈ Icc l u :=
    S.prefix_bounds hT hlx hxu sample (hClock sample)
  have hInitial : E.value 0 (fun _ : Unit => x) = f x := by
    have h := hValue 0 bot_le x ⟨hlx.le,hxu.le⟩
    simpa only [NNReal.coe_zero,mul_zero,Real.exp_zero,one_mul] using h
  have hAE : Y =ᵐ[P] fun sample => M (τ sample) sample + f x := by
    filter_upwards [hIto] with sample h
    have hRep := h (τ sample) (hClock sample)
    have hZero : (∫ r in Ioc (0 : ℝ) (τ sample : ℝ),
        scalarC12Generator E.jets a b r.toNNReal (S.path r.toNNReal sample)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      have hrs : r.toNNReal ≤ τ sample := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hrc := hrs.trans (hClock sample)
      exact hGenerator _ (hrc.trans (hCap sample)) _
        (S.prefix_bounds hT hlx hxu sample hrc)
    rw [hValue _ ((hClock sample).trans (hCap sample)) _ (hIcc sample),hInitial,hZero,add_zero] at hRep
    change Real.exp (rate*(τ sample:ℝ)) * f (S.path (τ sample) sample) =
      M (τ sample) sample + f x
    linarith only [hRep]
  have hStop : IsStoppingTime ℱ (fun sample => (τ sample : WithTop ℝ≥0)) := by
    change IsStoppingTime ℱ (fun sample =>
      ((min t (scalarInteriorExit S.path l u T sample) : ℝ≥0) : WithTop ℝ≥0))
    simp only [WithTop.coe_min]
    exact (isStoppingTime_const ℱ t).min S.exit_isStoppingTime
  obtain ⟨hMi,_,hMean⟩ := continuous_martingale_bounded_stopping_mean ℱ M hMM hMC τ hStop t
    (fun _ => min_le_left _ _)
  refine ⟨(hMi.add (integrable_const (f x))).congr hAE.symm,?_⟩
  rw [integral_congr_ae hAE,integral_add hMi (integrable_const (f x)),hMean,
    integral_congr_ae hM₀]
  simp

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
