module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.DualScaleFluxEigenfunction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeElapsedLaw
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeCutoff

/-! The actual discounted killed spectral observable is a true
martingale. Its conditional identity follows from the genuine restart
law and the scalar eigenrelation proved by compact stopping. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- A bounded continuous interior transition eigenfunction yields a true
martingale in the original filtration. The value is zero on the dead
paths, with a measurable zero extension off the live carrier. -/
theorem discounted_killedEigenfunction_martingale
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) (C : ℝ≥0) (hC : ∀ y ∈ I, ‖f y‖ ≤ C)
    (rate : ℝ) (hEig : ∀ (x : I) (t : ℝ≥0),
      (∫ y, f y ∂F.kernel R (x,t)) = Real.exp (-rate*(t:ℝ)) * f x.val)
    (x : I) :
    let X := F.interior x
    Martingale (fun (t : ℝ≥0) sample => Real.exp (rate*(t:ℝ)) *
      scalarLifetimeCutoff X.lifetime X.path (I.indicator f) t sample) ℱ P := by
  classical
  intro X
  let g := I.indicator f
  let A (t : ℝ≥0) : Set Ω := {sample | (t : WithTop ℝ≥0) < X.lifetime sample}
  let Z (t : ℝ≥0) (sample : Ω) :=
    Real.exp (rate*(t:ℝ)) * scalarLifetimeCutoff X.lifetime X.path g t sample
  have hg : Measurable g := by
    rw [show g = I.piecewise f (fun _ => 0) by
      funext y
      by_cases hy : y∈I <;> simp [g,hy]]
    exact hf.measurable_piecewise continuousOn_const R.isOpen.measurableSet
  have hgB (y : ℝ) : ‖g y‖ ≤ (C:ℝ) := by
    by_cases hy : y∈I
    · simpa only [g,indicator_of_mem hy] using hC y hy
    · simp [g,indicator_of_notMem hy]
  have hm (t : ℝ≥0) : MeasurableSet (A t) := ℱ.le t _ (X.survival_measurableSet t)
  have hAdapt : StronglyAdapted ℱ Z := by
    intro t
    apply Measurable.stronglyMeasurable
    apply Measurable.const_mul ?_ _
    exact Measurable.ite (X.survival_measurableSet t)
      (hg.comp (X.path_adapted t).measurable) measurable_const
  have hi (t : ℝ≥0) : Integrable (Z t) P := by
    refine Integrable.of_bound ((hAdapt t).mono (ℱ.le t)).aestronglyMeasurable
      (Real.exp (rate*(t:ℝ))*C) (Eventually.of_forall fun sample => ?_)
    rw [show Z t sample = _ from rfl,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    by_cases hA : (t : WithTop ℝ≥0) < X.lifetime sample
    · simpa only [scalarLifetimeCutoff,hA,ite_true] using hgB (X.path t sample)
    · simpa only [scalarLifetimeCutoff,hA,ite_false,norm_zero] using C.coe_nonneg
  have hCut (t : ℝ≥0) (D : Set Ω) :
      (∫ sample in D, Z t sample ∂P) = Real.exp (rate*(t:ℝ)) *
        ∫ sample in D ∩ A t, g (X.path t sample) ∂P := by
    have hInd : scalarLifetimeCutoff X.lifetime X.path g t =
        (A t).indicator (fun sample => g (X.path t sample)) := by
      funext sample
      by_cases hA : (t : WithTop ℝ≥0) < X.lifetime sample
      · rw [indicator_of_mem (show sample ∈ A t from hA)]
        simp only [scalarLifetimeCutoff,hA,ite_true]
      · rw [indicator_of_notMem (show sample ∉ A t from hA)]
        simp only [scalarLifetimeCutoff,hA,ite_false]
    simp only [Z,hInd]
    rw [integral_const_mul,integral_indicator (hm t),Measure.restrict_restrict (hm t),inter_comm (A t) D]
  have hLiveEig (s : ℝ≥0) (y : ℝ) (hy : y∈I) :
      (∫ z, g z ∂F.realStartKernel R (y,s)) = Real.exp (-rate*(s:ℝ))*g y := by
    rw [F.realStartKernel_apply_of_mem R (y,s) hy,show g y = f y from indicator_of_mem hy _]
    refine (integral_congr_ae ?_).trans (hEig ⟨y,hy⟩ s)
    filter_upwards [ae_iff.mpr (F.kernel_compl_eq_zero R ⟨y,hy⟩ s)] with z hz
    exact indicator_of_mem hz _
  refine ⟨hAdapt,?_⟩
  intro s t hst
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hAdapt s).aestronglyMeasurable
  intro D hD _
  let q := t-s
  have ht : s+q = t := add_tsub_cancel_of_le hst
  have hr := isStoppingTime_const ℱ s
  have hDr : MeasurableSet[hr.measurableSpace] D :=
    (IsStoppingTime.measurableSpace_const ℱ s).symm ▸ hD
  have hRest := F.integral_restart_of_finite_stoppingTime_elapsed_bounded R hNull x
    (r := fun _ => s) hr (fun _ => q) measurable_const hDr g hg C hgB
  change (∫ sample in D ∩ A (s+q), g (X.path (s+q) sample) ∂P) =
    ∫ sample in D ∩ A s, (∫ y, g y ∂F.realStartKernel R (X.path s sample,q)) ∂P at hRest
  rw [ht] at hRest
  have hEq : (∫ sample in D ∩ A s, (∫ y, g y ∂F.realStartKernel R (X.path s sample,q)) ∂P) =
      Real.exp (-rate*(q:ℝ)) * ∫ sample in D ∩ A s, g (X.path s sample) ∂P := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae X.path_mem_before_lifetime,
      ae_restrict_mem ((ℱ.le s _ hD).inter (hm s))] with sample hIn hAlive
    exact hLiveEig q _ (hIn s hAlive.2)
  rw [hCut s,hCut t,hRest,hEq,← mul_assoc,← Real.exp_add]
  rw [← ht,NNReal.coe_add]
  congr 2
  ring

variable (G : LifetimeScalarKernelFamily a (fun x => deriv a x - b x) E hB ℱ hBa hind)

include R in
/-- The discounted scale derivative immediately preceding equation
(43) is a true martingale with the boundary values set to zero. -/
theorem dual_scaleFlux_discounted_martingale_of_tails
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ 2 φ I)
    (hφi : Integrable φ (scalarSpeedMeasure a b I c k))
    (rate : ℝ) (hEigen : EqOn (scalarDiffusionGenerator a b φ) (fun y => -rate * φ y) I)
    (hTails : ∀ y ∈ I, scalarScaleFlux a b c k φ y =
      rate * ∫ z in Ioi y, φ z ∂scalarSpeedMeasure a b I c k ∧
      scalarScaleFlux a b c k φ y =
        -rate * ∫ z in Iic y, φ z ∂scalarSpeedMeasure a b I c k)
    (x : I) :
    let X := G.interior x
    Martingale (fun (t : ℝ≥0) sample => Real.exp (rate*(t:ℝ)) *
      scalarLifetimeCutoff X.lifetime X.path (I.indicator (scalarScaleFlux a b c k φ)) t sample) ℱ P := by
  let D := ‖rate‖ * ∫ z, ‖φ z‖ ∂scalarSpeedMeasure a b I c k
  obtain ⟨hC,_⟩ := scaleFlux_dual_differential_eigenfunction R hc hk φ hφ rate hEigen
  exact G.discounted_killedEigenfunction_martingale R.dual hNull (scalarScaleFlux a b c k φ)
    hC.continuousOn D.toNNReal
    (fun y hy => (norm_scaleFlux_le_of_upperTail hφi (hTails y hy).1).trans
      (Real.le_coe_toNNReal _)) rate
    (G.dual_kernel_scaleFlux_eigenfunction_of_tails R hc hk φ hφ hφi rate hEigen hTails) x

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
