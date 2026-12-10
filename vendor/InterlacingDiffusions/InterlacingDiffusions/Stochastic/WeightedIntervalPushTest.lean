module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushBayes
public import InterlacingDiffusions.Stochastic.UnitDiffusionProductRule
public import InterlacingDiffusions.Stochastic.UnitWeightedContactItoPrefix

/-! Transfer the original stopped product-Itô test to a terminal martingale
density, with the same actual contact and time integrals. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

private theorem weightedInterval_measurable_stop
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) :
    StronglyMeasurable[hρ.measurableSpace] (fun ω => u (ρ ω) ω) := by
  have he : stoppedValue u (fun ω => (ρ ω : WithTop ℝ≥0)) = (fun ω => u (ρ ω) ω) := by
    funext ω
    simp only [stoppedValue,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  rw [← he]
  exact (measurable_stoppedValue hu hρ).stronglyMeasurable

theorem timeSpaceState_stronglyProgressive {Ω I : Type*} [Fintype I]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → I → ℝ}
    (hX : IsStronglyProgressive ℱ X) :
    IsStronglyProgressive ℱ (timeSpaceState X) := by
  intro t
  let : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  cases i with
  | inl _ =>
    exact NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  | inr i =>
    exact (continuous_apply i).measurable.comp (hX t).measurable

private theorem weightedInterval_generator_continuous {I : Type*} [Fintype I] [DecidableEq I]
    {F : ((Unit ⊕ I) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (fun p : (I → ℝ) × ((Unit ⊕ I) → ℝ) => unitItoGenerator p.1 F p.2) := by
  unfold unitItoGenerator
  apply ((vectorPartial_continuous F hF (.inl ())).comp continuous_snd).add
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp continuous_fst).mul
      ((vectorPartial_continuous F hF (.inr i)).comp continuous_snd)).add
    (continuous_const.mul
      ((vectorSecondPartial_continuous F hF (.inr i) (.inr i)).comp continuous_snd))

/-- Actual drift readout of the spacetime product rule while the weight is positive. -/
def unitDensityShiftedDrift {Ω I : Type*} [Fintype I] [DecidableEq I]
    (W : ((Unit ⊕ I) → ℝ) → ℝ) (β X : ℝ≥0 → Ω → I → ℝ)
    (t : ℝ≥0) (ω : Ω) (i : I) : ℝ :=
  β t ω i + vectorPartial W (Sum.inr i) (timeSpaceState X t ω) / W (timeSpaceState X t ω)

theorem unitDensityShiftedDrift_stronglyProgressive {Ω I : Type*}
    [Fintype I] [DecidableEq I] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {β X : ℝ≥0 → Ω → I → ℝ} (hβ : IsStronglyProgressive ℱ β)
    (hX : IsStronglyProgressive ℱ X)
    {W : ((Unit ⊕ I) → ℝ) → ℝ} (hW : ContDiff ℝ 2 W) :
    IsStronglyProgressive ℱ (unitDensityShiftedDrift W β X) := by
  intro t
  let : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  have hV := (timeSpaceState_stronglyProgressive hX t).measurable
  exact ((continuous_apply i).measurable.comp (hβ t).measurable).add
    (((vectorPartial_continuous W hW (.inr i)).measurable.comp hV).div
      (hW.continuous.measurable.comp hV))

private theorem weightedInterval_timeSpace_norm {Ω I : Type*} [Fintype I]
    (X : ℝ≥0 → Ω → I → ℝ) (ω : Ω) {t T R : ℝ≥0}
    (ht : t ≤ T) (hX : ‖X t ω‖ ≤ (R : ℝ)) :
    ‖timeSpaceState X t ω‖ ≤ ((max T R : ℝ≥0) : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (max T R).coe_nonneg).mpr
  intro j
  cases j with
  | inl u =>
    change ‖(t : ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg t.coe_nonneg]
    exact ht.trans (le_max_left _ _)
  | inr i =>
    change ‖X t ω i‖ ≤ _
    exact ((norm_le_pi_norm (X t ω) i).trans hX).trans
      (show R ≤ max T R from le_max_right _ _)

private theorem weightedInterval_continuous_cap {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (K : ℝ≥0) {f : E → ℝ} (hf : Continuous f) :
    ∃ C : ℝ≥0, ∀ x, ‖x‖ ≤ (K : ℝ) → ‖f x‖ ≤ (C : ℝ) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) (K : ℝ)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩,fun x hx => ?_⟩
  exact (hC x (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx)).trans
    (le_max_left _ _)

private theorem weightedInterval_spatial_partial_cap {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℝ≥0) {F : ((Unit ⊕ I) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) :
    ∃ C : ℝ≥0, ∀ v, ‖v‖ ≤ (K : ℝ) → ∀ i : I, ‖vectorPartial F (.inr i) v‖ ≤ (C : ℝ) := by
  obtain ⟨C,hC⟩ := weightedInterval_continuous_cap K
    (f := fun v => ∑ i, ‖vectorPartial F (.inr i) v‖)
    (continuous_finsetSum _ fun i _ => (vectorPartial_continuous F hF (.inr i)).norm)
  refine ⟨C,fun v hv i => ?_⟩
  exact (Finset.single_le_sum (f := fun j => ‖vectorPartial F (.inr j) v‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans <|
      (le_abs_self _).trans (hC _ hv)

/-- A positive lower bound on the weight and a compact state prefix
bound the actual log-derivative correction on that prefix. -/
theorem exists_unitDensityShiftedDrift_bound
    {Ω I : Type*} [Fintype I] [DecidableEq I] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X β : ℝ≥0 → Ω → I → ℝ) (ρ : Ω → ℝ≥0) (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    {W : ((Unit ⊕ I) → ℝ) → ℝ} (hW : ContDiff ℝ 2 W)
    (R B : ℝ≥0) (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖X t ω‖ ≤ (R : ℝ))
    (hB : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖β t ω‖ ≤ (B : ℝ))
    (r : ℝ) (hr : 0 < r)
    (hLower : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, r ≤ W (timeSpaceState X t ω)) :
    ∃ K : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖unitDensityShiftedDrift W β X t ω‖ ≤ (K : ℝ) := by
  obtain ⟨C,hC⟩ := weightedInterval_spatial_partial_cap (max T R) hW
  let K : ℝ≥0 := ⟨(B : ℝ) + (C : ℝ) / r, by positivity⟩
  refine ⟨K,?_⟩
  filter_upwards [hR,hB,hLower] with ω hRω hBω hLω t ht
  have hV := weightedInterval_timeSpace_norm X ω (ht.trans (hρT ω)) (hRω t ht)
  apply (pi_norm_le_iff_of_nonneg K.coe_nonneg).mpr
  intro i
  unfold unitDensityShiftedDrift
  refine (norm_add_le _ _).trans (add_le_add ((norm_le_pi_norm _ i).trans (hBω t ht)) ?_)
  rw [norm_div, Real.norm_of_nonneg (hr.le.trans (hLω t ht))]
  exact (div_le_div_of_nonneg_right (hC _ hV i) (hr.le.trans (hLω t ht))).trans
    (div_le_div_of_nonneg_left C.coe_nonneg hr (hLω t ht))

private theorem weightedInterval_contact_sum {I : Type*} [Fintype I] [DecidableEq I]
    (i₀ : I) (F W : ((Unit ⊕ I) → ℝ) → ℝ)
    (v : ℝ≥0 → (Unit ⊕ I) → ℝ) (D : ℝ≥0 → ℝ)
    (kL kU : I → StieltjesFunction ℝ≥0) (S : ℝ≥0)
    (hD : ∀ t ≤ S, W (v t) = D t)
    (hL : ∀ i, (fun t => vectorPartial F (.inr i) (v t))
      =ᵐ[(kL i).measure.restrict (Icc 0 S)] (fun _ => if i = i₀ then 1 else 0))
    (hU : ∀ i, (fun t => vectorPartial F (.inr i) (v t))
      =ᵐ[(kU i).measure.restrict (Icc 0 S)] (fun _ => if i = i₀ then -1 else 0)) :
    (∑ i, ((∫ t in Icc 0 S, W (v t)*vectorPartial F (.inr i) (v t) ∂(kL i).measure) -
      (∫ t in Icc 0 S, W (v t)*vectorPartial F (.inr i) (v t) ∂(kU i).measure))) =
      (∫ t in Icc 0 S, D t ∂(kL i₀).measure) +
      (∫ t in Icc 0 S, D t ∂(kU i₀).measure) := by
  rw [Finset.sum_eq_single i₀]
  · have hEL : (fun t => W (v t)*vectorPartial F (.inr i₀) (v t))
        =ᵐ[(kL i₀).measure.restrict (Icc 0 S)] D := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,hL i₀] with t ht hlt
      simp [hlt,hD t ht.2]
    have hEU : (fun t => W (v t)*vectorPartial F (.inr i₀) (v t))
        =ᵐ[(kU i₀).measure.restrict (Icc 0 S)] (fun t => -D t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,hU i₀] with t ht hut
      simp [hut,hD t ht.2]
    rw [integral_congr_ae hEL,integral_congr_ae hEU,integral_neg,sub_neg_eq_add]
  · intro i _ hi
    have hEL : (fun t => W (v t)*vectorPartial F (.inr i) (v t))
        =ᵐ[(kL i).measure.restrict (Icc 0 S)] (fun _ => 0) := by
      filter_upwards [hL i] with t ht
      simp [ht,hi]
    have hEU : (fun t => W (v t)*vectorPartial F (.inr i) (v t))
        =ᵐ[(kU i).measure.restrict (Icc 0 S)] (fun _ => 0) := by
      filter_upwards [hU i] with t ht
      simp [ht,hi]
    rw [integral_congr_ae hEL,integral_congr_ae hEU]
    simp only [integral_zero,sub_zero]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

private theorem weightedInterval_time_test_integrableOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyProgressive ℱ f)
    (ω : Ω) (S C : ℝ≥0) (hC : ∀ t ≤ S, ‖f t ω‖ ≤ (C : ℝ)) :
    IntegrableOn (fun r : ℝ => f r.toNNReal ω) (Ioc 0 (S : ℝ)) volume := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (S : ℝ))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hm := (measurable_uncurry_of_stronglyProgressive hf).comp
    (continuous_real_toNNReal.measurable.prodMk (measurable_const (a := ω)))
  apply Integrable.of_bound hm.aestronglyMeasurable (C : ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hC _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)

private theorem weightedInterval_terminalExpectationIdentity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (D f g : ℝ≥0 → Ω → ℝ)
    (hD : Martingale D ℱ P) (hDp : IsStronglyProgressive ℱ D)
    (hf : IsStronglyProgressive ℱ f) (hg : IsStronglyProgressive ℱ g)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hDT : 0 ≤ᵐ[P] D T)
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D (min t (ρ ω)) ω))
    (hDr : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => D s ω) (Ici (ρ ω)) (ρ ω))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL : IsStronglyProgressive ℱ (fun t ω => kL ω t))
    (hkU : IsStronglyProgressive ℱ (fun t ω => kU ω t))
    (hkLc : ∀ᵐ ω ∂P, Continuous (kL ω)) (hkUc : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hkL0 : ∀ᵐ ω ∂P, kL ω 0 = 0) (hkU0 : ∀ᵐ ω ∂P, kU ω 0 = 0)
    (A C F G : ℝ≥0) (hA : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |D t ω| ≤ (A : ℝ))
    (hCL : ∀ᵐ ω ∂P, kL ω (ρ ω) ≤ (C : ℝ)) (hCU : ∀ᵐ ω ∂P, kU ω (ρ ω) ≤ (C : ℝ))
    (hF : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖f t ω‖ ≤ (F : ℝ))
    (hG : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖g t ω‖ ≤ (G : ℝ))
    (M : Ω → ℝ) (hMI : Integrable M P) (hMean : (∫ ω, M ω ∂P) = 0)
    (hEq : ∀ᵐ ω ∂P, D (ρ ω) ω*f (ρ ω) ω - D 0 ω*f 0 ω =
      M ω + (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), D r.toNNReal ω * g r.toNNReal ω) +
      ((∫ t in Icc 0 (ρ ω), D t ω ∂(kL ω).measure) +
       (∫ t in Icc 0 (ρ ω), D t ω ∂(kU ω).measure))) :
    let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
    Integrable (fun ω => kL ω (ρ ω) + kU ω (ρ ω)) Q ∧
      Integrable (fun ω => f (ρ ω) ω) Q ∧ Integrable (f 0) Q ∧
      Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), g r.toNNReal ω) Q ∧
    (∫ ω, (kL ω (ρ ω) + kU ω (ρ ω)) ∂Q) =
      (∫ ω, f (ρ ω) ω ∂Q) - (∫ ω, f 0 ω ∂Q) -
      ∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), g r.toNNReal ω) ∂Q := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hD.integrable T) hDT]
    exact ENNReal.ofReal_ne_top)
  obtain ⟨hLQ,hLP,hL⟩ := integral_terminalDensity_stopped_push D hD hDp kL hkL ρ hρ T
    hρT hDT hDc hDr hkLc hkL0 A C hA hCL
  obtain ⟨hUQ,hUP,hU⟩ := integral_terminalDensity_stopped_push D hD hDp kU hkU ρ hρ T
    hρT hDT hDc hDr hkUc hkU0 A C hA hCU
  obtain ⟨hGQ,hGP,hGI⟩ := integral_time_terminalDensity_eq_integral_stopped_weighted
    D g hD hDp hg ρ hρ T hρT hDT G hG
  have hStop := weightedInterval_measurable_stop hf ρ hρ
  have hDs := weightedInterval_measurable_stop hDp ρ hρ
  have hMs := hρ.measurableSpace_le_of_le (fun ω => WithTop.coe_le_coe.mpr (hρT ω))
  have hFm := hStop.mono hMs
  have hF₀ := hF.mono (fun ω h => h 0 zero_le)
  have hFR := hF.mono (fun ω h => h (ρ ω) le_rfl)
  have hFQ : Integrable (fun ω => f (ρ ω) ω) Q :=
    Integrable.of_bound hFm.aestronglyMeasurable F (hQabs.ae_le hFR)
  have hF0Q : Integrable (f 0) Q :=
    Integrable.of_bound ((hf.stronglyAdapted 0).mono (ℱ.le _)).aestronglyMeasurable
      F (hQabs.ae_le hF₀)
  have hFP : Integrable (fun ω => D (ρ ω) ω*f (ρ ω) ω) P := by
    apply Integrable.of_bound ((hDs.mul hStop).mono hMs).aestronglyMeasurable ((A : ℝ)*(F : ℝ))
    filter_upwards [hA,hFR] with ω hAω hFRω
    change ‖D (ρ ω) ω*f (ρ ω) ω‖ ≤ (A : ℝ)*(F : ℝ)
    rw [norm_mul,Real.norm_eq_abs (D (ρ ω) ω)]
    exact mul_le_mul (hAω _ le_rfl) hFRω (norm_nonneg _) A.coe_nonneg
  have hF0P : Integrable (fun ω => D 0 ω*f 0 ω) P :=
    (hD.integrable 0).mul_bdd ((hf.stronglyAdapted 0).mono (ℱ.le _)).aestronglyMeasurable hF₀
  have hFI := integral_terminalDensity_eq_weight_at_rightContinuous_stop D hD ρ hρ T
    hρT hDT hDr _ hStop F hFR
  have hF0I := setIntegral_terminalDensity_eq_weight_at_time hD (show (0 : ℝ≥0) ≤ T from
    zero_le) hDT (hf.stronglyAdapted 0) hF₀ (A := univ) MeasurableSet.univ
  simp only [setIntegral_univ] at hF0I
  let weightedTime (ω : Ω) :=
    ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), D r.toNNReal ω * g r.toNNReal ω
  let weightedLower (ω : Ω) := ∫ t in Icc 0 (ρ ω), D t ω ∂(kL ω).measure
  let weightedUpper (ω : Ω) := ∫ t in Icc 0 (ρ ω), D t ω ∂(kU ω).measure
  have hMG : Integrable (fun ω => M ω + weightedTime ω) P := hMI.add hGP
  have hLU : Integrable (fun ω => weightedLower ω + weightedUpper ω) P := hLP.add hUP
  have hEP := integral_congr_ae hEq
  change (∫ ω, D (ρ ω) ω*f (ρ ω) ω - D 0 ω*f 0 ω ∂P) =
      ∫ ω, (M ω + weightedTime ω) + (weightedLower ω + weightedUpper ω) ∂P at hEP
  have hTime : Integrable weightedTime P := hGP
  have hLower : Integrable weightedLower P := hLP
  have hUpper : Integrable weightedUpper P := hUP
  rw [integral_sub hFP hF0P,integral_add hMG hLU,
    integral_add hMI hTime,integral_add hLower hUpper,hMean,zero_add] at hEP
  dsimp only [weightedTime,weightedLower,weightedUpper] at hEP
  refine ⟨hLQ.add hUQ,hFQ,hF0Q,hGQ,?_⟩
  rw [integral_add hLQ hUQ,hL,hU,hFI,hF0I,hGI]
  linarith only [hEP]

set_option maxHeartbeats 1800000 in
/-- A nonnegative test with the two inward contact derivatives bounds the
sum of the selected pushes under the original terminal martingale density.
The test is free to vary in all unregulated coordinates. The stop, contact
integrals, and original martingale come from the supplied reflected prefix. -/
theorem integral_unitRegulatorPair_le_under_terminalDensity_of_test
    {Ω I : Type*} [Fintype I] [DecidableEq I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (i₀ : I)
    (B : I → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    (X β : ℝ≥0 → Ω → I → ℝ) (hXp : IsStronglyProgressive ℱ X)
    (hβp : IsStronglyProgressive ℱ β)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X (min t (ρ ω)) ω))
    (hBstop : ∀ i, StronglyAdapted ℱ (fun t ω => B i (min t (ρ ω)) ω))
    (hβI : ∀ i, ∀ᵐ ω ∂P,
      IntegrableOn (fun r : ℝ => β r.toNNReal ω i) (Ioc 0 (ρ ω : ℝ)) volume)
    (kL kU : I → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (stoppedStieltjes (kL i ω) (ρ ω)))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (stoppedStieltjes (kU i ω) (ρ ω)))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ
      (fun t ω => kL i ω (min t (ρ ω))-kU i ω (min t (ρ ω))))
    (hkLp : IsStronglyProgressive ℱ (fun t ω => kL i₀ ω t))
    (hkUp : IsStronglyProgressive ℱ (fun t ω => kU i₀ ω t))
    (hkLc : ∀ᵐ ω ∂P, Continuous (kL i₀ ω))
    (hkUc : ∀ᵐ ω ∂P, Continuous (kU i₀ ω))
    (hXI : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, X t ω i-X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t) =
        B i t ω-B i 0 ω)
    (D : ℝ≥0 → Ω → ℝ) (hDM : Martingale D ℱ P) (hDp : IsStronglyProgressive ℱ D)
    (hDT : 0 ≤ᵐ[P] D T)
    (hDr : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => D s ω) (Ici (ρ ω)) (ρ ω))
    (W : ((Unit ⊕ I) → ℝ) → ℝ) (hW : ContDiff ℝ 2 W)
    (hMatch : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, W (timeSpaceState X t ω) = D t ω)
    (hPositive : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 < W (timeSpaceState X t ω))
    (hHarmonic : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, unitItoGenerator (β t ω) W (timeSpaceState X t ω) = 0)
    (hNoContact : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kL i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) ∧
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kU i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0))
    (F E : ((Unit ⊕ I) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (hE : Continuous E)
    (hFE : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      0 ≤ F (timeSpaceState X t ω) ∧ F (timeSpaceState X t ω) ≤ E (timeSpaceState X t ω))
    (hContactL : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial F (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kL i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => if i = i₀ then 1 else 0))
    (hContactU : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial F (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kU i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => if i = i₀ then -1 else 0))
    (c : ℝ≥0 → Ω → ℝ) (hcp : IsStronglyProgressive ℱ c)
    (hGenerator : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      -c t ω ≤ unitItoGenerator (unitDensityShiftedDrift W β X t ω) F (timeSpaceState X t ω))
    (Cc : ℝ≥0) (hCcost : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖c t ω‖ ≤ (Cc : ℝ))
    (R K C : ℝ≥0) (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖X t ω‖ ≤ (R : ℝ))
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖unitDensityShiftedDrift W β X t ω‖ ≤ (K : ℝ))
    (hCL : ∀ᵐ ω ∂P, kL i₀ ω (ρ ω) ≤ (C : ℝ))
    (hCU : ∀ᵐ ω ∂P, kU i₀ ω (ρ ω) ≤ (C : ℝ)) :
    let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
    Integrable (fun ω => kL i₀ ω (ρ ω) + kU i₀ ω (ρ ω)) Q ∧
    Integrable (fun ω => E (timeSpaceState X (ρ ω) ω)) Q ∧
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c r.toNNReal ω) Q ∧
    (∫ ω, (kL i₀ ω (ρ ω) + kU i₀ ω (ρ ω)) ∂Q) ≤
      (∫ ω, E (timeSpaceState X (ρ ω) ω) ∂Q) +
        ∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c r.toNNReal ω) ∂Q := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
  let γ := unitDensityShiftedDrift W β X
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hDM.integrable T) hDT]
    exact ENNReal.ofReal_ne_top)
  let V := timeSpaceState X
  let f (t : ℝ≥0) (ω : Ω) := F (V t ω)
  let g (t : ℝ≥0) (ω : Ω) := unitItoGenerator (γ t ω) F (V t ω)
  let upper (t : ℝ≥0) (ω : Ω) := E (V t ω)
  have hVp : IsStronglyProgressive ℱ V := timeSpaceState_stronglyProgressive hXp
  have hγp : IsStronglyProgressive ℱ γ := unitDensityShiftedDrift_stronglyProgressive hβp hXp hW
  have hfp : IsStronglyProgressive ℱ f := fun t => hF.continuous.comp_stronglyMeasurable (hVp t)
  have hgp : IsStronglyProgressive ℱ g := fun t =>
    (weightedInterval_generator_continuous hF).comp_stronglyMeasurable ((hγp t).prodMk (hVp t))
  have hUpperP : IsStronglyProgressive ℱ upper := fun t =>
    hE.comp_stronglyMeasurable (hVp t)
  have hXa : StronglyAdapted ℱ (fun t ω => X (min t (ρ ω)) ω) := by
    have he : stoppedProcess X (fun ω => (ρ ω : WithTop ℝ≥0)) =
        (fun t ω => X (min t (ρ ω)) ω) := by
      funext t ω
      simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe]
    rw [← he]
    exact hXp.stronglyAdapted_stoppedProcess hρ
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D (min t (ρ ω)) ω) := by
    filter_upwards [hXc,hMatch] with ω hXω hMω
    have hVω := timeSpaceState_continuous (fun t w => X (min t (ρ w)) w) ω hXω
    have hVfreeze : Continuous (fun t => V (min t (ρ ω)) ω) := by
      have he : (fun t => V (min t (ρ ω)) ω) =
          (fun t => timeSpaceState (fun t w => X (min t (ρ w)) w) t ω) ∘ (fun t => min t (ρ ω)) := by
        funext t
        simp only [V,timeSpaceState,Function.comp_apply,min_assoc,min_self]
      rw [he]
      exact hVω.comp (continuous_id.min continuous_const)
    exact (hW.continuous.comp hVfreeze).congr (fun t => hMω _ (min_le_right _ _))
  have hVbound : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖V t ω‖ ≤ ((max T R : ℝ≥0) : ℝ) :=
    hR.mono fun ω hω t ht => weightedInterval_timeSpace_norm X ω (ht.trans (hρT ω)) (hω t ht)
  obtain ⟨A,hAc⟩ := weightedInterval_continuous_cap (max T R) hW.continuous
  have hA : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |D t ω| ≤ (A : ℝ) := by
    filter_upwards [hVbound,hMatch] with ω hVω hDω t ht
    rw [← hDω t ht,← Real.norm_eq_abs]
    exact hAc _ (hVω t ht)
  obtain ⟨G,hGc⟩ := weightedInterval_continuous_cap (max K (max T R))
    (weightedInterval_generator_continuous hF)
  have hG : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖g t ω‖ ≤ (G : ℝ) := by
    filter_upwards [hVbound,hK] with ω hVω hKω t ht
    apply hGc (γ t ω,V t ω)
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(hKω t ht).trans (show K ≤ max K (max T R) from le_max_left _ _),
      (hVω t ht).trans (show max T R ≤ max K (max T R) from le_max_right _ _)⟩
  obtain ⟨Cprod,hCprod⟩ := weightedInterval_spatial_partial_cap (max T R) (hW.mul hF)
  have hBound : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      ‖vectorPartial (fun u => W u*F u) (.inr i) (V t ω)‖ ≤ (Cprod : ℝ) :=
    hVbound.mono fun ω hω t ht i => hCprod _ (hω t ht) i
  obtain ⟨Fc,hFc⟩ := weightedInterval_continuous_cap (max T R) hF.continuous
  have hFcap : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖f t ω‖ ≤ (Fc : ℝ) :=
    hVbound.mono fun ω hω t ht => hFc _ (hω t ht)
  obtain ⟨Ec,hEc⟩ := weightedInterval_continuous_cap (max T R) hE
  have hEcap : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖upper t ω‖ ≤ (Ec : ℝ) :=
    hVbound.mono fun ω hω t ht => hEc _ (hω t ht)
  obtain ⟨M,hMI,hMean,hIto⟩ := unitBrownian_weighted_contact_ito_on_prefix
    B hB hBa hind hcross hjoint ρ hρ T hρT X β hXa hXc hBstop hβI kL kU hkL hkU hkL0 hkU0 hRa
    hXI F W hF hW Cprod hBound hNoContact
  have hEq : ∀ᵐ ω ∂P, D (ρ ω) ω*f (ρ ω) ω - D 0 ω*f 0 ω =
      M ω + (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), D r.toNNReal ω * g r.toNNReal ω) +
      ((∫ t in Icc 0 (ρ ω), D t ω ∂(kL i₀ ω).measure) +
       (∫ t in Icc 0 (ρ ω), D t ω ∂(kU i₀ ω).measure)) := by
    filter_upwards [hIto,hPositive,hHarmonic,hMatch,hContactL,hContactU]
      with ω hIω hPω hHω hDω hCLω hCUω
    have hGen (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (ρ ω : ℝ)) :
        W (V r.toNNReal ω)*unitItoGenerator (β r.toNNReal ω) F (V r.toNNReal ω) +
            F (V r.toNNReal ω)*unitItoGenerator (β r.toNNReal ω) W (V r.toNNReal ω) +
            ∑ i, vectorPartial W (Sum.inr i) (V r.toNNReal ω) *
              vectorPartial F (Sum.inr i) (V r.toNNReal ω) =
          D r.toNNReal ω * g r.toNNReal ω := by
      have ht := Real.toNNReal_le_iff_le_coe.mpr hr.2
      rw [← unitItoGenerator_mul_eq _ hF hW,
        unitItoGenerator_mul_eq_of_harmonic _ hF hW _ (hPω _ ht).ne' (hHω _ ht)]
      change W (V r.toNNReal ω) * g r.toNNReal ω = _
      rw [hDω _ ht]
    have hContacts := weightedInterval_contact_sum i₀ F W (fun t => V t ω) (fun t => D t ω)
      (fun i => kL i ω) (fun i => kU i ω) (ρ ω) hDω hCLω hCUω
    have hCon : (∑ i, signedStieltjesIntegral (kL i) (kU i) (fun t q =>
          W (V t q)*vectorPartial F (Sum.inr i) (V t q)) (ρ ω) ω) =
        (∫ t in Icc 0 (ρ ω), D t ω ∂(kL i₀ ω).measure) +
        (∫ t in Icc 0 (ρ ω), D t ω ∂(kU i₀ ω).measure) := by
      simpa only [signedStieltjesIntegral] using hContacts
    dsimp only at hIω
    change W (V (ρ ω) ω)*f (ρ ω) ω-W (V 0 ω)*f 0 ω = _ at hIω
    rw [hDω _ le_rfl,hDω _ zero_le,setIntegral_congr_fun measurableSet_Ioc hGen,hCon] at hIω
    exact hIω
  obtain ⟨hPushI,hStopI,hInitI,hGenI,hIdentity⟩ := weightedInterval_terminalExpectationIdentity
    D f g hDM hDp hfp hgp ρ hρ T hρT hDT hDc hDr (kL i₀) (kU i₀) hkLp hkUp
    hkLc hkUc (hkL0 i₀) (hkU0 i₀) A C Fc G hA hCL hCU hFcap hG M hMI hMean hEq
  obtain ⟨hCostI,_,_⟩ := integral_time_terminalDensity_eq_integral_stopped_weighted
    D c hDM hDp hcp ρ hρ T hρT hDT Cc hCcost
  have hUpperI : Integrable (fun ω => upper (ρ ω) ω) Q := by
    have hm := (weightedInterval_measurable_stop hUpperP ρ hρ).mono
      (hρ.measurableSpace_le_of_le (fun ω => WithTop.coe_le_coe.mpr (hρT ω)))
    exact Integrable.of_bound hm.aestronglyMeasurable (Ec : ℝ)
      (hQabs.ae_le (hEcap.mono fun ω hω => hω _ le_rfl))
  have hInitial : 0 ≤ ∫ ω, f 0 ω ∂Q := integral_nonneg_of_ae <|
    hQabs.ae_le (hFE.mono fun ω hω => (hω 0 zero_le).1)
  have hTerminal : (∫ ω, f (ρ ω) ω ∂Q) ≤ ∫ ω, upper (ρ ω) ω ∂Q :=
    integral_mono_ae hStopI hUpperI (hQabs.ae_le (hFE.mono fun ω hω => (hω _ le_rfl).2))
  have hGenLe : (∫ ω, -(∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), g r.toNNReal ω) ∂Q) ≤
      ∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c r.toNNReal ω) ∂Q := by
    apply integral_mono_ae hGenI.neg hCostI
    apply hQabs.ae_le
    filter_upwards [hG,hCcost,hGenerator] with ω hGω hCω hGenω
    change -(∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), g r.toNNReal ω) ≤
      ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c r.toNNReal ω
    rw [← integral_neg]
    apply setIntegral_mono_on
      (weightedInterval_time_test_integrableOn hgp ω (ρ ω) G hGω).neg
      (weightedInterval_time_test_integrableOn hcp ω (ρ ω) Cc hCω) measurableSet_Ioc
    intro r hr
    have ht := Real.toNNReal_le_iff_le_coe.mpr hr.2
    exact (neg_le_neg (hGenω _ ht)).trans_eq (neg_neg _)
  rw [integral_neg] at hGenLe
  refine ⟨hPushI,hUpperI,hCostI,?_⟩
  change (∫ ω, (kL i₀ ω (ρ ω) + kU i₀ ω (ρ ω)) ∂Q) ≤
    (∫ ω, upper (ρ ω) ω ∂Q) + ∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), c r.toNNReal ω) ∂Q
  rw [hIdentity]
  linarith only [hInitial,hTerminal,hGenLe]

end InterlacingDiffusions.Stochastic
