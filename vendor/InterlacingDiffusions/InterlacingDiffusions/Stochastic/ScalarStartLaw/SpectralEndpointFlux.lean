module

public import InterlacingDiffusions.Analysis.ScalarPoissonEnergy
public import InterlacingDiffusions.Analysis.ScalarDiffusionSmoothStep
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMeasure
import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation

/-! Endpoint control for the scale derivatives in §3.9.2 of
arXiv:1607.07182v3. A separating smooth step detects the endpoint flux
through the integrated generator identity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Global bound for the smooth separating step. -/
theorem norm_scalarSmoothStep_le_one (p q x : ℝ) : ‖scalarSmoothStep p q x‖ ≤ 1 := by
  rw [scalarSmoothStep,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem setIntegral_scalarSpeedMeasure_eq_weight
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) {A : Set ℝ} (hA : MeasurableSet A)
    (g : ℝ → ℝ) :
    (∫ x in A, g x ∂scalarSpeedMeasure a b I c k) =
      ∫ x in I ∩ A, scalarSpeedDensity a b c k x * g x := by
  have hm := (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal
  rw [scalarSpeedMeasure,restrict_withDensity hA,
    integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← Measure.restrict_restrict R.isOpen.measurableSet, ← integral_indicator R.isOpen.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (scalarSpeedWeight_nonneg R hk x),smul_eq_mul]
    by_cases hx : x ∈ I
    · rw [scalarSpeedWeight, indicator_of_mem hx, indicator_of_mem hx]
    · rw [scalarSpeedWeight, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

/-- The actual speed measure is carried by the open state interval. -/
theorem ae_mem_scalarSpeedMeasure {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) (c k : ℝ) :
    ∀ᵐ x ∂scalarSpeedMeasure a b I c k, x ∈ I :=
  ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R)

set_option maxHeartbeats 1100000 in
/-- A scalar eigenfunction with the reversible generator pairing for smooth
steps has a scale derivative given by its signed upper speed tail. -/
theorem scaleFlux_eq_upperTail_of_eigenfunction_pairing
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ 2 φ I)
    (hφi : Integrable φ (scalarSpeedMeasure a b I c k))
    (rate : ℝ) (hEigen : EqOn (scalarDiffusionGenerator a b φ) (fun x => -rate * φ x) I)
    (hPair : ∀ p q : ℝ, p < q → Icc p q ⊆ I →
      (∫ x, φ x * scalarDiffusionGenerator a b (scalarSmoothStep p q) x
        ∂scalarSpeedMeasure a b I c k) =
          -rate * ∫ x, φ x * scalarSmoothStep p q x ∂scalarSpeedMeasure a b I c k)
    {y : ℝ} (hy : y ∈ I) :
    scalarScaleFlux a b c k φ y = rate * ∫ x in Ioi y, φ x ∂scalarSpeedMeasure a b I c k := by
  let μ := scalarSpeedMeasure a b I c k
  obtain ⟨l, u, hly, hyu, hI⟩ := scalar_open_interval_margin R.isOpen hy
  let p := (2*l+y)/3
  let q := (l+2*y)/3
  have hlp : l < p := by dsimp [p]; linarith
  have hpq : p < q := by dsimp [p,q]; linarith
  have hqy : q < y := by dsimp [q]; linarith
  have hIly : Icc l y ⊆ I := (Icc_subset_Icc le_rfl hyu.le).trans hI
  have hIpq : Icc p q ⊆ I := (Icc_subset_Icc hlp.le hqy.le).trans hIly
  have hl : l ∈ I := hIly ⟨le_rfl,hly.le⟩
  let f := scalarSmoothStep p q
  have hf : ContDiff ℝ 2 f := scalarSmoothStep_contDiff p q
  have hf0 : f l = 0 := scalarSmoothStep_zero hpq hlp.le
  have hf1 : f y = 1 := scalarSmoothStep_one hpq hqy.le
  have hJet (x : ℝ) (hx : x ∉ Icc p q) :
      deriv f x = 0 ∧ scalarDiffusionGenerator a b f x = 0 := by
    obtain ⟨h1,h2⟩ := scalarSmoothStep_jets_zero_off_segment hpq hx
    have h2' : deriv (deriv f) x = 0 := by
      simpa only [f,show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,
        iteratedDeriv_zero] using h2
    have h1' : deriv f x = 0 := h1
    simp only [scalarDiffusionGenerator,h1',h2',mul_zero,add_zero,and_self]
  have hFluxL : scalarScaleFlux a b c k f l = 0 := by
    rw [scalarScaleFlux,(hJet l (fun h => hlp.not_ge h.1)).1,zero_div]
  have hFluxY : scalarScaleFlux a b c k f y = 0 := by
    rw [scalarScaleFlux,(hJet y (fun h => hqy.not_ge h.2)).1,zero_div]
  have hLf :
      (∫ x, φ x * scalarDiffusionGenerator a b f x ∂μ) =
        ∫ x in l..y, scalarSpeedDensity a b c k x * φ x * scalarDiffusionGenerator a b f x := by
    have hg : (fun x => φ x * scalarDiffusionGenerator a b f x) =
        (Icc l y).indicator (fun x => φ x * scalarDiffusionGenerator a b f x) := by
      funext x
      by_cases hx : x ∈ Icc l y
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,(hJet x (fun h => hx
          (Icc_subset_Icc hlp.le hqy.le h))).2,mul_zero]
    conv_lhs => rw [hg,integral_indicator measurableSet_Icc]
    rw [setIntegral_scalarSpeedMeasure_eq_weight R hc hk measurableSet_Icc,
      inter_eq_right.mpr hIly,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hly.le]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have hφfInt : Integrable (fun x => φ x * f x) μ :=
    hφi.mul_bdd hf.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall (norm_scalarSmoothStep_le_one p q))
  have hSplit :
      (∫ x, φ x * f x ∂μ) =
        (∫ x in Icc l y, φ x * f x ∂μ) + ∫ x in Ioi y, φ x ∂μ := by
    have he : (fun x => φ x * f x) =
        fun x => (Icc l y).indicator (fun x => φ x * f x) x + (Ioi y).indicator φ x := by
      funext x
      by_cases hx : x ∈ Icc l y
      · rw [indicator_of_mem hx,indicator_of_notMem (show x ∉ Ioi y from hx.2.not_gt),add_zero]
      · rw [indicator_of_notMem hx,zero_add]
        by_cases hxy : y < x
        · have hfX : f x = 1 := scalarSmoothStep_one hpq (hqy.le.trans hxy.le)
          rw [indicator_of_mem (show x ∈ Ioi y from hxy),hfX,mul_one]
        · have hxl : x < l := lt_of_not_ge (fun h => hx ⟨h,le_of_not_gt hxy⟩)
          have hfX : f x = 0 := scalarSmoothStep_zero hpq (hxl.le.trans hlp.le)
          rw [indicator_of_notMem (show x ∉ Ioi y from hxy),hfX,mul_zero]
    conv_lhs => rw [he,integral_add
      (hφfInt.integrableOn.integrable_indicator measurableSet_Icc)
      (hφi.integrableOn.integrable_indicator measurableSet_Ioi),
      integral_indicator measurableSet_Icc,integral_indicator measurableSet_Ioi]
  have hφLf :
      (∫ x in l..y, scalarSpeedDensity a b c k x * f x * scalarDiffusionGenerator a b φ x) =
        -rate * ∫ x in Icc l y, φ x * f x ∂μ := by
    rw [setIntegral_scalarSpeedMeasure_eq_weight R hc hk measurableSet_Icc,
      inter_eq_right.mpr hIly,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hly.le,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [hEigen (hIly (by simpa only [uIcc_of_le hly.le] using hx))]
    ring
  let F (x : ℝ) := scalarScaleDensity a b c k x *
    scalarScaleFlux a b c k φ x * scalarScaleFlux a b c k f x
  have hFC : ContinuousOn F (Icc l y) :=
    (((R.scaleDensity_continuousOn hc k).mul (R.scaleFlux_continuousOn hφ hc hk)).mul
      (R.scaleFlux_continuousOn hf.contDiffOn hc hk)).mono hIly
  have h1i : IntervalIntegrable
      (fun x => scalarSpeedDensity a b c k x * φ x * scalarDiffusionGenerator a b f x)
      volume l y :=
    ((((R.speedDensity_continuousOn hc hk).mul hφ.continuousOn).mul
      (R.generator_continuousOn hf.contDiffOn)).mono hIly).intervalIntegrable_of_Icc hly.le
  have h2i : IntervalIntegrable
      (fun x => scalarSpeedDensity a b c k x * f x * scalarDiffusionGenerator a b φ x)
      volume l y :=
    ((((R.speedDensity_continuousOn hc hk).mul hf.continuous.continuousOn).mul
      (R.generator_continuousOn hφ)).mono hIly).intervalIntegrable_of_Icc hly.le
  have h1 := R.integral_scaleFlux_pairing hφ hf.contDiffOn hc hk hl hy
  change (∫ x in l..y, F x +
      scalarSpeedDensity a b c k x * φ x * scalarDiffusionGenerator a b f x) = _ at h1
  rw [intervalIntegral.integral_add (hFC.intervalIntegrable_of_Icc hly.le) h1i,
    hFluxL,hFluxY,mul_zero,mul_zero,sub_zero,← hLf] at h1
  have h2 := R.integral_scaleFlux_pairing hf.contDiffOn hφ hc hk hl hy
  have hComm (x : ℝ) : scalarScaleDensity a b c k x *
      scalarScaleFlux a b c k f x * scalarScaleFlux a b c k φ x = F x := by
    unfold F
    ring
  simp_rw [hComm] at h2
  rw [intervalIntegral.integral_add (hFC.intervalIntegrable_of_Icc hly.le) h2i,
    hφLf,hf0,hf1,zero_mul,one_mul,sub_zero] at h2
  have h := hPair p q hpq hIpq
  change (∫ x, φ x * scalarDiffusionGenerator a b f x ∂μ) =
    -rate * ∫ x, φ x * f x ∂μ at h
  rw [hSplit] at h
  linarith only [h,h1,h2]

/-- The two tails differ by the total signed mass. In the eigenfunction
case the conservative eigenrelation annihilates this mass after
multiplication by the eigenvalue. -/
theorem scaleFlux_eq_lowerTail_of_rate_mul_integral_eq_zero
    {a b : ℝ → ℝ} {I : Set ℝ} {c k : ℝ} {φ : ℝ → ℝ} {rate : ℝ}
    (hInt : Integrable φ (scalarSpeedMeasure a b I c k))
    (hMass : rate * ∫ x, φ x ∂scalarSpeedMeasure a b I c k = 0)
    {y : ℝ}
    (hUpper : scalarScaleFlux a b c k φ y =
      rate * ∫ x in Ioi y, φ x ∂scalarSpeedMeasure a b I c k) :
    scalarScaleFlux a b c k φ y =
      -rate * ∫ x in Iic y, φ x ∂scalarSpeedMeasure a b I c k := by
  have h := integral_add_compl measurableSet_Iic hInt (s := Iic y)
  rw [compl_Iic] at h
  have hp := congrArg (rate * ·) h
  rw [mul_add,hMass] at hp
  rw [hUpper]
  linarith only [hp]

/-- Uniform bound for the scale derivative throughout the source interval. -/
theorem norm_scaleFlux_le_of_upperTail
    {a b : ℝ → ℝ} {I : Set ℝ} {c k : ℝ} {φ : ℝ → ℝ} {rate : ℝ}
    (hInt : Integrable φ (scalarSpeedMeasure a b I c k)) {y : ℝ}
    (hUpper : scalarScaleFlux a b c k φ y =
      rate * ∫ x in Ioi y, φ x ∂scalarSpeedMeasure a b I c k) :
    ‖scalarScaleFlux a b c k φ y‖ ≤
      ‖rate‖ * ∫ x, ‖φ x‖ ∂scalarSpeedMeasure a b I c k := by
  rw [hUpper,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hInt.norm (Eventually.of_forall fun _ => norm_nonneg _))

private theorem tendsto_setIntegral_zero_of_absent_ae
    {α : Type*} (μ : Measure ℝ) {φ : ℝ → ℝ} (hInt : Integrable φ μ)
    {f : Filter α} [f.IsCountablyGenerated] (A : α → Set ℝ)
    (hA : ∀ y, MeasurableSet (A y))
    (hAbsent : ∀ᵐ x ∂μ, ∀ᶠ y in f, x ∉ A y) :
    Tendsto (fun y => ∫ x in A y, φ x ∂μ) f (𝓝 0) := by
  have h : Tendsto (fun y => ∫ x, (A y).indicator φ x ∂μ) f (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖)
    · exact Eventually.of_forall fun y => hInt.aestronglyMeasurable.indicator (hA y)
    · exact Eventually.of_forall fun y => Eventually.of_forall fun x => by
        by_cases hx : x ∈ A y
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx,norm_zero]
          exact norm_nonneg _
    · exact hInt.norm
    · filter_upwards [hAbsent] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with y hy using (indicator_of_notMem hy φ).symm
  have hEq (y : α) : (∫ x, (A y).indicator φ x ∂μ) = ∫ x in A y, φ x ∂μ :=
    integral_indicator (hA y)
  simpa only [integral_zero,hEq] using h

/-- The upper speed-tail formula implies zero flux at a finite or
infinite right endpoint. -/
theorem tendsto_scaleFlux_right_of_upperTail
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} {φ : ℝ → ℝ} {rate : ℝ}
    (hInt : Integrable φ (scalarSpeedMeasure a b I c k))
    (hUpper : ∀ y ∈ I, scalarScaleFlux a b c k φ y =
      rate * ∫ x in Ioi y, φ x ∂scalarSpeedMeasure a b I c k)
    {r : EReal} (hr : ∀ x ∈ I, (x : EReal) < r)
    {f : Filter ℝ} [f.IsCountablyGenerated] (hMem : ∀ᶠ y in f, y ∈ I)
    (hApproach : Tendsto Real.toEReal f (𝓝 r)) :
    Tendsto (scalarScaleFlux a b c k φ) f (𝓝 0) := by
  have hTail := tendsto_setIntegral_zero_of_absent_ae
    (scalarSpeedMeasure a b I c k) hInt Ioi (fun _ => measurableSet_Ioi) (by
      filter_upwards [ae_mem_scalarSpeedMeasure R c k] with x hx
      filter_upwards [hApproach.eventually (Ioi_mem_nhds (hr x hx))] with y hy
      exact not_lt_of_ge (EReal.coe_lt_coe_iff.mp hy).le)
  have h := tendsto_const_nhds.mul hTail (a := rate)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hMem] with y hy using (hUpper y hy).symm

/-- The lower speed-tail formula implies zero flux at a finite or
infinite left endpoint. -/
theorem tendsto_scaleFlux_left_of_lowerTail
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} {φ : ℝ → ℝ} {rate : ℝ}
    (hInt : Integrable φ (scalarSpeedMeasure a b I c k))
    (hLower : ∀ y ∈ I, scalarScaleFlux a b c k φ y =
      -rate * ∫ x in Iic y, φ x ∂scalarSpeedMeasure a b I c k)
    {l : EReal} (hl : ∀ x ∈ I, l < (x : EReal))
    {f : Filter ℝ} [f.IsCountablyGenerated] (hMem : ∀ᶠ y in f, y ∈ I)
    (hApproach : Tendsto Real.toEReal f (𝓝 l)) :
    Tendsto (scalarScaleFlux a b c k φ) f (𝓝 0) := by
  have hTail := tendsto_setIntegral_zero_of_absent_ae
    (scalarSpeedMeasure a b I c k) hInt Iic (fun _ => measurableSet_Iic) (by
      filter_upwards [ae_mem_scalarSpeedMeasure R c k] with x hx
      filter_upwards [hApproach.eventually (Iio_mem_nhds (hl x hx))] with y hy
      exact not_le_of_gt (EReal.coe_lt_coe_iff.mp hy))
  have h := tendsto_const_nhds.mul hTail (a := -rate)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hMem] with y hy using (hLower y hy).symm

/-- Both actual compact endpoint values vanish along the exhaustion of
the interval. This avoids choosing any finite endpoint convention. -/
theorem tendsto_scaleFlux_compact_endpoints_of_tails
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k x : ℝ} {φ : ℝ → ℝ} {rate : ℝ} (E : ScalarInteriorExhaustion I x)
    (hInt : Integrable φ (scalarSpeedMeasure a b I c k))
    (hTails : ∀ y ∈ I, scalarScaleFlux a b c k φ y =
      rate * ∫ w in Ioi y, φ w ∂scalarSpeedMeasure a b I c k ∧
      scalarScaleFlux a b c k φ y =
        -rate * ∫ w in Iic y, φ w ∂scalarSpeedMeasure a b I c k) :
    Tendsto (fun n => scalarScaleFlux a b c k φ (E.lower n)) atTop (𝓝 0) ∧
      Tendsto (fun n => scalarScaleFlux a b c k φ (E.upper n)) atTop (𝓝 0) := by
  let μ := scalarSpeedMeasure a b I c k
  have hTop n : E.lower n ≤ E.upper n := ((E.lower_initial n).trans (E.upper_initial n)).le
  have hL := tendsto_setIntegral_zero_of_absent_ae μ hInt (f := atTop)
    (fun n => Iic (E.lower n)) (fun _ => measurableSet_Iic) (by
      filter_upwards [ae_mem_scalarSpeedMeasure R c k] with w hw
      obtain ⟨N,hN⟩ := E.covers w hw
      filter_upwards [eventually_ge_atTop N] with n hn
      exact not_le_of_gt ((E.lower_antitone hn).trans_lt hN.1))
  have hU := tendsto_setIntegral_zero_of_absent_ae μ hInt (f := atTop)
    (fun n => Ioi (E.upper n)) (fun _ => measurableSet_Ioi) (by
      filter_upwards [ae_mem_scalarSpeedMeasure R c k] with w hw
      obtain ⟨N,hN⟩ := E.covers w hw
      filter_upwards [eventually_ge_atTop N] with n hn
      exact not_lt_of_ge (hN.2.le.trans (E.upper_monotone hn)))
  have h₁ := tendsto_const_nhds.mul hL (a := -rate)
  have h₂ := tendsto_const_nhds.mul hU (a := rate)
  simp only [mul_zero] at h₁ h₂
  exact ⟨h₁.congr (fun n => (hTails _ (E.inside n ⟨le_rfl,hTop n⟩)).2.symm),
    h₂.congr (fun n => (hTails _ (E.inside n ⟨hTop n,le_rfl⟩)).1.symm)⟩

/-- The dual differential eigenrelation in Proposition 3.39 uses the
compatible speed/scale normalization. It needs only (R) and a genuine
C² interior scalar eigenfunction. -/
theorem scaleFlux_dual_differential_eigenfunction
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ 2 φ I) (rate : ℝ)
    (hEigen : EqOn (scalarDiffusionGenerator a b φ) (fun x => -rate * φ x) I) :
    ContDiffOn ℝ 2 (scalarScaleFlux a b c k φ) I ∧
      EqOn (scalarDiffusionGenerator a (fun x => deriv a x - b x)
          (scalarScaleFlux a b c k φ))
        (fun x => -rate * scalarScaleFlux a b c k φ x) I := by
  let J := scalarScaleFlux a b c k φ
  let d (x : ℝ) := deriv a x - b x
  let kD := 1 / (a c * k)
  have hkD : 0 < kD := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hJ (x : ℝ) (hx : x ∈ I) : HasDerivAt J
      (scalarSpeedDensity a b c k x * (-rate * φ x)) x := by
    have h := R.hasDerivAt_scaleFlux hφ hc hk hx
    rwa [hEigen hx] at h
  have hm : ContDiffOn ℝ 1 (scalarSpeedDensity a b c k) I :=
    (R.dual.scaleDensity_contDiffOn (k := kD) hc).congr
      (fun x hx => (R.dual_scaleDensity hc hx hk).symm)
  have hJC : ContDiffOn ℝ 2 J I := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
    refine ⟨fun x hx => (hJ x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hRate : ContDiffOn ℝ 1 (fun _ : ℝ => -rate) I := contDiffOn_const
    have hφ₁ : ContDiffOn ℝ 1 φ I := hφ.of_le (by norm_num)
    exact (hm.mul (hRate.mul hφ₁)).congr (fun x hx => (hJ x hx).deriv)
  refine ⟨hJC,?_⟩
  have hJD : EqOn (scalarScaleFlux a d c kD J) (fun x => -rate * φ x) I := by
    intro x hx
    dsimp only [scalarScaleFlux]
    rw [(hJ x hx).deriv, show scalarScaleDensity a d c kD x = scalarSpeedDensity a b c k x
      from R.dual_scaleDensity hc hx hk]
    field_simp [(R.speedDensity_pos hk hx).ne']
  intro x hx
  have hA := R.dual.hasDerivAt_scaleFlux hJC hc hkD hx
  have hΦ := ((hφ.differentiableOn (by norm_num) x hx).differentiableAt
    (R.isOpen.mem_nhds hx)).hasDerivAt.const_mul (-rate)
  have hB : HasDerivAt (scalarScaleFlux a d c kD J) (-rate * deriv φ x) x :=
    hΦ.congr_of_eventuallyEq (by
      filter_upwards [R.isOpen.mem_nhds hx] with y hy using hJD hy)
  have h := hA.unique hB
  change scalarSpeedDensity a d c kD x * scalarDiffusionGenerator a d J x = _ at h
  rw [show scalarSpeedDensity a d c kD x = scalarScaleDensity a b c k x
    from R.dual_speedDensity hc hx hk] at h
  have hpos := scalarScaleDensity_pos a b c hk x
  change scalarDiffusionGenerator a d J x = -rate * (deriv φ x / scalarScaleDensity a b c k x)
  rw [← mul_div_assoc, eq_div_iff hpos.ne', mul_comm]
  exact h


end InterlacingDiffusions.Stochastic.ScalarStartLaw
