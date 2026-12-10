module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularARowJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularCDRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSmallTimeTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedAction
public import InterlacingDiffusions.Analysis.BlockProductTests

/-! Actual compact scalar tests at time zero for the reversed two-regular
block. Reflected starts range over the full closed physical interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology Interval BoundedContinuousFunction
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "pD" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "κ" => F.ambientReflectedTimeKernel hlu hNull L hb

/-- The physical reflected Lebesgue density tests against its actual law
on every compact interior terminal interval, even from a physical wall. -/
theorem reverseAbsorbedD_setIntegral_eq
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) {r s : ℝ} (hK : Icc r s ⊆ I)
    (g : ℝ → ℝ) :
    (∫ z in Icc r s, g z * pD t x z) = ∫ z in Icc r s, g z ∂κ t x := by
  have hC : ContinuousOn (pD t x) (Icc r s) :=
    (F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull L hb R ht x).mono hK
  have hν : (volume.restrict I).restrict (Icc r s) = volume.restrict (Icc r s) := by
    rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hK]
  have hM : AEMeasurable (pD t x) ((volume.restrict I).restrict (Icc r s)) := by
    rw [hν]
    exact hC.aemeasurable measurableSet_Icc
  rw [F.ambientReflectedTimeKernel_eq_reflectedLebesgueDensity hlu hNull L hb R ht x,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hM.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g measurableSet_Icc,hν]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [ENNReal.toReal_ofReal (F.reflectedLebesgueDensity_nonneg hlu hNull L hb R ht x (hK hz)),
    smul_eq_mul,mul_comm]

/-- The actual reflected D row has its joint compact initial trace for
moving starts anywhere in the closed interval, including either wall. -/
theorem reverseAbsorbedD_test_tendsto_initial
    {T : Type*} {S : Filter T} {x : J} {ξ : T → J} {τ : T → ℝ≥0}
    (hτ : Tendsto τ S (𝓝 0)) (hPos : ∀ᶠ t in S, 0 < τ t)
    (hξ : Tendsto ξ S (𝓝 x)) {r s : ℝ} (hK : Icc r s ⊆ I)
    (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ z ∉ Icc r s, f z = 0) :
    Tendsto (fun t => ∫ z in Icc r s, f z * pD (τ t) (ξ t).val z) S (𝓝 (f x.val)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hB (z : ℝ) : ‖f z‖ ≤ max M 0 := by
    by_cases hz : z ∈ Icc r s
    · exact (hM z hz).trans (le_max_left _ _)
    · rw [hf₀ z hz,norm_zero]
      exact le_max_right _ _
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f,hf⟩
    (2*max M 0) (fun x y => (dist_le_norm_add_norm _ _).trans
      (by change ‖f x‖ + ‖f y‖ ≤ 2 * max M 0; linarith only [hB x,hB y]))
  have h := ((F.reflectedAction_continuous_joint hlu hNull L hb g).tendsto (0,x)).comp
    (hτ.prodMk_nhds hξ)
  have hZero : F.reflectedAction hlu g 0 x.val = f x.val := by
    change F.reflectedAction hlu g ((0 : ℝ≥0) : ℝ) x.val = f x.val
    rw [← F.integral_ambientReflectedTimeKernel hlu hNull L hb,
      F.ambientReflectedTimeKernel_zero_of_mem hlu hNull L hb x.property]
    simp only [integral_dirac]
    rfl
  change Tendsto (fun t => F.reflectedAction hlu g (τ t) (ξ t).val) S
    (𝓝 (F.reflectedAction hlu g 0 x.val)) at h
  rw [hZero] at h
  apply h.congr'
  filter_upwards [hPos] with t ht
  rw [← F.integral_ambientReflectedTimeKernel hlu hNull L hb]
  change (∫ z, f z ∂κ (τ t) (ξ t).val) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf₀]
  exact (F.reverseAbsorbedD_setIntegral_eq hlu hNull L hb R ht (ξ t).val hK f).symm

local notation "mid" => ((l+u)/2)
local notation "m" => scalarSpeedDensity E.diffusion E.drift mid 1
local notation "C" => F.reverseAbsorbedCEntry hlu hNull L hb R

/-- The actual C row is the true terminal derivative of the reflected
D row normalized by the literal dual speed, including physical starts. -/
theorem reverseAbsorbedC_hasDerivAt_terminal_primitive
    {t : ℝ} (ht : 0 < t) (x : ℝ) (z : I) :
    HasDerivAt (fun w => pD t.toNNReal x w / m w) (C t x z.val) z.val := by
  have hmJ : mid ∈ J := ⟨by linarith,by linarith⟩
  have hmEq (q : ℝ) (hq : q ∈ I) :
      m q = scalarSpeedDensity a b mid 1 q := by
    simp only [scalarSpeedDensity,E.diffusion_eq (Ioo_subset_Icc_self hq),
      E.scaleDensity_eq hmJ (Ioo_subset_Icc_self hq)]
  apply (F.reflectedRelativeDensity_hasDerivAt_start hlu hNull L hb R ht x z).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds z.property] with w hw
  change scalarSpeedDensity a b mid 1 w *
    F.reflectedRelativeDensity hlu hNull L hb R t.toNNReal x w / m w = _
  rw [hmEq w hw,mul_div_cancel_left₀ _ (R.speedDensity_pos (c := mid) one_pos hw).ne']
  exact F.reflectedRelativeDensity_symm hlu hNull L hb R t.toNNReal x w

/-- Integration by parts tests the literal C row by the actual reflected
law acting on the negative speed-normalized derivative of the test. -/
theorem reverseAbsorbedC_setIntegral_eq
    {r s t x : ℝ} (hrs : r ≤ s) (hK : Icc r s ⊆ I) (ht : 0 < t) (hx : x ∈ J)
    (f f' : ℝ → ℝ) (hf : ∀ z ∈ Icc r s, HasDerivAt f (f' z) z)
    (hf' : ContinuousOn f' (Icc r s)) (hr : f r = 0) (hs : f s = 0) :
    (∫ z in Icc r s, f z * C t x z) =
      -(∫ z in Icc r s, (f' z / m z) * pD t.toNNReal x z) := by
  have hder (z : ℝ) (hz : z ∈ Icc r s) :
      HasDerivAt (fun w => pD t.toNNReal x w / m w) (C t x z) z :=
    F.reverseAbsorbedC_hasDerivAt_terminal_primitive hlu hNull L hb R ht x ⟨z,hK hz⟩
  let e (z : ℝ) : ℝ × ℝ × ℝ := (t,x,z)
  have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hMap : MapsTo e (Icc r s) (Ioi (0 : ℝ) ×ˢ (J ×ˢ I)) :=
    fun z hz => ⟨ht,hx,hK hz⟩
  have hC₀ : ContinuousOn (fun z : ℝ × ℝ × ℝ => C z.1 z.2.1 z.2.2)
      (Ioi (0 : ℝ) ×ˢ (J ×ˢ I)) := F.reverseAbsorbedCEntry_continuousOn hlu hNull L hb R
  have hC : ContinuousOn (C t x) (Icc r s) := hC₀.comp (f := e) he.continuousOn hMap
  calc
    _ = -(∫ z in Icc r s, f' z * (pD t.toNNReal x z / m z)) :=
      setIntegral_mul_terminalDeriv_eq_neg hrs f f' (fun z => pD t.toNNReal x z / m z)
        (C t x) hf hder hf' hC hr hs
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by dsimp only; ring

/-- The C row has its compact initial trace for moving reflected starts
on the full closed physical carrier, via its actual terminal primitive. -/
theorem reverseAbsorbedC_test_tendsto_initial
    {T : Type*} {S : Filter T} {x : J} {ξ : T → J} {τ : T → ℝ≥0}
    (hτ : Tendsto τ S (𝓝 0)) (hPos : ∀ᶠ t in S, 0 < τ t)
    (hξ : Tendsto ξ S (𝓝 x)) {r s : ℝ} (hrs : r ≤ s) (hK : Icc r s ⊆ I)
    (f f' : ℝ → ℝ) (hfD : ∀ z ∈ Icc r s, HasDerivAt f (f' z) z)
    (hf' : Continuous f') (hf₀ : ∀ z ∉ Icc r s, f' z = 0)
    (hr : f r = 0) (hs : f s = 0) :
    Tendsto (fun t => ∫ z in Icc r s, f z * C (τ t) (ξ t).val z)
      S (𝓝 (-(f' x.val / m x.val))) := by
  let g (z : ℝ) := f' z / m z
  have hM : Continuous m := continuousOn_univ.mp
    (E.regular.speedDensity_continuousOn (mem_univ mid) one_pos)
  have hg : Continuous g := hf'.div hM
    (fun z => (E.regular.speedDensity_pos (c := mid) one_pos (mem_univ z)).ne')
  have hg₀ (z : ℝ) (hz : z ∉ Icc r s) : g z = 0 := by dsimp [g]; rw [hf₀ z hz,zero_div]
  have h := (F.reverseAbsorbedD_test_tendsto_initial hlu hNull L hb R hτ hPos hξ hK g hg hg₀).neg
  apply h.congr'
  filter_upwards [hPos] with t ht
  have he := F.reverseAbsorbedC_setIntegral_eq hlu hNull L hb R hrs hK
    (NNReal.coe_pos.mpr ht) (ξ t).property f f' hfD hf'.continuousOn hr hs
  simpa only [Real.toNNReal_coe] using he.symm

/-- Ambient terminal representative of the full absorbed cumulative;
its values on the interior are the literal cumulative including atoms. -/
def reverseAbsorbedCDFTestRow (t : ℝ≥0) (x z : ℝ) : ℝ :=
  if hz : z ∈ I then F.reverseAbsorbedRealCDF t (projIcc l u hlu.le x) ⟨z,hz⟩ else 0

include hNull hb in
/-- Positive-time terminal continuity of the actual full cumulative row. -/
theorem reverseAbsorbedCDFTestRow_continuousOn_terminal
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    ContinuousOn (F.reverseAbsorbedCDFTestRow hlu t x) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (F.continuous_reverseAbsorbedRealCDF_joint hlu hNull L hb).comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
      Continuous (fun z : I => ((⟨t,ht⟩ : Ioi (0 : ℝ≥0)),projIcc l u hlu.le x,z)))
  apply h.congr
  intro z
  change F.reverseAbsorbedRealCDF t (projIcc l u hlu.le x) z = F.reverseAbsorbedCDFTestRow hlu t x z.val
  unfold reverseAbsorbedCDFTestRow
  rw [dite_eq_left z.property]

/-- The full cumulative lies in the unit interval at each actual interior
absorbing start. -/
theorem reverseAbsorbedCDFTestRow_mem_unit (t : ℝ≥0) (x z : I) :
    F.reverseAbsorbedCDFTestRow hlu t x.val z.val ∈ Icc (0 : ℝ) 1 := by
  letI : IsProbabilityMeasure (F.absorbedPhysicalLaw t x) :=
    (Measure.isProbabilityMeasure_map_iff
      ((((F.absorbed x).path_adapted t).mono (ℱ.le t)).measurable.aemeasurable)).mpr inferInstance
  simp only [reverseAbsorbedCDFTestRow,dite_eq_left z.property,
    projIcc_of_mem hlu.le (Ioo_subset_Icc_self x.property),reverseAbsorbedRealCDF,
    dite_eq_left x.property]
  exact ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩

variable {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "Rd" => (dualInteriorRegular (E := E))
local notation "pA" => actualLifetimeRegularDensity G Rd hNull hc hk

/-- Actual absorbed-primal A tests are the original killed-law tests. -/
theorem reverseAbsorbedA_setIntegral_eq
    {t : ℝ≥0} (ht : 0 < t) (x : I) {r s : ℝ} (hK : Icc r s ⊆ I)
    (g : ℝ → ℝ) :
    (∫ z in Icc r s, g z * pA t x.val z) = ∫ z in Icc r s, g z ∂G.kernel Rd (x,t) := by
  have hM : Measurable (pA t x.val) :=
    (actualLifetimeRegularDensity_measurable G Rd hNull hc hk).comp
      (measurable_const.prodMk measurable_id : Measurable (fun z : ℝ => ((x,(⟨t,ht⟩ : {s : ℝ≥0 // 0 < s})),z)))
  have hLaw := (actualLifetimeRegularDensity_properties G Rd hNull hc hk ht).1 x
  rw [hLaw.2,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hM.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g measurableSet_Icc]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal ((actualLifetimeRegularDensity_properties G Rd hNull hc hk ht).2.1 x z),
      smul_eq_mul,mul_comm]

/-- The actual killed A row has the compact initial trace for moving
interior starts. No reflected comparison family is a premise. -/
theorem reverseAbsorbedA_test_tendsto_initial
    {T : Type*} {S : Filter T} {x : I} {ξ : T → I} {τ : T → ℝ≥0}
    (hτ : Tendsto τ S (𝓝 0)) (hPos : ∀ᶠ t in S, 0 < τ t)
    (hξ : Tendsto ξ S (𝓝 x)) {r s : ℝ} (hK : Icc r s ⊆ I)
    (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ z ∉ Icc r s, f z = 0) :
    Tendsto (fun t => ∫ z in Icc r s, f z * pA (τ t) (ξ t).val z) S (𝓝 (f x.val)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hB (z : ℝ) : |f z| ≤ max M 0 := by
    by_cases hz : z ∈ Icc r s
    · exact (hM z hz).trans (le_max_left _ _)
    · rw [hf₀ z hz,abs_zero]
      exact le_max_right _ _
  have h := tendsto_integral_of_scalar_ball_mass (fun t => G.kernel Rd (ξ t,τ t)) x.val
    (fun t => G.kernel_mass_le_one Rd (ξ t,τ t))
    (fun δ hδ => lifetime_kernel_real_ball_tendsto_one_of_tendsto G Rd hξ hτ hδ)
    f hf.measurable hf.continuousAt (le_max_right _ _) hB
  apply h.congr'
  filter_upwards [hPos] with t ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf₀]
  exact (reverseAbsorbedA_setIntegral_eq hNull G hc hk ht (ξ t) hK f).symm

include G in
/-- The full absorbed CDF retains both endpoint masses and converges to
the inclusive initial step away from its threshold. -/
theorem reverseAbsorbedFullCDF_tendsto_initial_of_ne
    {T : Type*} {S : Filter T} {x : I} {ξ : T → I} {τ : T → ℝ≥0}
    (hτ : Tendsto τ S (𝓝 0)) (hξ : Tendsto ξ S (𝓝 x))
    (z : I) (hne : z.val ≠ x.val) :
    Tendsto (fun t => F.reverseAbsorbedRealCDF (τ t)
      ⟨(ξ t).val,Ioo_subset_Icc_self (ξ t).property⟩ z) S
      (𝓝 (if x.val ≤ z.val then 1 else 0)) := by
  let μ (t : T) := F.absorbedPhysicalLaw (τ t) (ξ t)
  let hp (t : T) : IsProbabilityMeasure (μ t) :=
    Measure.isProbabilityMeasure_map_iff
      ((((F.absorbed (ξ t)).path_adapted (τ t)).mono (ℱ.le (τ t))).measurable.aemeasurable) |>.mpr inferInstance
  have hMass (t : T) : μ t univ ≤ 1 := by
    letI := hp t
    exact (measure_univ).le
  have hBall (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun t => (μ t).real (Metric.ball x.val δ)) S (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (lifetime_kernel_real_ball_tendsto_one_of_tendsto G Rd hξ hτ hδ) tendsto_const_nhds
    · intro t
      have hLe : G.kernel Rd (ξ t,τ t) ≤ μ t := by
        rw [← F.absorbedPhysicalLaw_restrict_eq_lifetimeKernel G (ξ t) (τ t)]
        exact Measure.restrict_le_self
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hLe _)
    · intro t
      letI := hp t
      exact measureReal_le_one
  let f : ℝ → ℝ := (Iic z.val).indicator (fun _ => 1)
  have hfm : Measurable f := measurable_const.indicator measurableSet_Iic
  have hfc : ContinuousAt f x.val := by
    rcases lt_or_gt_of_ne hne with h | h
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x.val).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact indicator_of_notMem (show y ∉ Iic z.val from not_le.mpr hy) _
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) x.val).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy
      exact indicator_of_mem (show y ∈ Iic z.val from hy.le) _
  have hB (y : ℝ) : |f y| ≤ 1 := by
    by_cases hy : y ∈ Iic z.val <;> simp [f,hy]
  have h := tendsto_integral_of_scalar_ball_mass μ x.val hMass hBall
    f hfm hfc zero_le_one hB
  have hfX : f x.val = if x.val ≤ z.val then 1 else 0 := by
    by_cases hx : x.val ≤ z.val <;> simp [f,hx]
  rw [hfX] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by
    change (∫ y, f y ∂μ t) = _
    rw [show f = (Iic z.val).indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator measurableSet_Iic, setIntegral_const,smul_eq_mul,mul_one]
    simp only [reverseAbsorbedRealCDF,dite_eq_left (ξ t).property]
    rfl

include G hNull hb in
/-- Integrated actual B columns converge with moving interior absorbing
starts. Both finite absorbing masses remain in the cumulative row. -/
theorem reverseAbsorbedB_test_tendsto_initial
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ n, 0 < τ n)
    {x : I} {ξ : ℕ → I} (hξ : Tendsto ξ atTop (𝓝 x))
    {r s : ℝ} (hK : Icc r s ⊆ I)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc r s)) (shift : ℝ) :
    Tendsto (fun n => ∫ z in Icc r s, g z * (m z *
      (F.reverseAbsorbedCDFTestRow hlu (τ n) (ξ n).val z-shift)))
      atTop (𝓝 (∫ z in Icc r s, g z * (m z * ((if x.val ≤ z then 1 else 0)-shift)))) := by
  have hm : ContinuousOn m (Icc r s) :=
    (E.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ _)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mul hm)
  apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc r s))
    (fun _ => max M 0 * (1+‖shift‖))
  · intro n
    have hQ := (F.reverseAbsorbedCDFTestRow_continuousOn_terminal hlu hNull L hb (hPos n) (ξ n).val).mono hK
    exact ((hg.mul (hm.mul (hQ.sub continuousOn_const))).aemeasurable measurableSet_Icc).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have hQ := F.reverseAbsorbedCDFTestRow_mem_unit hlu (τ n) (ξ n) ⟨z,hK hz⟩
    have hNorm : ‖F.reverseAbsorbedCDFTestRow hlu (τ n) (ξ n).val z‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hQ.1] using hQ.2
    rw [← mul_assoc,norm_mul]
    exact mul_le_mul ((hM z hz).trans (le_max_left _ _))
      ((norm_sub_le _ _).trans (add_le_add hNorm le_rfl)) (norm_nonneg _) (le_max_right _ _)
  · have hNot : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ x.val := by simp [ae_iff,measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hNot] with z hz hne
    have h := F.reverseAbsorbedFullCDF_tendsto_initial_of_ne G hτ hξ ⟨z,hK hz⟩ hne
    have h' := ((h.sub_const shift).const_mul (m z)).const_mul (g z)
    apply h'.congr'
    exact Eventually.of_forall fun n => by
      simp only [reverseAbsorbedCDFTestRow,dite_eq_left (hK hz),
        projIcc_of_mem hlu.le (Ioo_subset_Icc_self (ξ n).property)]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
