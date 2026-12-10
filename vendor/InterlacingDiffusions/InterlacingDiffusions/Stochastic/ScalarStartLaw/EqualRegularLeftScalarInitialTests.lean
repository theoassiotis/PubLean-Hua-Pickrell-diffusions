module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftProductTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSmallTimeRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LeftAbsorbedCDFPrimitive

/-! Scalar time-zero limits for signed product tests in the absorbing-left
block. Each limit is an application of weak scalar concentration. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "D₀" => fun (t x z : ℝ) => pd t.toNNReal u v x z
local notation "P₀" => fun (t x z : ℝ) => p t.toNNReal x z
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "Q₀" => absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v


/-- A function continuous on the interior with compact support there is
continuous on the real line. -/
theorem continuous_of_continuousOn_of_zero_outside_interior_compact
    {J I : Set ℝ} (hJ : IsCompact J) (hJI : J ⊆ I) (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) (hzero : ∀ z ∉ J, f z = 0) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ I
  · exact (hf x hx).continuousAt (hI.mem_nhds hx)
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr_of_eventuallyEq
    filter_upwards [hJ.isClosed.isOpen_compl.mem_nhds (show x ∈ Jᶜ from fun h => hx (hJI h))]
      with y hy
    exact hzero y hy

theorem exists_abs_bound_of_continuousOn_of_zero_outside_compact
    {J : Set ℝ} (hJ : IsCompact J) {f : ℝ → ℝ}
    (hf : ContinuousOn f J) (hzero : ∀ z ∉ J, f z = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |f z| ≤ M := by
  obtain ⟨M,hM⟩ := hJ.exists_bound_of_continuousOn hf
  refine ⟨max M 0, le_max_right _ _,fun z => ?_⟩
  by_cases hz : z ∈ J
  · exact (hM z hz).trans (le_max_left _ _)
  · rw [hzero z hz,abs_zero]
    exact le_max_right _ _

include X R hNull hc hk in
set_option maxHeartbeats 1000000 in
/-- The true killed primal column converges to a scalar point evaluation
for a moving interior start and vanishing time. -/
theorem absorbingLeft_P_test_tendsto_initial
    {T : Type*} {F : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ F (𝓝 0))
    (hPos : ∀ᶠ t in F, 0 < τ t) {x : I} {ξ : T → I} (hξ : Tendsto ξ F (𝓝 x))
    {l r : ℝ} (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ z ∉ Icc l r, f z = 0) :
    Tendsto (fun t => ∫ z in Icc l r, f z * p (τ t) (ξ t).val z) F (𝓝 (f x.val)) := by
  let μ (t : T) := X.kernel R (ξ t,τ t)
  obtain ⟨M,hM,hB⟩ := exists_abs_bound_of_continuousOn_of_zero_outside_compact
    isCompact_Icc hf.continuousOn hf₀
  have h := tendsto_integral_of_scalar_ball_mass μ x.val (fun t => X.kernel_mass_le_one R (ξ t,τ t))
    (fun δ hδ => lifetime_kernel_real_ball_tendsto_one_of_tendsto X R hξ hτ hδ)
    f hf.measurable hf.continuousAt hM hB
  apply h.congr'
  filter_upwards [hPos] with t ht
  change (∫ z, f z ∂μ t) = ∫ z in Icc l r, f z * p (τ t) (ξ t).val z
  let d := p (τ t) (ξ t).val
  have hp := actualLifetimeRegularDensity_properties X R hNull hc hk ht
  have hμ : μ t = (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (d z)) := (hp.1 (ξ t)).2
  have hm : AEMeasurable d (volume.restrict (Icc l r)) := (hp.1 (ξ t)).1.aemeasurable.mono_measure
    Measure.restrict_le_self
  calc
    _ = ∫ z in Icc l r, f z ∂μ t :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hf₀).symm
    _ = ∫ z in Icc l r, (ENNReal.ofReal (d z)).toReal • f z := by
      rw [hμ]
      exact setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f measurableSet_Icc
    _ = _ := integral_congr_ae (Eventually.of_forall fun z => by
      change (ENNReal.ofReal (d z)).toReal * f z = f z * d z
      rw [ENNReal.toReal_ofReal (show 0 ≤ d z from hp.2.1 (ξ t) z),mul_comm])

include hd q₀ huv hEnd in
/-- The actual one-wall dual column converges to the point evaluation
for a moving interior start and vanishing time. -/
theorem absorbingLeft_D_test_tendsto_initial
    (U : LifetimeScalarKernelFamily a d E hB ℱ hBa hind)
    {T : Type*} {F : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ F (𝓝 0))
    (hPos : ∀ᶠ t in F, 0 < τ t) {x : I} {ξ : T → I} (hξ : Tendsto ξ F (𝓝 x))
    {l r : ℝ} (hJ : Icc l r ⊆ I)
    (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ z ∉ Icc l r, f z = 0) :
    Tendsto (fun t => ∫ z in Icc l r, pd (τ t) u v (ξ t).val z * f z) F (𝓝 (f x.val)) := by
  let μ (t : T) := Y.realTimeKernel hNull R' D' L hbd hρ hNoise (τ t) (ξ t).val
  have hN := regularAbsorbingLeft_dual_opposite_nonregular R R' hd hc hk q₀ hEnd
  have hM (t : T) : μ t univ ≤ 1 :=
    Y.realStartKernel_mass_le_one hNull R' D' L hbd hρ hNoise ((ξ t).val,τ t)
  obtain ⟨M,hM₀,hB⟩ := exists_abs_bound_of_continuousOn_of_zero_outside_compact
    isCompact_Icc hf.continuousOn hf₀
  have h := tendsto_integral_of_scalar_ball_mass μ x.val hM
    (fun δ hδ => Y.realTimeKernel_real_ball_tendsto_one_of_tendsto U R' D' hNull
      L hbd hρ hNoise hξ hτ hδ) f hf.measurable hf.continuousAt hM₀ hB
  apply h.congr'
  filter_upwards [hPos] with t ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf₀]
  rw [show μ t = _ from Y.realTimeKernel_eq_withDensity_averagedDensity_insertWall
    G R' D' hNull hc hkd L hbd hρ hNoise q₀ u v huv hN ht (mem_insert_of_mem wall (ξ t).property)]
  have hA : ContinuousOn (pd (τ t) u v (ξ t).val) (Icc l r) :=
    (Y.averagedDensity_continuousOn_terminal G hNull R' D' L hbd hρ hNoise hc hkd
      q₀.property hN ht u v (ξ t) huv.le).mono hJ
  have hm := (hA.aemeasurable (μ := volume) measurableSet_Icc).ennreal_ofReal
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (by rwa [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hJ])
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hJ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [ENNReal.toReal_ofReal (Y.averagedDensity_nonneg_insertWall G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hN ht (mem_insert_of_mem wall (ξ t).property) (hJ hz)),smul_eq_mul]

include X R hNull hc hk q₀ in
/-- The full absorbing primal CDF converges to the inclusive initial
step away from its threshold, even for moving interior starts. -/
theorem absorbingLeft_CDF_tendsto_initial_of_ne
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    {T : Type*} {F : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ F (𝓝 0))
    {x : I} {ξ : T → I} (hξ : Tendsto ξ F (𝓝 x)) (z : I) (hz : z.val ≠ x.val) :
    Tendsto (fun t => X.absorbedRealCDF (τ t) (ξ t).val z.val) F
      (𝓝 (if x.val ≤ z.val then 1 else 0)) := by
  let f : ℝ → ℝ := (Ioi z.val).indicator (fun _ => 1)
  have hfc : ContinuousAt f x.val := by
    rcases lt_or_gt_of_ne hz with h | h
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) x.val).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact indicator_of_mem hy _
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x.val).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy
      exact indicator_of_notMem (fun hy' => (not_lt_of_gt hy) hy') _
  have hfm : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hb (y : ℝ) : |f y| ≤ 1 := by
    by_cases hy : y ∈ Ioi z.val <;> simp [f,hy]
  let μ (t : T) := X.kernel R (ξ t,τ t)
  have h := tendsto_integral_of_scalar_ball_mass μ x.val (fun t => X.kernel_mass_le_one R (ξ t,τ t))
    (fun δ hδ => lifetime_kernel_real_ball_tendsto_one_of_tendsto X R hξ hτ hδ)
    f hfm hfc zero_le_one hb
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hID : 1-f x.val = (if x.val ≤ z.val then (1 : ℝ) else 0) := by
    by_cases hx : x.val ≤ z.val
    · simp [f,hx,not_lt.mpr hx]
    · simp [f,hx,lt_of_not_ge hx]
  rw [hID] at hlim
  apply hlim.congr'
  exact Eventually.of_forall fun t => by
    change 1 - (∫ y, f y ∂μ t) = X.absorbedRealCDF (τ t) (ξ t).val z.val
    have hNA (y : I) := (X.interior y).upper_endpoint_measure_zero_of_fellerSigma_eq_top
      (fun N _ hN => hNull N hN) R hc hk q₀.property hSigma
    rw [X.absorbedRealCDF_eq_one_sub_integral_Ioi_of_no_upper_arrival R hNull hNA
      z.property (ξ t).property]
    rw [show X.realTimeKernel R (τ t) (ξ t).val = μ t from
      X.realStartKernel_apply_of_mem R ((ξ t).val,τ t) (ξ t).property]
    rfl


include Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv in
/-- The actual weighted cumulative column converges to its initial
indicator column, integrated over the compact terminal interval. -/
theorem absorbingLeft_B_test_tendsto_initial
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ n, 0 < τ n)
    {x : I} {ξ : ℕ → I} (hξ : Tendsto ξ atTop (𝓝 x))
    {l r : ℝ} (hJ : Icc l r ⊆ I)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l r)) (shift : ℝ) :
    Tendsto (fun n => ∫ z in Icc l r, f z * (mhat z * (X.absorbedRealCDF (τ n) (ξ n).val z-shift)))
      atTop (𝓝 (∫ z in Icc l r, f z * (mhat z * ((if x.val ≤ z then 1 else 0)-shift)))) := by
  have hEnd' : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤ := Or.inl hSigma
  have hM : ContinuousOn (fun z => f z * mhat z) (Icc l r) :=
    hf.mul ((R.scaleDensity_continuousOn hc k).mono hJ)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  let F (n : ℕ) (z : ℝ) := f z * (mhat z * (X.absorbedRealCDF (τ n) (ξ n).val z-shift))
  have hNe (n : ℕ) : (ξ n).val ≠ wall := fun h => D.endpoint_outside (h ▸ (ξ n).property)
  apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc l r))
    (fun _ => max M 0 * (1+‖shift‖))
  · intro n
    have hC := absorbingLeftBlockEntry_continuousOn_terminal X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd'
      (fun _ _ => shift : Matrix (Fin 1) (Fin 1) ℝ) (.inl 0) (.inr 0)
      (NNReal.coe_pos.mpr (hPos n)) (mem_insert_of_mem wall (ξ n).property)
    have hC' : ContinuousOn (F n) (Icc l r) := hf.mul ((hC.mono hJ).congr (fun z _ => by
      change mhat z * (X.absorbedRealCDF (τ n) (ξ n).val z-shift) =
        mhat z * (absorbingLeftBlockCDF (wall := wall) X (τ n : ℝ) (ξ n).val z-shift)
      rw [absorbingLeftBlockCDF,ite_eq_right (hNe n),Real.toNNReal_coe]))
    exact (hC'.aemeasurable measurableSet_Icc).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have hC := X.absorbedRealCDF_mem_unitInterval (t := τ n) (y := z) (ξ n).property
    have hn : ‖X.absorbedRealCDF (τ n) (ξ n).val z‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hC.1] using hC.2
    rw [← mul_assoc,norm_mul]
    exact mul_le_mul ((hM z hz).trans (le_max_left _ _))
      ((norm_sub_le _ _).trans (add_le_add hn le_rfl)) (norm_nonneg _) (le_max_right _ _)
  · have hNot : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ x.val := by simp [ae_iff,measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hNot] with z hz hn
    exact ((absorbingLeft_CDF_tendsto_initial_of_ne X R hNull hc hk q₀ hSigma hτ hξ
      ⟨z,hJ hz⟩ hn).sub_const shift).const_mul _ |>.const_mul _

end InterlacingDiffusions.Stochastic.ScalarStartLaw
