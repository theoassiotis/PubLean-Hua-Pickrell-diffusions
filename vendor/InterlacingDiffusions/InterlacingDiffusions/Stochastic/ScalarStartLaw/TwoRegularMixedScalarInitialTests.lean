module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBlockBoundary
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSmallTimeRows
public import InterlacingDiffusions.Kernel.FiniteSubprobabilityInitialTrace
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Scalar small-time tests for the actual finite mixed rows. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "mid" => (l+u)/2
local notation "J" => Icc l u
local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "p" => F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise

variable {c : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c}
  (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

local notation "I" => Ioo l u

include G hWall hlu in
/-- Convert positive-time compact Lebesgue tests into the actual killed
measure evaluation on the same compact test interval. -/
theorem finiteMixedDensity_setIntegral_eq {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ J) {r s : ℝ} (hK : Icc r s ⊆ I)
    (g : ℝ → ℝ) :
    (∫ z in Icc r s, g z * p t x z) = ∫ z in Icc r s, g z ∂κ t x := by
  have hC : ContinuousOn (p t x) (Icc r s) := by
    have h := (F.actualFiniteMixedDensity_continuousOn_time_start_terminal G hWall hlu hNull R D L hb
      hρ hNoise).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun z hz => ⟨NNReal.coe_pos.mpr ht,hx,Ioo_subset_Icc_self (hK hz)⟩ :
        MapsTo (fun z : ℝ => ((t : ℝ),x,z)) (Icc r s) (Ioi (0:ℝ) ×ˢ (J ×ˢ J)))
    simpa only [Function.comp_def,id_eq,Real.toNNReal_coe] using h
  have hν : (volume.restrict I).restrict (Icc r s) = volume.restrict (Icc r s) := by
    rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hK]
  have hM : AEMeasurable (p t x) ((volume.restrict I).restrict (Icc r s)) := by
    rw [hν]
    exact hC.aemeasurable measurableSet_Icc
  rw [F.realTimeKernel_eq_withDensity_actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise ht x,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hM.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g measurableSet_Icc,hν]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [ENNReal.toReal_ofReal (F.actualFiniteMixedDensity_nonneg G hWall hlu hNull R D L hb hρ hNoise
    ht x (hK hz)),smul_eq_mul,mul_comm]

include G hWall hlu in
/-- The actual nonnegative density has at most unit mass on every
interior compact test interval, uniformly in time and the physical start. -/
theorem finiteMixedDensity_absMass_le_one {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ J) {r s : ℝ} (hK : Icc r s ⊆ I) :
    IntegrableOn (p t x) (Icc r s) volume ∧ (∫ z in Icc r s, |p t x z|) ≤ 1 := by
  have hC : ContinuousOn (p t x) (Icc r s) := by
    have h := (F.actualFiniteMixedDensity_continuousOn_time_start_terminal G hWall hlu hNull R D L hb
      hρ hNoise).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun z hz => ⟨NNReal.coe_pos.mpr ht,hx,Ioo_subset_Icc_self (hK hz)⟩ :
        MapsTo (fun z : ℝ => ((t : ℝ),x,z)) (Icc r s) (Ioi (0:ℝ) ×ˢ (J ×ˢ J)))
    simpa only [Function.comp_def,id_eq,Real.toNNReal_coe] using h
  refine ⟨hC.integrableOn_compact isCompact_Icc,?_⟩
  have hEq : (∫ z in Icc r s, |p t x z|) = ∫ z in Icc r s, (fun _ : ℝ => 1) z * p t x z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [abs_of_nonneg (F.actualFiniteMixedDensity_nonneg G hWall hlu hNull R D L hb hρ hNoise
      ht x (hK hz)),one_mul]
  rw [hEq,F.finiteMixedDensity_setIntegral_eq G hWall hlu hNull R D L hb hρ hNoise ht hx hK,
    setIntegral_const,smul_eq_mul,mul_one]
  have he := (measure_mono (subset_univ (Icc r s))).trans
    (F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise (x,t))
  exact (ENNReal.toReal_mono ENNReal.one_ne_top he).trans_eq ENNReal.toReal_one

include G hWall hlu U in
/-- Both actual finite mixed diagonal scalar entries concentrate at
their interior start as positive time tends to zero. -/
theorem finiteMixedDensity_test_tendsto_initial
    {T : Type*} {S : Filter T} {x : I} {ξ : T → I} {τ : T → ℝ≥0}
    (hτ : Tendsto τ S (𝓝 0)) (hPos : ∀ᶠ t in S, 0 < τ t)
    (hξ : Tendsto ξ S (𝓝 x)) {r s : ℝ} (hK : Icc r s ⊆ I)
    (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ z ∉ Icc r s, f z = 0) :
    Tendsto (fun t => ∫ z in Icc r s, f z * p (τ t) (ξ t).val z) S (𝓝 (f x.val)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hB (z : ℝ) : |f z| ≤ max M 0 := by
    by_cases hz : z ∈ Icc r s
    · exact (hM z hz).trans (le_max_left _ _)
    · rw [hf₀ z hz,abs_zero]
      exact le_max_right _ _
  let μ (t : T) := κ (τ t) (ξ t).val
  have h := tendsto_integral_of_scalar_ball_mass μ x.val
    (fun t => F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise ((ξ t).val,τ t))
    (fun δ hδ => F.realTimeKernel_real_ball_tendsto_one_of_tendsto U R D hNull L hb hρ hNoise hξ hτ hδ)
    f hf.measurable hf.continuousAt (le_max_right _ _) hB
  apply h.congr'
  filter_upwards [hPos] with t ht
  calc
    (∫ z, f z ∂μ t) = ∫ z in Icc r s, f z ∂μ t :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hf₀).symm
    _ = _ := (F.finiteMixedDensity_setIntegral_eq G hWall hlu hNull R D L hb hρ hNoise ht
      (Ioo_subset_Icc_self (ξ t).property) hK f).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u c : ℝ} {W : ScalarOneWallExhaustion (Ioo l u) false u}
  {E : ScalarInteriorExhaustion (Ioo l u) c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u)) (D : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "Q" => F.actualFiniteMixedFullCDF hNull R D L hb hρ hNoise
local notation "I" => Ioo l u

include U in
/-- The full mixed CDF includes the absorbing atom and tends to the
initial inclusive side away from the initial point. -/
theorem finiteMixedFullCDF_tendsto_initial_of_ne
    {T : Type*} {S : Filter T} {x : I} {ξ : T → I} {τ : T → ℝ≥0}
    (hτ : Tendsto τ S (𝓝 0)) (hξ : Tendsto ξ S (𝓝 x))
    (y : I) (hne : y.val ≠ x.val) :
    Tendsto (fun t => Q (τ t) (ξ t).val y) S (𝓝 (if x.val ≤ y.val then 1 else 0)) := by
  let μ (t : T) := κ (τ t) (ξ t).val
  let f : ℝ → ℝ := (Ioc y.val u).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioc
  have hB (z : ℝ) : |f z| ≤ 1 := by
    by_cases hz : z ∈ Ioc y.val u <;> simp [f,hz]
  have hfc : ContinuousAt f x.val := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hconst : ContinuousAt (fun _ : ℝ => (1:ℝ)) x.val := continuousAt_const
      apply hconst.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds (show x.val ∈ Ioo y.val u from ⟨h,x.property.2⟩)] with z hz
      exact indicator_of_mem (Ioo_subset_Ioc_self hz) _
    · have hconst : ContinuousAt (fun _ : ℝ => (0:ℝ)) x.val := continuousAt_const
      apply hconst.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with z hz
      exact indicator_of_notMem (fun h' : z ∈ Ioc y.val u => (not_lt_of_gt hz) h'.1) _
  have h := tendsto_integral_of_scalar_ball_mass μ x.val
    (fun t => F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise ((ξ t).val,τ t))
    (fun δ hδ => F.realTimeKernel_real_ball_tendsto_one_of_tendsto U R D hNull L hb hρ hNoise hξ hτ hδ)
    f hf hfc zero_le_one hB
  have hEq (t : T) : Q (τ t) (ξ t).val y = 1 - ∫ z, f z ∂μ t := by
    simp [actualFiniteMixedFullCDF,regularWallCDFSide,f,μ,integral_indicator measurableSet_Ioc]
  have hStep : 1 - f x.val = if x.val ≤ y.val then 1 else 0 := by
    by_cases hx : x.val ≤ y.val
    · simp [f,hx,not_lt.mpr hx]
    · simp [f,hx,lt_of_not_ge hx,x.property.2.le]
  rw [← hStep]
  exact ((tendsto_const_nhds (x := (1:ℝ))).sub h).congr'
    (Eventually.of_forall fun t => (hEq t).symm)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
