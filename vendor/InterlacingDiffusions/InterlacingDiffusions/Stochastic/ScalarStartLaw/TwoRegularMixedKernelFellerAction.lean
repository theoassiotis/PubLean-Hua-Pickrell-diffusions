module

public import InterlacingDiffusions.Analysis.LaplaceMomentContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactMixedResolventContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelDensity
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The actual mixed killed kernel acts continuously in its original start
at every positive time. Recover the action from its compact Poisson
resolvent using an actual speed-L² time split. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology InnerProductSpace BoundedContinuousFunction
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {E : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hnoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "J" => Icc l u
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "anchor" => ((l+u)/2)
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) anchor 1
local notation "H" => Lp ℂ 2 ν
local notation "C" => (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hnoise).choose
local notation "hC" => (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hnoise).choose_spec
local notation "q" => F.dominatedRieszRow R D hNull L hb hρ hnoise C hC

private theorem mixed_realTimeKernel_mass_real_le_one (t : ℝ≥0) (x : ℝ) :
    (κ t x).real univ ≤ 1 := by
  change (F.realStartKernel hNull R D L hb hρ hnoise (x,t)).real univ ≤ 1
  simpa only [measureReal_def,ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top
      (F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,t))

include G hWall hlu in
/-- Splitting at a fixed earlier positive time gives time continuity of
the actual L² action uniformly over all original real starts. -/
theorem mixed_l2Action_time_equicontinuous (f : H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ t > 0, dist t t₀ < δ →
      ∀ x : ℝ, ‖(∫ y, f y ∂κ t.toNNReal x) - ∫ y, f y ∂κ t₀.toNNReal x‖ ≤ ε := by
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  have hc : anchor ∈ Ioo l u := ⟨by linarith,by linarith⟩
  intro ε hε
  let r := (t₀/2).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos ht₀)
  have hrt : (r : ℝ) < t₀ := by
    rw [Real.coe_toNNReal _ (half_pos ht₀).le]
    exact half_lt_self ht₀
  let S := F.l2Operator hNull R D L hb hρ hnoise hc one_pos
  let M := Real.sqrt (C r : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hNorm (x : ℝ) : ‖q r x‖ ≤ M := by
    refine (Real.le_sqrt_of_sq_le ?_).trans (le_add_of_nonneg_right zero_le_one)
    have hMass := F.mixed_realTimeKernel_mass_real_le_one hNull R D L hb hρ hnoise r x
    have hProd := mul_le_mul_of_nonneg_left hMass (C r).coe_nonneg
    exact (F.dominatedRieszRow_norm_sq_le R D hNull L hb hρ hnoise C hC hr x).trans
      (by simpa only [mul_one] using hProd)
  let V (t : ℝ) : H := S ((t-(r : ℝ)).toNNReal) f
  have hV : Continuous V :=
    (F.l2Operator_stronglyContinuous hNull R D L hb hρ hnoise hc one_pos f).comp
      (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  have hSplit (t : ℝ) (ht : (r : ℝ) ≤ t) (x : ℝ) :
      (∫ y, f y ∂κ t.toNNReal x) = inner ℂ (q r x) (V t) := by
    have ht₁ : 0 < t.toNNReal := Real.toNNReal_pos.mpr ((NNReal.coe_pos.mpr hr).trans_le ht)
    have hEq : t.toNNReal = r + (t-(r : ℝ)).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add,Real.coe_toNNReal _ (sub_nonneg.mpr ht),
        Real.coe_toNNReal _ (r.coe_nonneg.trans ht)]
      ring
    have hSym := (F.l2Operator_selfAdjoint hNull R D L hb hρ hnoise hc one_pos
      ((t-(r : ℝ)).toNNReal)).isSymmetric
    rw [← F.dominatedRieszRow_eval R D hNull L hb hρ hnoise C hC ht₁ x f,
      hEq,F.dominatedRieszRow_add R D hNull L hb hρ hnoise hc one_pos C hC hr]
    exact hSym _ _
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hV.continuousAt (ε / M) (div_pos hε hM)
  refine ⟨min δ (t₀-r),lt_min hδ (sub_pos.mpr hrt),?_⟩
  intro t _ ht x
  have hrt' : (r : ℝ) ≤ t := by
    have h := ht.trans_le (min_le_right δ (t₀-r))
    rw [Real.dist_eq] at h
    linarith only [(abs_lt.mp h).1]
  have hClose : ‖V t - V t₀‖ ≤ ε/M := by
    rw [← dist_eq_norm]
    exact (hNear (ht.trans_le (min_le_left _ _))).le
  rw [hSplit t hrt',hSplit t₀ hrt.le,← inner_sub_right]
  calc
    _ ≤ ‖q r x‖ * ‖V t-V t₀‖ := norm_inner_le_norm _ _
    _ ≤ M * (ε/M) := mul_le_mul (hNorm x) hClose (norm_nonneg _) hM.le
    _ = ε := by field_simp

include G hWall hlu in
/-- The original positive-time mixed action on a bounded continuous test
that vanishes at the absorbing wall is continuous on the closed physical interval. -/
theorem mixed_realTimeKernel_action_continuousOn_of_absorbing_zero
    (g : ℝ →ᵇ ℝ) (hg : g (if isLower then u else l) = 0)
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    ContinuousOn (fun x => ∫ y, g y ∂κ t₀ x) J := by
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  let m : ℝ≥0 := ⟨‖g‖,norm_nonneg _⟩
  let U (t : ℝ) (x : J) := ∫ y, g y ∂κ t.toNNReal x.val
  have hUm : ∀ x, Measurable (fun t => U t x) := by
    intro x
    have hm : Measurable (fun p : ℝ × ℝ≥0 =>
        ∫ y, g y ∂F.realStartKernel hNull R D L hb hρ hnoise p) :=
      g.continuous.measurable.stronglyMeasurable.integral_kernel.measurable
    exact hm.comp (measurable_const.prodMk measurable_real_toNNReal)
  have hB : ∀ t x, ‖U t x‖ ≤ (m : ℝ) := by
    intro t x
    exact norm_integral_subprobability_le (κ t.toNNReal x.val) (F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise
      (x.val,t.toNNReal)) m.coe_nonneg g.norm_coe_le_norm
  have hMom : ∀ n : ℕ,
      Continuous (fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ)+1)*t) * U t x) := by
    intro n
    exact continuousOn_iff_continuous_domRestrict.mp
      (F.mixed_realTimeKernel_resolvent_continuousOn G hWall hlu hNull R D L hb hρ hnoise
        (show 0 < (n : ℝ)+1 by positivity) g hg)
  let f₀ (y : ℝ) : ℂ := g y
  have hf₀ : MemLp f₀ 2 ν := MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp g.continuous.measurable).aestronglyMeasurable ‖g‖
    (ae_of_all _ fun y => by simpa only [f₀,Complex.norm_real] using g.norm_coe_le_norm y)
  let f := hf₀.toLp f₀
  have hEq (t : ℝ) (ht : 0 < t) (x : J) :
      (∫ y, f y ∂κ t.toNNReal x.val) = (U t x : ℂ) := by
    have hAC : κ t.toNNReal x.val ≪ ν :=
      (hC _ (Real.toNNReal_pos.mpr ht) x.val).absolutelyContinuous.trans Measure.smul_absolutelyContinuous
    rw [integral_congr_ae (hAC.ae_le hf₀.coeFn_toLp)]
    exact integral_complex_ofReal
  have he : ∀ ε > 0, ∃ δ > 0, ∀ t > 0, dist t (t₀ : ℝ) < δ →
      ∀ x : J, ‖U t x-U t₀ x‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,hNear⟩ := F.mixed_l2Action_time_equicontinuous G hWall hlu hNull R D L hb hρ hnoise
      f (NNReal.coe_pos.mpr ht₀) ε hε
    refine ⟨δ,hδ,?_⟩
    intro t ht hdist x
    have h := hNear t ht hdist x.val
    rw [hEq t ht x,hEq t₀ (NNReal.coe_pos.mpr ht₀) x,← Complex.ofReal_sub,Complex.norm_real] at h
    exact h
  have hCont := continuous_of_laplace_moments U m hUm hB hMom (NNReal.coe_pos.mpr ht₀) he
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : J => ∫ y, g y ∂κ t₀ x.val)
  simpa only [U,Real.toNNReal_coe] using hCont


private theorem exists_boundedContinuous_vanishing_close
    (μ : Measure ℝ) [IsFiniteMeasure μ] (z : ℝ) (hz : μ {z} = 0)
    (f : Lp ℂ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ →ᵇ ℂ, g z = 0 ∧ dist f (BoundedContinuousFunction.toLp 2 μ ℂ g) < ε := by
  let T : (ℝ →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ := BoundedContinuousFunction.toLp 2 μ ℂ
  have hd : DenseRange T :=
    BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := Metric.mem_closure_iff.mp (hd f) (ε/2) (half_pos hε)
  have hε' : ENNReal.ofReal (ε/2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε)
  obtain ⟨η,hη,hSmall⟩ := exists_eLpNorm_indicator_le (μ := μ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (g z) hε'
  obtain ⟨U,hzU,hU,hμU⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) {z} η
    (by rw [hz]; exact_mod_cast hη)
  obtain ⟨χ,hχU,hχz,hχI⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl isClosed_singleton
      (disjoint_compl_left_iff.mpr hzU)
  have hbNorm (x : ℝ) : ‖χ x • g z‖ ≤ ‖g z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (hχI x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχI x).2
  let b : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => χ x • g z) (χ.continuous.smul continuous_const) ‖g z‖ hbNorm
  have hb (x : ℝ) : ‖b x‖ ≤ ‖U.indicator (fun _ => g z) x‖ := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact hbNorm x
    · rw [indicator_of_notMem hx]
      change ‖χ x • g z‖ ≤ ‖(0 : ℂ)‖
      have hχ : χ x = 0 := hχU hx
      rw [hχ,zero_smul]
  have hbLp : ‖T b‖ ≤ ε/2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (BoundedContinuousFunction.coeFn_toLp 2 μ ℂ b)]
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eLpNorm_mono b.continuous.aestronglyMeasurable hb).trans
        (hSmall U hμU.le hU.measurableSet.nullMeasurableSet))).trans
    rw [ENNReal.toReal_ofReal (half_pos hε).le]
  refine ⟨g-b,?_,?_⟩
  · change g z - χ z • g z = 0
    have hχ : χ z = 1 := hχz (by simp)
    rw [hχ,one_smul,sub_self]
  · change dist f (T (g-b)) < ε
    calc
      _ ≤ dist f (T g) + dist (T g) (T (g-b)) := dist_triangle _ _ _
      _ = dist f (T g) + ‖T b‖ := by rw [dist_eq_norm (T g),map_sub,sub_sub_cancel]
      _ < ε/2 + ε/2 := add_lt_add_of_lt_of_le hg hbLp
      _ = ε := by ring

include G hWall hlu in
private theorem mixed_realTimeKernel_complex_action_continuousOn_of_absorbing_zero
    (g : ℝ →ᵇ ℂ) (hg : g (if isLower then u else l) = 0)
    {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (fun x => ∫ y, g y ∂κ t x) J := by
  let rg : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => (g y).re) (Complex.continuous_re.comp g.continuous) ‖g‖
    (fun y => (Complex.abs_re_le_norm _).trans (g.norm_coe_le_norm y))
  let ig : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => (g y).im) (Complex.continuous_im.comp g.continuous) ‖g‖
    (fun y => (Complex.abs_im_le_norm _).trans (g.norm_coe_le_norm y))
  have hrg : rg (if isLower then u else l) = 0 := by
    change (g _).re = 0
    rw [hg,Complex.zero_re]
  have hig : ig (if isLower then u else l) = 0 := by
    change (g _).im = 0
    rw [hg,Complex.zero_im]
  have hre := F.mixed_realTimeKernel_action_continuousOn_of_absorbing_zero G hWall hlu hNull R D L hb hρ hnoise rg hrg ht
  have him := F.mixed_realTimeKernel_action_continuousOn_of_absorbing_zero G hWall hlu hNull R D L hb hρ hnoise ig hig ht
  refine ((Complex.continuous_ofReal.comp_continuousOn hre).add
    ((Complex.continuous_ofReal.comp_continuousOn him).mul (continuousOn_const (c := Complex.I)))).congr ?_
  intro x _
  have hInt := g.integrable (κ t x)
  change (∫ y, g y ∂κ t x) = (∫ y, rg y ∂κ t x : ℝ) + (∫ y, ig y ∂κ t x : ℝ) * Complex.I
  change _ = (∫ y, Complex.reCLM (g y) ∂κ t x : ℝ) +
    (∫ y, Complex.imCLM (g y) ∂κ t x : ℝ) * Complex.I
  rw [Complex.reCLM.integral_comp_comm hInt,Complex.imCLM.integral_comp_comm hInt]
  exact (Complex.re_add_im _).symm

include G hWall hlu in
/-- At every positive time, the actual mixed killed kernel evaluates each
speed-L² input continuously on the closed physical interval. -/
theorem mixed_realTimeKernel_l2Action_continuousOn (f : H) {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (fun x => ∫ y, f y ∂κ t x) J := by
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  let z := if isLower then u else l
  have hz : ν {z} = 0 := by
    refine measure_mono_null ?_ (scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R)
    rw [singleton_subset_iff]
    change z ∉ Ioo l u
    dsimp only [z]
    split <;> simp
  let M := Real.sqrt (C t : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hNorm (x : ℝ) : ‖q t x‖ ≤ M := by
    refine (Real.le_sqrt_of_sq_le ?_).trans (le_add_of_nonneg_right zero_le_one)
    have hMass := F.mixed_realTimeKernel_mass_real_le_one hNull R D L hb hρ hnoise t x
    have hProd := mul_le_mul_of_nonneg_left hMass (C t).coe_nonneg
    exact (F.dominatedRieszRow_norm_sq_le R D hNull L hb hρ hnoise C hC ht x).trans
      (by simpa only [mul_one] using hProd)
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro U hU
  obtain ⟨ε,hε,hNear⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨g,hgz,hg⟩ := exists_boundedContinuous_vanishing_close ν z hz f (div_pos hε hM)
  let Tg := BoundedContinuousFunction.toLp 2 ν ℂ g
  refine ⟨fun x => ∫ y, g y ∂κ t x,
    F.mixed_realTimeKernel_complex_action_continuousOn_of_absorbing_zero G hWall hlu hNull R D L hb hρ hnoise g hgz ht,
    ?_⟩
  intro x _
  apply hNear
  change dist (∫ y, f y ∂κ t x) (∫ y, g y ∂κ t x) < ε
  have hAC : κ t x ≪ ν := (hC t ht x).absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  rw [← integral_congr_ae (hAC.ae_le (BoundedContinuousFunction.coeFn_toLp 2 ν ℂ g)),
    ← F.dominatedRieszRow_eval R D hNull L hb hρ hnoise C hC ht x f,
    ← F.dominatedRieszRow_eval R D hNull L hb hρ hnoise C hC ht x Tg,
    dist_eq_norm,← inner_sub_right]
  rw [dist_eq_norm] at hg
  calc
    _ ≤ ‖q t x‖ * ‖f-Tg‖ := norm_inner_le_norm _ _
    _ ≤ M * ‖f-Tg‖ := mul_le_mul_of_nonneg_right (hNorm x) (norm_nonneg _)
    _ < M * (ε/M) := mul_lt_mul_of_pos_left hg hM
    _ = ε := by field_simp


include G hWall hlu in
/-- The positive-time action of each speed-L² input is jointly continuous in
time and the original start on the closed physical interval. -/
theorem mixed_realTimeKernel_l2Action_continuousOn_time_start (f : H) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ y, f y ∂κ p.1.toNNReal p.2)
      (Ioi (0 : ℝ) ×ˢ J) := by
  apply Metric.continuousOn_iff.mpr
  intro p hp ε hε
  obtain ⟨δ,hδ,hTime⟩ := F.mixed_l2Action_time_equicontinuous
    G hWall hlu hNull R D L hb hρ hnoise f hp.1 (ε/2) (half_pos hε)
  have hSpace := F.mixed_realTimeKernel_l2Action_continuousOn G hWall hlu hNull R D L hb hρ hnoise
    f (Real.toNNReal_pos.mpr (show 0 < p.1 from hp.1))
  obtain ⟨d,hd,hStart⟩ := Metric.continuousWithinAt_iff.mp (hSpace p.2 hp.2) (ε/2) (half_pos hε)
  refine ⟨min δ d,lt_min hδ hd,?_⟩
  intro p' hp' hd'
  rw [Prod.dist_eq,max_lt_iff,lt_min_iff,lt_min_iff] at hd'
  have hNear := hTime p'.1 hp'.1 hd'.1.1 p'.2
  rw [← dist_eq_norm] at hNear
  calc
    _ ≤ dist (∫ y, f y ∂κ p'.1.toNNReal p'.2) (∫ y, f y ∂κ p.1.toNNReal p'.2) +
        dist (∫ y, f y ∂κ p.1.toNNReal p'.2) (∫ y, f y ∂κ p.1.toNNReal p.2) :=
      dist_triangle _ _ _
    _ < ε/2 + ε/2 := add_lt_add_of_le_of_lt hNear (hStart hp'.2 hd'.2.2)
    _ = ε := by ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
