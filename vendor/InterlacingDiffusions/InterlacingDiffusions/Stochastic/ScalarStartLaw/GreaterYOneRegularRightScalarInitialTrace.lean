module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightBlockRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftScalarInitialTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularTerminalProjection

/-! Joint small-time concentration of the actual killed primal and
regular-reflecting dual scalar laws used by the greater-Y source block. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "Phys" => (insert wall I : Set ℝ)
local notation "mhat" => scalarScaleDensity a b c k
local notation "kd" => (1/(a c*k))
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd
local notation "κ" => Y.realTimeKernel hNull R' D' L hbd hρ hNoise

include X R in
/-- At an interior start the full absorbed scalar CDF tends to its
initial side away from the threshold, regardless of endpoint atoms. -/
theorem absorbingRight_primalCDF_tendsto_initial_interior
    {T : Type*} {S : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ S (𝓝 0))
    {x z : ℝ} (hx : x ∈ I) (hzx : z ≠ x) {ξ : T → ℝ} (hξ : Tendsto ξ S (𝓝 x)) :
    Tendsto (fun j => X.absorbedRealCDF (τ j) (ξ j) z) S
      (𝓝 (if x ≤ z then 1 else 0)) := by
  obtain ⟨n,hn⟩ := E.covers x hx
  have hK := E.inside n
  let ε := |z-x|/2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hzx))
  obtain ⟨C,_,hC⟩ := X.absorbedRealCDF_sub_step_le_pow R
    (le_of_lt (hn.1.trans hn.2)) hK hε
  have hT : Tendsto (fun j => C 1 * (τ j : ℝ)) S (𝓝 0) := by
    have h : Tendsto (fun j => (τ j : ℝ)) S (𝓝 (0 : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hτ
    simpa only [mul_zero] using h.const_mul (C 1)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hξ.eventually (isOpen_Ioo.mem_nhds hn),
    (Metric.tendsto_nhds.mp hξ) ε hε,hT.eventually (Iio_mem_nhds hδ)] with j hj hdist ht
  have hj' : ξ j ∈ Icc (E.lower n) (E.upper n) := Ioo_subset_Icc_self hj
  rw [Real.dist_eq] at hdist ⊢
  have hsep : ε ≤ |z-ξ j| := by
    have h := abs_sub_le z (ξ j) x
    dsimp [ε] at hdist ⊢
    linarith only [h,hdist]
  have hstep : (if ξ j ≤ z then (1 : ℝ) else 0) = (if x ≤ z then 1 else 0) := by
    have hclose := abs_lt.mp hdist
    rcases lt_or_gt_of_ne hzx with h | h
    · have hξz : z < ξ j := by
        dsimp [ε] at hclose
        rw [abs_of_neg (sub_neg.mpr h)] at hclose
        linarith only [h,hclose.1]
      rw [ite_eq_right hξz.not_ge,ite_eq_right h.not_ge]
    · have hξz : ξ j < z := by
        dsimp [ε] at hclose
        rw [abs_of_pos (sub_pos.mpr h)] at hclose
        linarith only [h,hclose.2]
      rw [ite_eq_left hξz.le,ite_eq_left h.le]
  have hh := hC ⟨ξ j,hK hj'⟩ hj' 1 (τ j) z hsep
  change |X.absorbedRealCDF (τ j) (ξ j) z - (if ξ j ≤ z then 1 else 0)| ≤ _ at hh
  rw [hstep,pow_one] at hh
  exact hh.trans_lt ht

include W in
private theorem absorbingRight_interior_between_wall {s : ℝ} (hs : s < wall) :
    ∃ y : I, s < y.val ∧ y.val < wall := by
  let r := max s (W.cutoff 0)
  have hR : r < wall := max_lt hs (W.wall_gap 0)
  let y := (r+wall)/2
  have hy₀ : r < y := by dsimp [y]; linarith
  have hy₁ : y < wall := by dsimp [y]; linarith
  exact ⟨⟨y,W.inside 0 ⟨(le_max_right s _).trans hy₀.le,hy₁⟩⟩,
    (le_max_left s _).trans_lt hy₀,hy₁⟩

include X Y R R' D' hd hNull hc hk q₀ hN in
/-- The primal cumulative B row has its initial threshold even for
starts tending to the physical absorbing right wall. -/
theorem absorbingRight_primalCDF_tendsto_initial_of_ne
    {T : Type*} {S : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ S (𝓝 0))
    (hPos : ∀ᶠ j in S, 0 < τ j)
    {x : Phys} {ξ : T → Phys} (hξ : Tendsto ξ S (𝓝 x)) (z : I) (hzx : z.val ≠ x.val) :
    Tendsto (fun j => X.absorbedRealCDF (τ j) (ξ j).val z.val) S
      (𝓝 (if x.val ≤ z.val then 1 else 0)) := by
  have hval := continuous_subtype_val.continuousAt.tendsto.comp hξ
  rcases mem_insert_iff.mp x.property with hx | hx
  · have hzWall := W.strict_side_of_mem R.ordConnected D'.endpoint_outside z.property
    have hzX : z.val < x.val := by rwa [hx]
    rw [ite_eq_right hzX.not_ge]
    obtain ⟨y,hyZ,hyW⟩ := absorbingRight_interior_between_wall (W := W) hzWall
    have hyX : y.val < x.val := by rwa [hx]
    have hLimit := absorbingRight_primalCDF_tendsto_initial_interior X R hτ y.property
      hyZ.ne (tendsto_const_nhds (x := y.val))
    rw [ite_eq_right hyZ.not_ge] at hLimit
    refine squeeze_zero' ?_ ?_ hLimit
    · apply Eventually.of_forall
      intro j
      by_cases hj : (ξ j).val ∈ I
      · exact (X.absorbedRealCDF_mem_unitInterval (t := τ j) (y := z.val) hj).1
      · simp [LifetimeScalarKernelFamily.absorbedRealCDF,hj]
    · filter_upwards [hPos,hval.eventually (Ioi_mem_nhds hyX)] with j hj hyj
      by_cases hi : (ξ j).val ∈ I
      · rw [regularAbsorbing_oneWall_absorbedRealCDF_complement X Y R R' D' hd hNull hc hk q₀ hN
          hj ⟨(ξ j).val,hi⟩ z,
          regularAbsorbing_oneWall_absorbedRealCDF_complement X Y R R' D' hd hNull hc hk q₀ hN hj y z]
        apply sub_le_sub_left
        rw [Y.absorbedRealCDF_apply (mem_insert_of_mem wall z.property),
          Y.absorbedRealCDF_apply (mem_insert_of_mem wall z.property)]
        let F := Y.actual ⟨z.val,mem_insert_of_mem wall z.property⟩
        have hm : Measurable (F.absorbedPath (τ j)) :=
          F.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := τ j))
        let : IsProbabilityMeasure (F.absorbedLaw (τ j)) :=
          (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
        change (F.absorbedLaw (τ j)).real (Iic (y.val : EReal)) ≤
          (F.absorbedLaw (τ j)).real (Iic ((ξ j).val : EReal))
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Iic_subset_Iic.mpr (EReal.coe_le_coe hyj.le)))
      · simp only [LifetimeScalarKernelFamily.absorbedRealCDF,dite_eq_right hi]
        exact (X.absorbedRealCDF_mem_unitInterval (t := τ j) (y := z.val) y.property).1
  · exact absorbingRight_primalCDF_tendsto_initial_interior X R hτ hx hzx hval

include X G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ hN in
private theorem absorbingRight_dualCDF_le_interior_of_ge {t : ℝ≥0} (ht : 0 < t)
    (v₀ z : I) (x : Phys) (hx : v₀.val ≤ x.val) :
    Y.absorbedRealCDF t x.val z.val ≤ Y.absorbedRealCDF t v₀.val z.val := by
  have hInterior {y : ℝ} (hy : y ∈ I) (hle : v₀.val ≤ y) :
      Y.absorbedRealCDF t y z.val ≤ Y.absorbedRealCDF t v₀.val z.val := by
    have h := regularAbsorbing_oneWall_absorbedRealCDF_complement X Y R R' D' hd hNull hc hk q₀ hN
      ht z ⟨y,hy⟩
    have h₀ := regularAbsorbing_oneWall_absorbedRealCDF_complement X Y R R' D' hd hNull hc hk q₀ hN
      ht z v₀
    have hCF : X.absorbedRealCDF t z.val v₀.val ≤ X.absorbedRealCDF t z.val y := by
      rw [X.absorbedRealCDF_apply z.property,X.absorbedRealCDF_apply z.property]
      let : IsProbabilityMeasure ((X.interior z).absorbedLaw t) :=
        (X.interior z).absorbedLaw_probability t
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Iic_subset_Iic.mpr (EReal.coe_le_coe hle)))
    linarith only [h,h₀,hCF]
  rcases mem_insert_iff.mp x.property with hWall | hIn
  · rw [hWall]
    have hEnd := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
    have hCont := Y.absorbedRealCDF_continuousWithinAt_start_regularWall G R' D'
      hNull hc hkd L hbd hρ hNoise q₀ z hEnd ht
    let : NeBot (𝓝[I] wall) := mem_closure_iff_nhdsWithin_neBot.mp
      (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W))
    apply le_of_tendsto hCont.tendsto
    have hV : v₀.val < wall := W.strict_side_of_mem R.ordConnected D'.endpoint_outside v₀.property
    filter_upwards [self_mem_nhdsWithin (s := I),nhdsWithin_le_nhds (Ioi_mem_nhds hV)] with y hy hly
    exact hInterior hy hly.le
  · exact hInterior hIn hx

include X G R hd hc hk q₀ hN in
private theorem absorbingRight_dualKernel_real_ball_tendsto_one
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ᶠ j in atTop, 0 < τ j)
    {x : Phys} {ξ : ℕ → Phys} (hξ : Tendsto ξ atTop (𝓝 x)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun j => (κ (τ j) (ξ j).val).real (Metric.ball x.val δ)) atTop (𝓝 1) := by
  classical
  have hval := continuous_subtype_val.continuousAt.tendsto.comp hξ
  rcases mem_insert_iff.mp x.property with hx | hx
  · obtain ⟨z,hz₀,hz₁⟩ := absorbingRight_interior_between_wall (W := W)
      (show wall-δ < wall by linarith only [hδ])
    obtain ⟨v₀,hzv,hv₁⟩ := absorbingRight_interior_between_wall (W := W) hz₁
    have hLower : Tendsto (fun j => X.absorbedRealCDF (τ j) z.val v₀.val) atTop (𝓝 1) := by
      simpa only [ite_eq_left hzv.le] using
        absorbingRight_primalCDF_tendsto_initial_interior X R hτ z.property hzv.ne'
          (tendsto_const_nhds (x := z.val))
    have hUppermass (j : ℕ) : (κ (τ j) (ξ j).val).real (Metric.ball x.val δ) ≤ 1 := by
      have h := (measure_mono (μ := κ (τ j) (ξ j).val) (subset_univ (Metric.ball x.val δ))).trans
        (Y.realStartKernel_mass_le_one hNull R' D' L hbd hρ hNoise ((ξ j).val,τ j))
      simpa only [measureReal_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds ?_
      (Eventually.of_forall hUppermass)
    have hvX : v₀.val < x.val := by rwa [hx]
    filter_upwards [hPos,hval.eventually (Ioi_mem_nhds hvX)] with j hj hvj
    have hCompare := absorbingRight_dualCDF_le_interior_of_ge X Y G R R' D' hd hNull hc hk
      L hbd hρ hNoise q₀ hN hj v₀ z (ξ j) hvj.le
    have hEq := regularAbsorbing_oneWall_absorbedRealCDF_complement X Y R R' D' hd hNull hc hk
      q₀ hN hj z v₀
    have hSide : Y.absorbedRealCDF (τ j) (ξ j).val z.val =
        1-(κ (τ j) (ξ j).val).real (Ioc z.val wall) := by
      change Y.absorbedRealCDF (τ j) (ξ j).val z.val =
        1-(Y.realStartKernel hNull R' D' L hbd hρ hNoise ((ξ j).val,τ j)).real (Ioc z.val wall)
      rw [Y.realStartKernel_apply_of_mem hNull R' D' L hbd hρ hNoise _ (ξ j).property]
      exact Y.absorbedRealCDF_eq_regularWall_side_law R' D' (ξ j) (τ j) z
    have hIncl : Ioc z.val wall ⊆ Metric.ball x.val δ := by
      intro q hq
      rw [hx,Metric.mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith only [hz₀,hq.1],by linarith only [hq.2,hδ]⟩
    have h : (κ (τ j) (ξ j).val).real (Ioc z.val wall) ≤
        (κ (τ j) (ξ j).val).real (Metric.ball x.val δ) :=
      ENNReal.toReal_mono (measure_ne_top (κ (τ j) (ξ j).val) _)
      (measure_mono hIncl)
    linarith only [h,hCompare,hEq,hSide]
  · let x₀ : I := ⟨x.val,hx⟩
    let ξ₀ (j : ℕ) : I := if h : (ξ j).val ∈ I then ⟨(ξ j).val,h⟩ else x₀
    have hEventually : ∀ᶠ j in atTop, (ξ j).val ∈ I :=
      hval.eventually (R.isOpen.mem_nhds hx)
    have hξ₀ : Tendsto ξ₀ atTop (𝓝 x₀) := by
      apply tendsto_subtype_rng.mpr
      apply hval.congr'
      filter_upwards [hEventually] with j hj
      simp only [ξ₀,dite_eq_left hj,Function.comp_apply]
    obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
      (fun N _ hN => hNull N hN) R' hc E
    have h := Y.realTimeKernel_real_ball_tendsto_one_of_tendsto U R' D' hNull L hbd hρ hNoise
      hξ₀ hτ hδ
    refine h.congr' ?_
    filter_upwards [hEventually] with j hj
    simp only [ξ₀,dite_eq_left hj,x₀]

include X hd q₀ huv hN in
/-- The literal reflected D row tends to its point mass on compact
terminal tests for moving starts in the full half-closed domain. -/
theorem absorbingRight_D_test_tendsto_initial
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ᶠ j in atTop, 0 < τ j)
    {x : Phys} {ξ : ℕ → Phys} (hξ : Tendsto ξ atTop (𝓝 x))
    {l r : ℝ} (hJ : Icc l r ⊆ I)
    (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ z ∉ Icc l r, f z = 0) :
    Tendsto (fun j => ∫ z in Icc l r, f z * pd (τ j) u v (ξ j).val z)
      atTop (𝓝 (f x.val)) := by
  let μ (j : ℕ) := κ (τ j) (ξ j).val
  obtain ⟨M,hM,hBound⟩ := exists_abs_bound_of_continuousOn_of_zero_outside_compact
    isCompact_Icc hf.continuousOn hf₀
  have h := tendsto_integral_of_scalar_ball_mass μ x.val
    (fun j => Y.realStartKernel_mass_le_one hNull R' D' L hbd hρ hNoise ((ξ j).val,τ j))
    (fun δ hδ => absorbingRight_dualKernel_real_ball_tendsto_one X Y G R R' D' hd hNull hc hk
      L hbd hρ hNoise q₀ hN hτ hPos hξ hδ) f hf.measurable hf.continuousAt hM hBound
  have hEnd := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
  apply h.congr'
  filter_upwards [hPos] with j ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf₀]
  rw [show μ j = _ from Y.realTimeKernel_eq_withDensity_averagedDensity_insertWall
    G R' D' hNull hc hkd L hbd hρ hNoise q₀ u v huv hEnd ht (ξ j).property]
  have hA : ContinuousOn (pd (τ j) u v (ξ j).val) (Icc l r) :=
    (Y.averagedDensity_continuousOn_terminal_insertWall G R' D' hNull hc hkd
      L hbd hρ hNoise q₀ u v huv hEnd ht (ξ j).property).mono hJ
  have hm := (hA.aemeasurable (μ := volume) measurableSet_Icc).ennreal_ofReal
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (by rwa [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hJ])
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hJ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [ENNReal.toReal_ofReal (Y.averagedDensity_nonneg_insertWall G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEnd ht (ξ j).property (hJ hz)),smul_eq_mul,mul_comm]

include X Y R R' D' hd hNull hc hk q₀ hN in
/-- The weighted B column tends to its signed initial indicator column.
This is also valid at an absorbing right-wall upper start. -/
theorem absorbingRight_B_test_tendsto_initial
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ j, 0 < τ j)
    {x : Phys} {ξ : ℕ → Phys} (hξ : Tendsto ξ atTop (𝓝 x))
    {l r : ℝ} (hJ : Icc l r ⊆ I)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l r)) (shift : ℝ) :
    Tendsto (fun j => ∫ z in Icc l r, f z * (mhat z * (X.absorbedRealCDF (τ j) (ξ j).val z-shift)))
      atTop (𝓝 (∫ z in Icc l r, f z * (mhat z * ((if x.val ≤ z then 1 else 0)-shift)))) := by
  have hM : ContinuousOn (fun z => f z * mhat z) (Icc l r) :=
    hf.mul ((R.scaleDensity_continuousOn hc k).mono hJ)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc l r))
    (fun _ => max M 0 * (1+‖shift‖))
  · intro j
    have hC : ContinuousOn (X.absorbedRealCDF (τ j) (ξ j).val) (Icc l r) := by
      by_cases hx : (ξ j).val ∈ I
      · intro z hz
        exact (actual_absorbedCDF_terminal_deriv X R hNull hc hk (hPos j) ⟨(ξ j).val,hx⟩
          ⟨z,hJ hz⟩).continuousAt.continuousWithinAt
      · have hZero : X.absorbedRealCDF (τ j) (ξ j).val = fun _ => 0 := by
          funext z
          simp only [LifetimeScalarKernelFamily.absorbedRealCDF,dite_eq_right hx]
        rw [hZero]
        exact continuousOn_const
    have h : ContinuousOn (fun z => f z * (mhat z * (X.absorbedRealCDF (τ j) (ξ j).val z-shift)))
        (Icc l r) := hf.mul (((R.scaleDensity_continuousOn hc k).mono hJ).mul (hC.sub continuousOn_const))
    exact (h.aemeasurable measurableSet_Icc).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have hn : ‖X.absorbedRealCDF (τ j) (ξ j).val z‖ ≤ 1 := by
      by_cases hx : (ξ j).val ∈ I
      · have hC := X.absorbedRealCDF_mem_unitInterval (t := τ j) (y := z) hx
        simpa only [Real.norm_eq_abs,abs_of_nonneg hC.1] using hC.2
      · simp [LifetimeScalarKernelFamily.absorbedRealCDF,hx]
    rw [← mul_assoc,norm_mul]
    exact mul_le_mul ((hM z hz).trans (le_max_left _ _))
      ((norm_sub_le _ _).trans (add_le_add hn le_rfl)) (norm_nonneg _) (le_max_right _ _)
  · have hNot : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ x.val := by simp [ae_iff,measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hNot] with z hz hn
    exact ((absorbingRight_primalCDF_tendsto_initial_of_ne X Y R R' D' hd hNull hc hk
      q₀ hN hτ (Eventually.of_forall hPos) hξ ⟨z,hJ hz⟩ hn).sub_const shift).const_mul _ |>.const_mul _

include Y R' D' hd q₀ hN in
/-- At an absorbing right-wall limit the killed primal law has zero
short-time mass on each fixed compact interior support. -/
theorem absorbingRight_A_test_tendsto_initial
    {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) (hPos : ∀ᶠ j in atTop, 0 < τ j)
    {x : Phys} {ξ : ℕ → Phys} (hξ : Tendsto ξ atTop (𝓝 x))
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I)
    (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ z ∉ Icc l r, f z = 0) :
    Tendsto (fun j => ∫ z in Icc l r, f z * p (τ j) (ξ j).val z)
      atTop (𝓝 (f x.val)) := by
  classical
  rcases mem_insert_iff.mp x.property with hx | hx
  · have hout : x.val ∉ I := fun h => D'.endpoint_outside (hx ▸ h)
    rw [hf₀ x.val (fun h => hout (hJ h))]
    have hr : r ∈ I := hJ (right_mem_Icc.mpr hlr)
    have hRight : r < x.val := by
      rw [hx]
      exact W.strict_side_of_mem R.ordConnected D'.endpoint_outside hr
    have hCDF := absorbingRight_primalCDF_tendsto_initial_of_ne X Y R R' D' hd hNull hc hk
      q₀ hN hτ hPos hξ ⟨r,hr⟩ hRight.ne
    rw [ite_eq_right hRight.not_ge] at hCDF
    obtain ⟨M,hM,hBound⟩ := exists_abs_bound_of_continuousOn_of_zero_outside_compact
      isCompact_Icc hf.continuousOn hf₀
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hCDF.const_mul M)
    filter_upwards [hPos] with j ht
    by_cases hξi : (ξ j).val ∈ I
    · let y : I := ⟨(ξ j).val,hξi⟩
      let g := p (τ j) y.val
      have hP : ContinuousOn g (Icc l r) :=
        (actualLifetimeRegularDensity_continuousOn_terminal X R hNull hc hk ht y).mono hJ
      have hPrim := integrableOn_Icc_integral_eq_sub_of_continuous_hasDerivAt hlr hP
        (fun z hz => actual_absorbedCDF_terminal_deriv X R hNull hc hk ht y ⟨z,hJ hz⟩)
      have hg' : ∀ z, 0 ≤ g z := (actualLifetimeRegularDensity_properties X R hNull hc hk ht).2.1 y
      have hB : ∀ᵐ z ∂volume.restrict (Icc l r), ‖f z * g z‖ ≤ M * g z := by
        apply Eventually.of_forall
        intro z
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hg' z)]
        exact mul_le_mul_of_nonneg_right (hBound z) (hg' z)
      calc
        ‖∫ z in Icc l r, f z * p (τ j) (ξ j).val z‖ ≤ ∫ z in Icc l r, M * g z :=
          norm_integral_le_of_norm_le (hPrim.1.const_mul M) hB
        _ = M * (X.absorbedRealCDF (τ j) y.val r - X.absorbedRealCDF (τ j) y.val l) := by
          rw [integral_const_mul,hPrim.2]
        _ ≤ M * X.absorbedRealCDF (τ j) (ξ j).val r :=
          mul_le_mul_of_nonneg_left
            (sub_le_self _ (X.absorbedRealCDF_mem_unitInterval (t := τ j) (y := l) hξi).1) hM
    · have hp0 (z : ℝ) : p (τ j) (ξ j).val z = 0 := by
        unfold actualLifetimeRegularDensity lifetimeHalfTimeLebesgueDensity halfTimeRieszDensity
        simp [actualLifetimeRieszRow,hξi]
      simp [hp0,LifetimeScalarKernelFamily.absorbedRealCDF,hξi]
  · let x₀ : I := ⟨x.val,hx⟩
    let ξ₀ (j : ℕ) : I := if h : (ξ j).val ∈ I then ⟨(ξ j).val,h⟩ else x₀
    have hval := continuous_subtype_val.continuousAt.tendsto.comp hξ
    have hEventually : ∀ᶠ j in atTop, (ξ j).val ∈ I := hval.eventually (R.isOpen.mem_nhds hx)
    have hξ₀ : Tendsto ξ₀ atTop (𝓝 x₀) := by
      apply tendsto_subtype_rng.mpr
      apply hval.congr'
      filter_upwards [hEventually] with j hj
      simp only [ξ₀,dite_eq_left hj,Function.comp_apply]
    have h := absorbingLeft_P_test_tendsto_initial X R hNull hc hk hτ hPos hξ₀ f hf hf₀
    apply h.congr'
    filter_upwards [hEventually] with j hj
    simp only [ξ₀,dite_eq_left hj]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
