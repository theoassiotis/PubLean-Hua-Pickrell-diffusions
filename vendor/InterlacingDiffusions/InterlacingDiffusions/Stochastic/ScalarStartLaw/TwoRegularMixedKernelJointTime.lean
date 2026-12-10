module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelFellerAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDominatedKernelActionBackward

/-! Joint positive-time derivatives of the actual finite mixed scalar density. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 4700000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology InnerProductSpace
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
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) mid 1


local notation "finiteSpeed" => (ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A)

local notation "bound" =>
  (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose
local notation "bound_spec" =>
  (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose_spec
local notation "H" => Lp ℂ 2 ν
local notation "q" => (letI : IsFiniteMeasure ν := finiteSpeed; F.dominatedRieszRow R D hNull L hb hρ hNoise bound bound_spec)
local notation "Act" => (letI : IsFiniteMeasure ν := finiteSpeed; F.dominatedKernelL2Action R D hNull L hb hρ hNoise bound bound_spec)
local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "hc" => (show mid ∈ Ioo l u from ⟨by linarith,by linarith⟩)
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise (c := mid) hc one_pos
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))

include G hWall hlu in
theorem actualFiniteMixedKernelL2Action_continuousOn {t : ℝ} (ht : 0 < t) (f : H) :
    ContinuousOn (fun x => Act t x f) (Icc l u) := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  exact (F.mixed_realTimeKernel_l2Action_continuousOn G hWall hlu hNull R D L hb hρ hNoise
    f (Real.toNNReal_pos.mpr ht)).congr (fun x _ =>
      F.dominatedRieszRow_eval R D hNull L hb hρ hNoise bound bound_spec
        (Real.toNNReal_pos.mpr ht) x f)

private theorem memLp_real_of_ae_eq_re {ν₀ : Measure ℝ} (g : Lp ℂ 2 ν₀) (f : ℝ → ℝ)
    (hf : f =ᵐ[ν₀] fun y => (g y).re) :
    MemLp f 2 ν₀ ∧ (eLpNorm f 2 ν₀).toReal ≤ ‖g‖ := by
  have hF : AEStronglyMeasurable f ν₀ :=
    (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)).congr hf.symm
  have hB : ∀ᵐ y ∂ν₀, ‖f y‖ ≤ ‖g y‖ := hf.mono fun y hy => by
    rw [hy,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  refine ⟨(Lp.memLp g).of_le hF hB,?_⟩
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne (eLpNorm_mono_ae hF hB)

include G hWall hlu in
/-- The positive-time Riesz rows are strongly Lipschitz on the closed
physical interval once the real parts of the original L² actions are
continuous there. The bound is obtained from the exact backward graph. -/
theorem exists_actualFiniteMixedRieszRow_lipschitzOn
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ M : ℝ≥0, LipschitzOnWith M (q t) (Icc l u) := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  have hCont (t' : ℝ) (ht' : 0 < t') (v : H) :=
    Complex.continuous_re.comp_continuousOn
      (F.actualFiniteMixedKernelL2Action_continuousOn G hWall hlu hNull R D L hb hρ hNoise ht' v)
  have hci : mid ∈ Icc l u := Ioo_subset_Icc_self (hc : mid ∈ Ioo l u)
  have hScale : ContinuousOn (scalarScaleDensity a b mid 1) (Icc l u) :=
    ((A.regular.scaleDensity_continuousOn (mem_univ mid) 1).mono (subset_univ _)).congr
      (fun _ hx => (A.scaleDensity_eq hci hx 1).symm)
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hScale
  obtain ⟨C,D₀,hC,hD₀,hEst⟩ := oneWall_scalar_speed_L2_graph_estimate_of_bounds R hc
    (show (0:ℝ) < 1 by norm_num) hci (max 0 B₀) (le_max_left _ _)
    (fun x hx => (hB₀ x hx).trans (le_max_right _ _)) (measure_lt_top ν (Icc l u))
  let M : ℝ := C+D₀/(t : ℝ)
  have hM : 0 ≤ M := add_nonneg hC (div_nonneg hD₀ t.coe_nonneg)
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hProfile (f : H) :
      ∀ x ∈ Ioo l u, ‖deriv (fun z => (Act t z f).re) x‖ ≤ M * ‖f‖ := by
    let v (x : ℝ) := (Act t x f).re
    let w (x : ℝ) := (deriv (fun r => Act r x f) t).re
    have ⟨hv,hPDE⟩ := F.dominatedKernelL2Action_backward R D hNull L hb hρ hNoise
      hc one_pos bound bound_spec
      (fun t' ht' f' => (hCont t' ht' f').mono Ioo_subset_Icc_self) f htR
    have hUa : v =ᵐ[ν] fun x => (T t f x).re :=
      (F.dominatedKernelL2Action_ae R D hNull L hb hρ hNoise hc one_pos bound bound_spec htR f).mono
        fun _ he => congrArg Complex.re he
    have hWa : w =ᵐ[ν] fun x => ((deriv T t) f x).re :=
      (F.dominatedKernelL2Action_time_deriv_ae R D hNull L hb hρ hNoise
        hc one_pos bound bound_spec htR f).mono fun _ he => congrArg Complex.re he
    have hG : scalarDiffusionGenerator a b v =ᵐ[ν] w := by
      have hSupp : ∀ᵐ x ∂ν, x ∈ Ioo l u :=
        ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := mid) (k := 1) R)
      exact hSupp.mono fun _ hx => hPDE hx
    obtain ⟨hvi,hvn⟩ := memLp_real_of_ae_eq_re (T t f) v hUa
    obtain ⟨hGi,hGn⟩ := memLp_real_of_ae_eq_re ((deriv T t) f) _ (hG.trans hWa)
    have hS : ‖T t f‖ ≤ ‖f‖ :=
      calc
        ‖T t f‖ ≤ ‖T t‖ * ‖f‖ := (T t).le_opNorm f
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
          (by
            change ‖S ((t : ℝ).toNNReal)‖ ≤ 1
            rw [Real.toNNReal_coe]
            exact F.l2Operator_opNorm_le hNull R D L hb hρ hNoise hc one_pos t)
          (norm_nonneg f)
        _ = ‖f‖ := one_mul _
    have hT : ‖(deriv T t) f‖ ≤ (1/(t : ℝ)) * ‖f‖ :=
      ((deriv T t).le_opNorm f).trans (mul_le_mul_of_nonneg_right
        (F.l2Operator_deriv_norm_le_one_div hNull R D L hb hρ hNoise hc one_pos htR) (norm_nonneg f))
    intro x hx
    calc
      _ ≤ ‖v x‖+‖deriv v x‖ := le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ C*(eLpNorm v 2 ν).toReal + D₀*(eLpNorm (scalarDiffusionGenerator a b v) 2 ν).toReal :=
        hEst v hv hvi hGi x ⟨hx,Ioo_subset_Icc_self hx⟩
      _ ≤ C*‖f‖ + D₀*((1/(t : ℝ))*‖f‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hvn.trans hS) hC)
          (mul_le_mul_of_nonneg_left (hGn.trans hT) hD₀)
      _ = M * ‖f‖ := by dsimp [M]; ring
  have hU (f : H) :
      LipschitzOnWith (M*‖f‖).toNNReal (fun z => (Act t z f).re) (Icc l u) := by
    have hDiff := (F.dominatedKernelL2Action_backward R D hNull L hb hρ hNoise
      hc one_pos bound bound_spec
      (fun t' ht' f' => (hCont t' ht' f').mono Ioo_subset_Icc_self) f htR).1
    have hLip : LipschitzOnWith (M*‖f‖).toNNReal (fun z => (Act t z f).re) (Ioo l u) := by
      apply (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_deriv_le
      · intro x hx
        exact (hDiff.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)
      · intro x hx
        exact NNReal.coe_le_coe.mp ((hProfile f x hx).trans (Real.le_coe_toNNReal _))
    have hClosed := hLip.closure (by rw [closure_Ioo hlu.ne]; exact hCont t htR f)
    rwa [closure_Ioo hlu.ne] at hClosed
  refine ⟨M.toNNReal,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx z hz
  let f := q t x - q t z
  have hEq : (Act t x f).re - (Act t z f).re = ‖f‖^2 := by
    simp only [dominatedKernelL2Action,Real.toNNReal_coe]
    rw [← Complex.sub_re,← inner_sub_left]
    change RCLike.re (inner ℂ f f) = ‖f‖ ^ 2
    exact inner_self_eq_norm_sq _
  have hB := (lipschitzOnWith_iff_dist_le_mul.mp (hU f)) x hx z hz
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (mul_nonneg hM (norm_nonneg _)),
    hEq,Real.norm_of_nonneg (sq_nonneg _)] at hB
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ hM]
  change ‖f‖ ≤ M*‖x-z‖
  by_cases hf : ‖f‖ = 0
  · rw [hf]
    exact mul_nonneg hM (norm_nonneg _)
  · have hn : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf)
    apply (le_of_mul_le_mul_right ?_ hn)
    calc
      ‖f‖*‖f‖ = ‖f‖^2 := (pow_two _).symm
      _ ≤ M*‖f‖*‖x-z‖ := hB
      _ = (M*‖x-z‖)*‖f‖ := by ring


include G hWall hlu in
/-- The actual mixed density and its first two time derivatives are jointly
continuous at positive time on the two closed physical coordinates. -/
theorem actualFiniteMixedRelativeDensity_value_timeJets_continuousOn :
    let D₀ := Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Icc l u)
    ContinuousOn (fun p : ℝ × ℝ × ℝ => d p.1.toNNReal p.2.1 p.2.2) D₀ ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ => deriv (fun s => d s.toNNReal p.2.1 p.2.2) p.1) D₀ ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ =>
        deriv (fun s => deriv (fun v => d v.toNNReal p.2.1 p.2.2) s) p.1) D₀ := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  let D₀ := Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Icc l u)
  have hFixed (p : ℝ × ℝ × ℝ) (hp : p ∈ D₀) :
      ContinuousWithinAt (fun p : ℝ × ℝ × ℝ => d p.1.toNNReal p.2.1 p.2.2) D₀ p ∧
        ContinuousWithinAt (fun p : ℝ × ℝ × ℝ =>
          deriv (fun s => d s.toNNReal p.2.1 p.2.2) p.1) D₀ p ∧
        ContinuousWithinAt (fun p : ℝ × ℝ × ℝ =>
          deriv (fun s => deriv (fun v => d v.toNNReal p.2.1 p.2.2) s) p.1) D₀ p := by
    let r := (p.1/4).toNNReal
    let f := (r : ℝ)+(r : ℝ)
    have hp0 : 0 < p.1 := hp.1
    have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
    have hfp : f < p.1 := by
      simp only [f,r,Real.coe_toNNReal (p.1/4) (by positivity)]
      linarith
    let E₀ := Ioi f ×ˢ (Icc l u ×ˢ Icc l u)
    have hE : E₀ ∈ 𝓝[D₀] p := by
      have hN := ((isOpen_Ioi.prod isOpen_univ :
        IsOpen (Ioi f ×ˢ (univ : Set (ℝ × ℝ)))).mem_nhds
          (show p ∈ Ioi f ×ˢ (univ : Set (ℝ × ℝ)) from ⟨hfp,mem_univ _⟩))
      have hE' : (Ioi f ×ˢ (univ : Set (ℝ × ℝ))) ∈ 𝓝[D₀] p :=
        nhdsWithin_le_nhds hN
      filter_upwards [hE',self_mem_nhdsWithin (s := D₀)] with z hz hz'
      exact ⟨hz.1,hz'.2⟩
    obtain ⟨_,hLip⟩ :=
      F.exists_actualFiniteMixedRieszRow_lipschitzOn G hWall hlu hNull R D L hb hρ hNoise hr
    have hx : ContinuousOn (fun z : ℝ × ℝ × ℝ => q r z.2.1) E₀ :=
      hLip.continuousOn.comp (continuous_snd.fst.continuousOn) (fun _ hz => hz.2.1)
    have hy : ContinuousOn (fun z : ℝ × ℝ × ℝ => q r z.2.2) E₀ :=
      hLip.continuousOn.comp (continuous_snd.snd.continuousOn) (fun _ hz => hz.2.2)
    have hWrap (J : ℝ → H →L[ℂ] H) (hJ : ContinuousOn J (Ioi (0 : ℝ))) :
        ContinuousWithinAt
          (fun z : ℝ × ℝ × ℝ => (inner ℂ (q r z.2.1) (J (z.1-f) (q r z.2.2))).re) D₀ p := by
      have hP := hJ.comp (continuous_fst.sub continuous_const).continuousOn
        (show MapsTo (fun z : ℝ × ℝ × ℝ => z.1-f) E₀ (Ioi (0 : ℝ)) from
          fun _ hz => sub_pos.mpr hz.1)
      have ht := Complex.continuous_re.comp_continuousOn (hx.inner (hP.clm_apply hy))
      exact (ht p ⟨hfp,hp.2⟩).mono_of_mem_nhdsWithin hE
    have hT : ContinuousOn T (Ioi (0 : ℝ)) := by
      intro s hs
      exact (F.l2Operator_hasDerivAt hNull R D L hb hρ hNoise hc one_pos hs).continuousAt.continuousWithinAt
    have hD := F.l2Operator_deriv_continuousOn hNull R D L hb hρ hNoise hc one_pos
    have hDD := F.l2Operator_secondTimeDerivative_continuousOn R D hNull L hb hρ hNoise hc one_pos
    refine ⟨(hWrap T hT).congr_of_eventuallyEq_of_mem ?_ hp,
      (hWrap (deriv T) hD).congr_of_eventuallyEq_of_mem ?_ hp,
      (hWrap (deriv (deriv T)) hDD).congr_of_eventuallyEq_of_mem ?_ hp⟩
    · filter_upwards [hE] with z hz
      have hz1 : f < z.1 := hz.1
      have hz0 : 0 < z.1 := (add_nonneg r.coe_nonneg r.coe_nonneg).trans_lt hz1
      have hSplit : r ≤ z.1.toNNReal/2 := by
        apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_div,Real.coe_toNNReal _ hz0.le,NNReal.coe_ofNat]
        dsimp [f] at hz1
        linarith
      have hTime : z.1.toNNReal-(r+r) = (z.1-f).toNNReal := by
        apply NNReal.eq
        have hh : r+r ≤ z.1.toNNReal := by
          apply NNReal.coe_le_coe.mp
          rw [NNReal.coe_add,Real.coe_toNNReal _ hz0.le]
          exact hz1.le
        rw [NNReal.coe_sub hh,Real.coe_toNNReal _ hz0.le,NNReal.coe_add,
          Real.coe_toNNReal _ (sub_nonneg.mpr hz1.le)]
      exact (F.dominatedRelativeDensity_eq_fixed_split R D hNull L hb hρ hNoise
        hc one_pos bound bound_spec hr hSplit z.2.1 z.2.2).trans (by rw [hTime])
    · filter_upwards [hE] with z hz
      exact (F.dominatedRelativeDensity_hasDerivAt_time R D hNull L hb hρ hNoise
        hc one_pos bound bound_spec hr hz.1 z.2.1 z.2.2).deriv
    · filter_upwards [hE] with z hz
      exact (F.dominatedRelativeDensity_hasDerivAt_timeDeriv R D hNull L hb hρ hNoise
        hc one_pos bound bound_spec hr hz.1 z.2.1 z.2.2).deriv
  exact ⟨fun p hp => (hFixed p hp).1,fun p hp => (hFixed p hp).2.1,fun p hp => (hFixed p hp).2.2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
