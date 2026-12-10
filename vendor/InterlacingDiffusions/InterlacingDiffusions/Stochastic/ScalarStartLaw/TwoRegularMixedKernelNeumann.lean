module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelFellerAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDominatedKernelActionBackward
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Positive-time mixed heat profiles meet the physical absorbing and
reflecting boundary conditions. Use the actual Poisson resolvent of
the time-shifted semigroup action to recover a smooth representative. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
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

include G hWall hlu in
/-- A positive-time actual mixed killed action has a spatial C²
representative with the reflecting Neumann condition and absorbing
zero value. This representative solves the literal backward equation
on the closed physical interval. -/
theorem mixed_realTimeKernel_l2Action_real_exists_neumann (f : H) {t : ℝ} (ht : 0 < t) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) ∧
      (∀ x ∈ J, (∫ y, f y ∂κ t.toNNReal x).re = v x) ∧
      HasDerivAt v 0 wall ∧ v (if isLower then u else l) = 0 ∧
      (∀ x ∈ J, HasDerivAt (fun s : ℝ => (∫ y, f y ∂κ s.toNNReal x).re)
        (scalarDiffusionGenerator a b v x) t) := by
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  have hc : anchor ∈ Ioo l u := ⟨by linarith,by linarith⟩
  let S := F.l2Operator hNull R D L hb hρ hnoise hc one_pos
  let T := fun v : ℝ => S v.toNNReal
  let U := F.dominatedKernelL2Action R D hNull L hb hρ hnoise C hC
  let r := (t/2).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos ht)
  have hr' : (r : ℝ) < t := by
    rw [Real.coe_toNNReal _ (half_pos ht).le]
    exact half_lt_self ht
  let δ := t-(r : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hr'
  let w : H := T δ f - (deriv T δ) f
  have hEval (s : ℝ) (hs : 0 < s) (x : ℝ) (f' : H) :
      U s x f' = ∫ y, f' y ∂κ s.toNNReal x :=
    F.dominatedRieszRow_eval R D hNull L hb hρ hnoise C hC (Real.toNNReal_pos.mpr hs) x f'
  have hS (r' : ℝ≥0) (hr' : 0 < r') (s : ℝ) (hs : 0 ≤ s) (x : ℝ) (f' : H) :
      U ((r' : ℝ)+s) x f' = U r' x (T s f') := by
    have h := F.dominatedKernelL2Action_eq_fixed_anchor R D hNull L hb hρ hnoise hc one_pos C hC hr'
      (show (r' : ℝ) ≤ (r' : ℝ)+s from le_add_of_nonneg_right hs) x f'
    rwa [add_sub_cancel_left] at h
  have hBound (x : ℝ) : ‖U r x w‖ ≤ Real.sqrt (C r : ℝ) * ‖w‖ := by
    have hMass : (κ r x).real univ ≤ 1 := by
      change (F.realStartKernel hNull R D L hb hρ hnoise (x,r)).real univ ≤ 1
      simpa only [measureReal_def,ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top
          (F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,r))
    have hNorm := (F.dominatedRieszRow_norm_sq_le R D hNull L hb hρ hnoise C hC hr x).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMass (C r).coe_nonneg)
    simp only [U,dominatedKernelL2Action,Real.toNNReal_coe]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hNorm) (norm_nonneg _))
  have hCont : ContinuousOn (fun x => (U r x w).re) J := by
    have he (x : ℝ) : U r x w = ∫ y, w y ∂κ r x := by
      simpa only [Real.toNNReal_coe] using hEval r (NNReal.coe_pos.mpr hr) x w
    simp_rw [he]
    exact Complex.continuous_re.comp_continuousOn
      (F.mixed_realTimeKernel_l2Action_continuousOn G hWall hlu hNull R D L hb hρ hnoise w hr)
  let π := projIcc l u hlu.le
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (U r (π x).val w).re)
    ((continuousOn_iff_continuous_domRestrict.mp hCont).comp continuous_projIcc)
    (Real.sqrt (C r : ℝ) * ‖w‖)
    (fun x => (Complex.abs_re_le_norm _).trans (hBound (π x).val))
  have hG (x : ℝ) (hx : x ∈ J) : g x = (U r x w).re := by
    change (U r (π x).val w).re = _
    rw [show π x = ⟨x,hx⟩ from projIcc_of_mem _ hx]
  let e := if isLower then u else l
  have he : e ∈ J := by dsimp only [e]; split <;> simp [hlu.le]
  have heK : κ r e = 0 := by
    apply F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (e,r)
    dsimp only [e]
    rw [hWall]
    cases isLower <;> simp [hlu.ne,hlu.ne.symm]
  have hGe : g e = 0 := by
    rw [hG e he,hEval r (NNReal.coe_pos.mpr hr),Real.toNNReal_coe,heK,integral_zero_measure,Complex.zero_re]
  have hGae : (fun y => g y) =ᵐ[ν] fun y => (S r w y).re := by
    filter_upwards [ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R),
      F.dominatedKernelL2Action_ae R D hNull L hb hρ hnoise hc one_pos C hC (NNReal.coe_pos.mpr hr) w] with y hy hw
    exact (hG y (Ioo_subset_Icc_self hy)).trans
      (by simpa only [T,Real.toNNReal_coe] using congrArg Complex.re hw)
  have hKernel (s : ℝ) (hs : 0 < s) (x : ℝ) :
      (∫ y, g y ∂κ s.toNNReal x) = (U r x (T s w)).re := by
    have hLe := hC s.toNNReal (Real.toNNReal_pos.mpr hs) x
    have hAC : κ s.toNNReal x ≪ ν := hLe.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
    have hInt : Integrable (fun y => S r w y) (κ s.toNNReal x) :=
      (((Lp.memLp (S r w)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).smul_measure ENNReal.coe_ne_top).mono_measure hLe
    calc
      _ = Complex.reCLM (∫ y, S r w y ∂κ s.toNNReal x) := by
        rw [integral_congr_ae (hAC.ae_le hGae)]
        exact Complex.reCLM.integral_comp_comm hInt
      _ = (U s x (S r w)).re := by rw [hEval s hs]; rfl
      _ = (U ((s : ℝ)+r) x w).re := by
        have h := hS s.toNNReal (Real.toNNReal_pos.mpr hs) r r.coe_nonneg x w
        simpa only [T,Real.coe_toNNReal _ hs.le,Real.toNNReal_coe] using congrArg Complex.re h.symm
      _ = _ := by rw [add_comm,hS r hr s hs.le]
  have hForcing (s : ℝ) (hs : 0 < s) :
      T s w = T (t+s-(r : ℝ)) f - (deriv T (t+s-(r : ℝ))) f := by
    have hTime : (t+s-(r : ℝ)) = (s.toNNReal : ℝ)+δ := by
      rw [Real.coe_toNNReal _ hs.le]
      dsimp only [δ]
      ring
    have hSemi : T ((s.toNNReal : ℝ)+δ) = T s * T δ := by
      have hPlus : ((s.toNNReal : ℝ)+δ).toNNReal = s.toNNReal + δ.toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_add,Real.coe_toNNReal _ hδ.le,
          Real.coe_toNNReal _ (add_nonneg s.toNNReal.coe_nonneg hδ.le)]
      change S ((s.toNNReal : ℝ)+δ).toNNReal = _
      rw [hPlus]
      exact F.l2Operator_add hNull R D L hb hρ hnoise hc one_pos s.toNNReal δ.toNNReal
    have hDeriv := F.l2Operator_deriv_add_left R D hNull L hb hρ hnoise hc one_pos
      s.toNNReal.coe_nonneg hδ
    change deriv T ((s.toNNReal : ℝ)+δ) = T ((s.toNNReal : ℝ)) * deriv T δ at hDeriv
    simp only [T,Real.toNNReal_coe] at hDeriv
    rw [hTime,hSemi,hDeriv]
    change T s (T δ f - (deriv T δ) f) = _
    simp only [map_sub,mul_apply_eq_comp]
    rfl
  have hData (s : ℝ) (hs : 0 < s) (x : ℝ) :
      (∫ y, g y ∂κ s.toNNReal x) =
        (U (t+s) x f).re - (U r x ((deriv T (t+s-(r : ℝ))) f)).re := by
    have hSplit : U (t+s) x f = U r x (T (t+s-(r : ℝ)) f) :=
      F.dominatedKernelL2Action_eq_fixed_anchor R D hNull L hb hρ hnoise hc one_pos C hC hr
        (show (r : ℝ) ≤ t+s by linarith) x f
    rw [hKernel s hs,hForcing s hs,hSplit]
    simp only [U,dominatedKernelL2Action,inner_sub_right,Complex.sub_re]
  have hResp (x : ℝ) :
      (∫ s in Ioi (0 : ℝ), Real.exp (-1*s) * (∫ y, g y ∂κ s.toNNReal x)) =
        (U t x f).re := by
    let V (s : ℝ) := (U (t+s) x f).re
    let H₀ (s : ℝ) := -Real.exp (-1*s) * V s
    let W (s : ℝ) := Real.exp (-1*s) * (∫ y, g y ∂κ s.toNNReal x)
    have hV (s : ℝ) (hs : 0 ≤ s) : HasDerivAt V
        (U r x ((deriv T (t+s-(r : ℝ))) f)).re s := by
      have hU := F.dominatedKernelL2Action_hasDerivAt_fixed_anchor R D hNull L hb hρ hnoise
        hc one_pos C hC hr (show (r : ℝ) < t+s by linarith) x f
      have hShift := hU.scomp_of_eq s ((hasDerivAt_id s).const_add t) rfl
      simp only [one_smul] at hShift
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hShift
    have hDeriv (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt H₀ (W s) s := by
      have hE : HasDerivAt (fun s : ℝ => -1*s) (-1) s := by
        simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul (-1 : ℝ)
      have h := hE.exp.neg.mul (hV s hs.le)
      have hExact : W s = -(Real.exp (-1*s) * -1) * V s +
          (-Real.exp (-1*s)) * (U r x ((deriv T (t+s-(r : ℝ))) f)).re := by
        change Real.exp (-1*s) * (∫ y, g y ∂κ s.toNNReal x) = _
        rw [hData s hs x]
        change Real.exp (-1*s) * (V s - _) = _
        ring
      rw [hExact]
      exact h
    have hMeas : Measurable W := by
      have hm : Measurable (fun p : ℝ × ℝ≥0 =>
          ∫ y, g y ∂F.realStartKernel hNull R D L hb hρ hnoise p) :=
        g.continuous.measurable.stronglyMeasurable.integral_kernel.measurable
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        (hm.comp (measurable_const.prodMk measurable_real_toNNReal))
    have hExpInt : IntegrableOn (fun s : ℝ => Real.exp (-1*s)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have hInt : IntegrableOn W (Ioi (0 : ℝ)) := by
      refine (hExpInt.mul_const ‖g‖).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun s => ?_)
      change ‖Real.exp (-1*s) * (∫ y, g y ∂κ s.toNNReal x)‖ ≤ Real.exp (-1*s) * ‖g‖
      rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_subprobability_le (κ s.toNNReal x)
          (F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,s.toNNReal))
          (norm_nonneg _) g.norm_coe_le_norm) (Real.exp_pos _).le
    have hTop : Tendsto H₀ atTop (𝓝 0) := by
      have hE : Tendsto (fun s : ℝ => Real.exp (-1*s)) atTop (𝓝 0) := by
        simpa only [neg_mul,one_mul] using Real.tendsto_exp_neg_atTop_nhds_zero
      have hET : Tendsto (fun s : ℝ => Real.exp (-1*s) *
          (‖F.dominatedRieszRow R D hNull L hb hρ hnoise C hC r x‖ * ‖f‖)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hE.mul_const _
      refine squeeze_zero_norm' ?_ hET
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
      have hs' : 0 ≤ s := hs
      have hSplit := F.dominatedKernelL2Action_eq_fixed_anchor R D hNull L hb hρ hnoise
        hc one_pos C hC hr (hr'.le.trans (le_add_of_nonneg_right hs')) x f
      have hBoundF : ‖T (t+s-(r : ℝ)) f‖ ≤ ‖f‖ := by
        exact ((T _).le_opNorm f).trans
          (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
            (F.l2Operator_opNorm_le hNull R D L hb hρ hnoise hc one_pos (t+s-(r : ℝ)).toNNReal)
            (norm_nonneg f)))
      change ‖-Real.exp (-1*s) * V s‖ ≤ _
      rw [norm_mul,norm_neg,Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      dsimp only [V]
      rw [show U (t+s) x f = U r x (T (t+s-(r : ℝ)) f) from hSplit]
      simp only [U,dominatedKernelL2Action,Real.toNNReal_coe]
      exact (Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hBoundF (norm_nonneg _)))
    have hEq := integral_Ioi_of_hasDerivAt_of_tendsto
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousAt).mul
        (hV 0 le_rfl).continuousAt).continuousWithinAt hDeriv hInt hTop
    change (∫ s in Ioi (0 : ℝ), W s) = 0 - H₀ 0 at hEq
    simpa only [W,H₀,V,mul_zero,Real.exp_zero,neg_mul,neg_zero,one_mul,add_zero,zero_sub,neg_neg] using hEq
  obtain ⟨v,hv,hvEq,hvNeumann,hvAbs,hvP⟩ :=
    F.mixed_realTimeKernel_resolvent_exists_poisson G hWall hlu hNull R D L hb hρ hnoise one_pos g hGe
  have hvU (x : ℝ) (hx : x ∈ J) : (U t x f).re = v x :=
    (hResp x).symm.trans (hvEq x hx)
  refine ⟨v,hv,fun x hx => (congrArg Complex.re (hEval t ht x f)).symm.trans (hvU x hx),
    hvNeumann,hvAbs,?_⟩
  intro x hx
  have hD := F.dominatedKernelL2Action_hasDerivAt_fixed_anchor R D hNull L hb hρ hnoise hc one_pos C hC hr hr' x f
  have hdRe : HasDerivAt (fun s : ℝ => (U s x f).re) (U r x ((deriv T δ) f)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hD
  have hGen : scalarDiffusionGenerator a b v x = (U r x ((deriv T δ) f)).re := by
    have h := hvP x hx
    have hSplit : U t x f = U r x (T δ f) :=
      F.dominatedKernelL2Action_eq_fixed_anchor R D hNull L hb hρ hnoise hc one_pos C hC hr hr'.le x f
    rw [one_mul,← hvU x hx,hG x hx,hSplit] at h
    change (U r x (T δ f)).re - scalarDiffusionGenerator a b v x = (U r x w).re at h
    simp only [w,U,dominatedKernelL2Action,inner_sub_right,Complex.sub_re] at h ⊢
    linarith only [h]
  rw [hGen]
  apply hdRe.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact congrArg Complex.re (hEval s hs x f).symm

include G hWall hlu in
/-- The literal positive-time action has zero one-sided derivative at the
reflecting wall, with the derivative taken within the physical interval. -/
theorem mixed_realTimeKernel_l2Action_real_hasDerivWithinAt_wall (f : H) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun x => (∫ y, f y ∂κ t.toNNReal x).re) 0 J wall := by
  obtain ⟨v,_,hV,hDeriv,_,_⟩ :=
    F.mixed_realTimeKernel_l2Action_real_exists_neumann G hWall hlu hNull R D L hb hρ hnoise f ht
  have hw : wall ∈ J := by
    rw [hWall]
    cases isLower <;> simp [hlu.le]
  exact hDeriv.hasDerivWithinAt.congr_of_mem hV hw


include G hWall hlu in
/-- Each terminal slice of the actual mixed relative density has a spatial
C² representative across the physical endpoints. Its time derivative
agrees there with the original scalar generator of that representative. -/
theorem actualFiniteMixedRelativeDensity_exists_neumann {t : ℝ} (ht : 0 < t) (y : ℝ) :
    let p (s x : ℝ) := F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hnoise s.toNNReal x y
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) ∧
      EqOn (p t) v J ∧ HasDerivAt v 0 wall ∧ v (if isLower then u else l) = 0 ∧
      (∀ x ∈ J, HasDerivAt (fun s => p s x) (scalarDiffusionGenerator a b v x) t) := by
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  have hc : anchor ∈ Ioo l u := ⟨by linarith,by linarith⟩
  let r := (t/4).toNNReal
  let d := F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hnoise
  let U := F.dominatedKernelL2Action R D hNull L hb hρ hnoise C hC
  let f := F.dominatedRieszRow R D hNull L hb hρ hnoise C hC r y
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrt : (r : ℝ)+(r : ℝ) < t := by
    simp only [r,Real.coe_toNNReal (t/4) (by positivity)]
    linarith
  have hEq (s : ℝ) (hs : (r : ℝ)+(r : ℝ) < s) (x : ℝ) :
      d s.toNNReal x y = (∫ z, f z ∂κ (s-(r : ℝ)).toNNReal x).re := by
    have hs₀ : 0 < s := (add_nonneg r.coe_nonneg r.coe_nonneg).trans_lt hs
    have hSplit : r ≤ s.toNNReal/2 := by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_div,Real.coe_toNNReal _ hs₀.le,NNReal.coe_ofNat]
      linarith
    have hTime : s.toNNReal-(r+r) = (s-((r : ℝ)+(r : ℝ))).toNNReal := by
      have hLe : r+r ≤ s.toNNReal := by
        apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_add,Real.coe_toNNReal _ hs₀.le]
        exact hs.le
      apply NNReal.eq
      rw [NNReal.coe_sub hLe,Real.coe_toNNReal _ hs₀.le,NNReal.coe_add,
        Real.coe_toNNReal _ (sub_nonneg.mpr hs.le)]
    have hAnchor : (r : ℝ) ≤ s-(r : ℝ) := by linarith
    have hs' : 0 < s-(r : ℝ) := (NNReal.coe_pos.mpr hr).trans_le hAnchor
    have hK := F.dominatedRieszRow_eval R D hNull L hb hρ hnoise C hC (Real.toNNReal_pos.mpr hs') x f
    have he : U (s-(r : ℝ)) x f = U r x
        (F.l2Operator hNull R D L hb hρ hnoise hc one_pos (s-(r : ℝ)-(r : ℝ)).toNNReal f) :=
      F.dominatedKernelL2Action_eq_fixed_anchor R D hNull L hb hρ hnoise hc one_pos C hC hr hAnchor x f
    rw [← hK]
    change d s.toNNReal x y = (U (s-(r : ℝ)) x f).re
    rw [he]
    unfold d actualFiniteMixedRelativeDensity
    rw [F.dominatedRelativeDensity_eq_fixed_split R D hNull L hb hρ hnoise hc one_pos C hC hr hSplit x y,hTime]
    simp only [U,dominatedKernelL2Action,Real.toNNReal_coe,f]
    rw [show s-(r : ℝ)-(r : ℝ) = s-((r : ℝ)+(r : ℝ)) by ring]
  have ht' : 0 < t-(r : ℝ) := by
    have hr₀ : 0 ≤ (r : ℝ) := r.coe_nonneg
    linarith
  obtain ⟨v,hv,hMatch,hNeumann,hAbs,hBack⟩ :=
    F.mixed_realTimeKernel_l2Action_real_exists_neumann G hWall hlu hNull R D L hb hρ hnoise f ht'
  refine ⟨v,hv,fun x hx => (hEq t hrt x).trans (hMatch x hx),hNeumann,hAbs,?_⟩
  intro x hx
  have hShift := (hBack x hx).scomp_of_eq t ((hasDerivAt_id t).sub_const (r : ℝ)) rfl
  simp only [one_smul] at hShift
  apply hShift.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hrt] with s hs
  exact hEq s hs x

include G hWall hlu in
/-- The actual mixed relative density has zero physical derivative within
the interval at its reflecting starting wall. -/
theorem actualFiniteMixedRelativeDensity_hasDerivWithinAt_reflecting {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivWithinAt (fun x => F.actualFiniteMixedRelativeDensity
      G hWall hlu hNull R D L hb hρ hnoise t.toNNReal x y) 0 J wall := by
  obtain ⟨v,_,hMatch,hNeumann,_,_⟩ :=
    F.actualFiniteMixedRelativeDensity_exists_neumann G hWall hlu hNull R D L hb hρ hnoise ht y
  have hw : wall ∈ J := by
    rw [hWall]
    cases isLower <;> simp [hlu.le]
  exact hNeumann.hasDerivWithinAt.congr_of_mem hMatch hw

include G hWall hlu in
/-- Speed symmetry gives the same reflecting derivative in the terminal
coordinate. -/
theorem actualFiniteMixedRelativeDensity_hasDerivWithinAt_reflecting_terminal
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivWithinAt (fun y => F.actualFiniteMixedRelativeDensity
      G hWall hlu hNull R D L hb hρ hnoise t.toNNReal x y) 0 J wall := by
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  let q := F.dominatedRieszRow R D hNull L hb hρ hnoise C hC (t.toNNReal/2)
  have hSym (y : ℝ) :
      F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hnoise t.toNNReal x y =
      F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hnoise t.toNNReal y x :=
    halfTimeRieszDensity_symm ν q x y
  simpa only [hSym] using
    (F.actualFiniteMixedRelativeDensity_hasDerivWithinAt_reflecting G hWall hlu hNull R D L hb hρ hnoise ht x)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
