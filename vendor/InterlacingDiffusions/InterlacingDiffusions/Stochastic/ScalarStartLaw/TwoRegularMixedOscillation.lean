module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedLifetimeLaw
public import InterlacingDiffusions.Stochastic.ReflectedScalarLamperti

/-! Uniform short-time oscillation estimates for the actual scalar laws
on a compact interval with two regular endpoints. The physical mixed
law reflects at one endpoint and is killed at the other. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)

set_option maxHeartbeats 1500000 in
/-- Stop the actual reflected Dynkin inequality at a closed exit. If
the clock can stop before the cap, a nonnegative generator majorant
extends the occupation to the deterministic horizon. -/
theorem reflected_stopped_forward_dynkin_le
    (hlu : l < u) (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (x : Icc l u) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hL : deriv f l ≤ 0) (hU : 0 ≤ deriv f u) (hg : Measurable g)
    (Cg : ℝ≥0) (hgB : ∀ z, ‖g z‖ ≤ (Cg : ℝ))
    (hGen : ∀ z ∈ Icc l u, scalarDiffusionGenerator E.diffusion E.drift f z ≤ g z)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (q · ω)) (T : ℝ≥0)
    (hExtra : ∀ ω, boundedClosedExitTime q T ω < T → ∀ z, 0 ≤ g z) :
    let Y := (F.reflected x).path
    let τ (ω : Ω) := boundedClosedExitTime q T ω
    Integrable (fun ω => f (Y (τ ω) ω)) P ∧
    IntegrableOn (fun r : ℝ => ∫ ω, g (Y r.toNNReal ω) ∂P) (Ioc 0 (T : ℝ)) volume ∧
    (∫ ω, f (Y (τ ω) ω) ∂P) - f x.val ≤
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, g (Y r.toNNReal ω) ∂P := by
  intro Y τ
  have hτLe (ω : Ω) : τ ω ≤ T := boundedClosedExitTime_le q T ω
  have hτMin (ω : Ω) : min T (boundedClosedExitTime q T ω) = τ ω :=
    min_eq_right (hτLe ω)
  let U := F.reflected x
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  have hReg := U.path_regular E.regular (mem_univ _) hAl hlu huC (subset_univ _)
  have hInit : Y 0 =ᵐ[P] (fun _ => x.val) :=
    ae_of_all _ (U.path_initial E.regular (mem_univ _) (subset_univ _)
      ⟨hAl.le.trans x.property.1,x.property.2.trans huC.le⟩)
  have hYa : StronglyAdapted ℱ Y := U.path_adapted
  obtain ⟨Z,hZa,_,hZeq⟩ := exists_continuous_adapted_initial_repair ℱ hNull
    (fun _ => x.val) stronglyMeasurable_const Y hYa (hReg.mono fun _ h => h.1) hInit
  have hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (Z ω).continuous)
      (fun t => ((hZa t).mono (ℱ.le t)).measurable)
  have hSwap := ScalarStartLaw.integral_bounded_occupation_swap (P := P)
    (X := fun r ω => Z ω r) (τ := fun _ => (⊤ : WithTop ℝ≥0)) hZm
    measurable_const hg Cg hgB T
  simp only [scalarLifetimeCutoff,WithTop.coe_lt_top,ite_true] at hSwap
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let : IsFiniteMeasure μ := ⟨by dsimp only [μ]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hGi : Integrable (fun p : ℝ × Ω => g (Z p.2 p.1.toNNReal)) (μ.prod P) :=
    Integrable.of_bound
      (hg.comp (hZm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
      Cg (ae_of_all _ fun p => hgB _)
  have hSi : Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), g (Z ω r.toNNReal)) P :=
    hGi.swap.integral_prod_left
  have hEq : ∀ r : ℝ, (∫ ω, g (Z ω r.toNNReal) ∂P) = ∫ ω, g (Y r.toNNReal ω) ∂P :=
    fun r => integral_congr_ae (hZeq.mono fun _ he => congrArg g (he r.toNNReal))
  have hTimeInt : IntegrableOn (fun r : ℝ => ∫ ω, g (Y r.toNNReal ω) ∂P) (Ioc 0 (T : ℝ)) volume :=
    hGi.integral_prod_left.congr (ae_of_all _ hEq)
  obtain ⟨S,hS,_,_,_,_⟩ := U.exists_source_reflectedPrefixEquation_with_regulator_agreement
    E.regular (mem_univ _) hAl hlu huC (subset_univ _) hNull T
  let X := S.auxiliaryPath
  have hXc := S.auxiliaryPath_continuous
  have hXa := S.auxiliaryPath_adapted
  have hfd : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hfdd : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  let W (s : ℝ≥0) (ω : Ω) := deriv f (X s ω) * S.noise s ω
  have hWa : StronglyAdapted ℱ W := fun s =>
    (hfd.comp_stronglyMeasurable (hXa s)).mul (S.noise_adapted s)
  have hWc : ∀ᵐ ω ∂P, Continuous (W · ω) := by
    filter_upwards [hXc,S.noise_continuous] with ω hx hn
    exact (hfd.comp hx).mul hn
  obtain ⟨J,hJa,hJc,hJs,hIto⟩ := scalar_ito_C2_finiteVariation_continuous hB ℱ hBa hind
    X S.drift S.noise hXa hXc S.drift_integrable S.noise_adapted S.noise_continuous
    S.lowerPush S.upperPush S.continuous_lower S.continuous_upper S.lower_zero S.upper_zero
    S.regulator_adapted S.toPrefixSolution.integral_equation f hf
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfd.continuousOn (s := Icc l u))
  have hNoiseCont : ContinuousOn (fun z => Real.sqrt (2 * E.diffusion z)) (Icc l u) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul (E.regular.diffusion.continuousOn.mono (subset_univ _)))
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hNoiseCont
  have hS' : S.path = Y := hS
  have hWb : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, ‖W s ω‖ ≤ (M.toNNReal * N.toNNReal : ℝ≥0) := by
    filter_upwards [S.auxiliaryPath_prefix,S.noise_prefix,hReg] with ω hXY hn hR s hs
    have hx : S.path s ω ∈ Icc l u := hS' ▸ hR.2 s
    change ∀ t ≤ T, X t ω = S.path t ω at hXY
    have hsT := hs.trans (hτLe ω)
    have hd : ‖deriv f (X s ω)‖ ≤ (M.toNNReal : ℝ) := by
      rw [hXY s hsT]
      exact (hM _ hx).trans (Real.le_coe_toNNReal M)
    have hnoise : ‖S.noise s ω‖ ≤ (N.toNNReal : ℝ) := by
      rw [hn s hsT]
      exact (hN _ hx).trans (Real.le_coe_toNNReal N)
    simpa only [W,norm_mul,NNReal.coe_mul] using
      mul_le_mul hd hnoise (norm_nonneg _) M.toNNReal.coe_nonneg
  have hWb' : ∀ᵐ ω ∂P, ∀ s ≤ min T (boundedClosedExitTime q T ω),
      ‖W s ω‖ ≤ (M.toNNReal * N.toNNReal : ℝ≥0) := by
    simpa only [hτMin] using hWb
  have hJMean : Integrable (fun ω => J (τ ω) ω) P ∧ (∫ ω, J (τ ω) ω ∂P) = 0 := by
    simpa only [hτMin] using canonicalLocalItoSpec_closed_exit_prefix_mean hB ℱ hBa hind
      W hWa hWc J ⟨hJa,hJc,hJs⟩ q hqa hqc T T le_rfl (M.toNNReal*N.toNNReal) hWb'
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuous.continuousOn (s := Icc l u))
  let V (r : ℝ≥0) (ω : Ω) : Fin 1 → ℝ := fun _ => Y r ω
  have hVa : StronglyAdapted ℱ V := by
    intro r
    let : MeasurableSpace Ω := ℱ r
    exact (Measurable.of_eval fun _ => (hYa r).measurable).stronglyMeasurable
  have hVc : ∀ᵐ ω ∂P, Continuous (V · ω) :=
    hReg.mono (fun ω hc => continuous_pi fun _ => hc.1)
  have hYτ : AEStronglyMeasurable (fun ω => Y (τ ω) ω) P := by
    have hVτ := closed_exit_stopped_vector_aestronglyMeasurable ℱ q hqa hqc 1 V hVa hVc T T
    exact (continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable (by simpa only [hτMin] using hVτ)
  have hFi : Integrable (fun ω => f (Y (τ ω) ω)) P :=
    Integrable.of_bound (hf.continuous.comp_aestronglyMeasurable hYτ) D
      (hReg.mono fun ω h => hD _ (h.2 (τ ω)))
  refine ⟨hFi,hTimeInt,?_⟩
  have h₂ : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  have hPoint : ∀ᵐ ω ∂P, f (Y (τ ω) ω) - f x.val - J (τ ω) ω ≤
      ∫ r in Ioc (0 : ℝ) (T : ℝ), g (Z ω r.toNNReal) := by
    filter_upwards [hIto,S.auxiliaryPath_prefix,S.noise_prefix,S.drift_prefix,S.drift_continuous,
      S.noise_continuous,hXc,S.lower_contact,S.upper_contact,
      S.lower_zero,S.upper_zero,hInit,hReg,hZeq] with ω hIt hXY hn hb hbc hnc hxc hcL hcU hL0 hU0 hi hR hZ
    change ∀ s ≤ T, X s ω = S.path s ω at hXY
    have hL' := wall_integral_eq_push (S.lowerPush ω) (S.path · ω) (X · ω) (deriv f)
      l (T := τ ω) (hτLe ω) hL0 hXY (by simpa only [scalarConstantWall_apply] using hcL)
    have hU' := wall_integral_eq_push (S.upperPush ω) (S.path · ω) (X · ω) (deriv f)
      u (T := τ ω) (hτLe ω) hU0 hXY (by simpa only [scalarConstantWall_apply] using hcU)
    have hLn : 0 ≤ S.lowerPush ω (τ ω) := hL0 ▸ (S.lowerPush ω).mono bot_le
    have hUn : 0 ≤ S.upperPush ω (τ ω) := hU0 ▸ (S.upperPush ω).mono bot_le
    have hWall : deriv f l * S.lowerPush ω (τ ω) - deriv f u * S.upperPush ω (τ ω) ≤ 0 :=
      sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hL hLn).trans (mul_nonneg hU hUn))
    have hF := hIt (τ ω)
    rw [hL',hU',hXY (τ ω) (hτLe ω),hXY 0 bot_le,hS',hi] at hF
    let A (r : ℝ) := deriv f (X r.toNNReal ω) * S.drift r.toNNReal ω
    let Q (r : ℝ) := iteratedDeriv 2 f (X r.toNNReal ω) * S.noise r.toNNReal ω^2
    have hA : Continuous A := ((hfd.comp hxc).mul hbc).comp continuous_real_toNNReal
    have hQ : Continuous Q := ((hfdd.comp hxc).mul (hnc.pow 2)).comp continuous_real_toNNReal
    have hAi : IntegrableOn A (Ioc (0 : ℝ) (τ ω : ℝ)) volume :=
      hA.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hQi : IntegrableOn Q (Ioc (0 : ℝ) (τ ω : ℝ)) volume :=
      hQ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hGiT : IntegrableOn (fun r : ℝ => g (Z ω r.toNNReal)) (Ioc 0 (T : ℝ)) volume :=
      Integrable.of_bound (hg.comp ((Z ω).continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable
        Cg (ae_of_all _ fun r => hgB _)
    have hSub : Ioc (0 : ℝ) (τ ω : ℝ) ⊆ Ioc 0 (T : ℝ) :=
      Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (hτLe ω))
    have hGi' := hGiT.mono_set hSub
    have hTimeComparison :
        (∫ r in Ioc (0 : ℝ) (τ ω : ℝ), g (Z ω r.toNNReal)) ≤
          ∫ r in Ioc (0 : ℝ) (T : ℝ), g (Z ω r.toNNReal) := by
      by_cases h : τ ω < T
      · exact setIntegral_mono_set hGiT (ae_of_all _ (fun _ => hExtra ω h _)) (ae_of_all _ hSub)
      · rw [le_antisymm (hτLe ω) (le_of_not_gt h)]
    have hCompare : (∫ r in Ioc (0 : ℝ) (τ ω : ℝ), A r + (1/2 : ℝ)*Q r) ≤
        ∫ r in Ioc (0 : ℝ) (τ ω : ℝ), g (Z ω r.toNNReal) := by
      apply setIntegral_mono_on (hAi.add (hQi.const_mul (1/2 : ℝ))) hGi' measurableSet_Ioc
      intro r hr
      have hs : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (hτLe ω)
      have hx := hR.2 r.toNNReal
      have hapos : 0 ≤ 2 * E.diffusion (Y r.toNNReal ω) :=
        mul_nonneg (by norm_num) (E.regular.positive _ (mem_univ _)).le
      have hG := hGen _ hx
      have he : A r + (1/2 : ℝ)*Q r = scalarDiffusionGenerator E.diffusion E.drift f (Y r.toNNReal ω) := by
        simp only [A,Q,hXY _ hs,hn _ hs,hb _ hs,hS',h₂,Real.sq_sqrt hapos,scalarDiffusionGenerator]
        ring
      change A r + (1/2 : ℝ)*Q r ≤ g (Z ω r.toNNReal)
      rw [he,hZ]
      exact hG
    rw [integral_add hAi (hQi.const_mul (1/2 : ℝ)),integral_const_mul] at hCompare
    dsimp only [A,Q] at hCompare
    linarith only [hF,hCompare,hWall,hTimeComparison]
  have hMean : (∫ ω, f (Y (τ ω) ω) - f x.val - J (τ ω) ω ∂P) ≤
      ∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), g (Z ω r.toNNReal)) ∂P :=
    integral_mono_ae ((hFi.sub (integrable_const _)).sub hJMean.1) hSi hPoint
  rw [integral_sub (f := fun ω => f (Y (τ ω) ω) - f x.val) (g := fun ω => J (τ ω) ω)
      (hFi.sub (integrable_const _)) hJMean.1,
    integral_sub (f := fun ω => f (Y (τ ω) ω)) (g := fun _ => f x.val) hFi (integrable_const _),
    integral_const,probReal_univ,one_smul,hJMean.2,sub_zero,hSwap] at hMean
  exact hMean.trans_eq (setIntegral_congr_fun measurableSet_Ioc fun r _ => hEq r)

/-- Both actual regulator terms in the reflected Dynkin formula are
nonpositive when the test decreases at the lower wall and increases
at the upper wall. -/
theorem reflected_timeLaw_forward_dynkin_le
    (hlu : l < u) (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (x : Icc l u) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hL : deriv f l ≤ 0) (hU : 0 ≤ deriv f u) (hg : Measurable g)
    (Cg : ℝ≥0) (hgB : ∀ z, ‖g z‖ ≤ (Cg : ℝ))
    (hGen : ∀ z ∈ Icc l u, scalarDiffusionGenerator E.diffusion E.drift f z ≤ g z)
    (T : ℝ≥0) :
    let Y := (F.reflected x).path
    IntegrableOn (fun r : ℝ => ∫ ω, g (Y r.toNNReal ω) ∂P) (Ioc 0 (T : ℝ)) volume ∧
    (∫ ω, f (Y T ω) ∂P) - f x.val ≤
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, g (Y r.toNNReal ω) ∂P := by
  let q (_ : ℝ≥0) (_ : Ω) : ℝ := 1
  have hqa : StronglyAdapted ℱ q := fun _ => stronglyMeasurable_const
  have hqc : ∀ᵐ ω ∂P, Continuous (q · ω) := ae_of_all _ fun _ => continuous_const
  have hCap (ω : Ω) : boundedClosedExitTime q T ω = T := by
    apply le_antisymm (boundedClosedExitTime_le q T ω)
    by_contra hh
    have hh' := boundedClosedExitTime_touch q T ω continuous_const (lt_of_not_ge hh)
    norm_num [q] at hh'
  have hG := F.reflected_stopped_forward_dynkin_le hlu hNull x f g hf hL hU hg Cg hgB hGen q hqa hqc T
    (fun ω h _ => by
      rw [hCap ω] at h
      exact False.elim ((lt_irrefl T) h))
  simpa only [hCap] using hG.2

private theorem centeredPow_hasDerivAt (x z : ℝ) (n : ℕ) :
    HasDerivAt (fun y : ℝ => (y-x)^n) ((n : ℝ) * (z-x)^(n-1)) z := by
  simpa only [id_eq,mul_one,Pi.pow_def] using (((hasDerivAt_id z).sub_const x).pow n)

private theorem centeredSquared_deriv (x : ℝ) :
    deriv (fun y : ℝ => (y-x)^2) = fun y => 2 * (y-x) := by
  funext z
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using (centeredPow_hasDerivAt x z 2).deriv

private theorem centeredSquared_deriv₂ (x z : ℝ) :
    deriv (deriv (fun y : ℝ => (y-x)^2)) z = 2 := by
  rw [centeredSquared_deriv]
  simpa only [id_eq,mul_one] using (((hasDerivAt_id z).sub_const x).const_mul 2).deriv

private theorem centeredFourth_deriv (x : ℝ) :
    deriv (fun y : ℝ => (y-x)^4) = fun y => 4 * (y-x)^3 := by
  funext z
  exact (centeredPow_hasDerivAt x z 4).deriv

private theorem centeredFourth_deriv₂ (x z : ℝ) :
    deriv (deriv (fun y : ℝ => (y-x)^4)) z = 12 * (z-x)^2 := by
  rw [centeredFourth_deriv,(centeredPow_hasDerivAt x z 3 |>.const_mul 4).deriv]
  norm_num
  ring

set_option maxHeartbeats 1500000 in
/-- The fourth displacement of the actual physical reflected path,
stopped by any bounded continuous adapted exit, is bounded by a
constant times the square of elapsed time. The constant is uniform
in the sensor and in the start, including either wall. -/
theorem exists_reflected_stopped_fourth_displacement_bound
    (hlu : l < u) (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N) :
    ∃ C : ℝ≥0, ∀ (x : Icc l u) (q : ℝ≥0 → Ω → ℝ),
      StronglyAdapted ℱ q → (∀ᵐ ω ∂P, Continuous (q · ω)) → ∀ (t : ℝ≥0),
      let Y (ω : Ω) := ((F.reflected x).path (boundedClosedExitTime q t ω) ω - x.val)^4
      Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ (C : ℝ) * (t : ℝ)^2 := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc l u) (E.regular.diffusion.continuousOn.mono (subset_univ _))
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc l u) (E.regular.drift.mono (subset_univ _))
  let d := u-l
  let C₂ := 2 * (A.toNNReal : ℝ) + 2 * (D.toNNReal : ℝ) * d
  let C₄ := 12 * (A.toNNReal : ℝ) + 4 * (D.toNNReal : ℝ) * d
  have hd : 0 ≤ d := sub_nonneg.mpr hlu.le
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₄ : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  refine ⟨(C₄*C₂).toNNReal, ?_⟩
  intro x q hqa hqc t
  let Y := (F.reflected x).path
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  have hRange := ((F.reflected x).path_regular E.regular (mem_univ _) hAl hlu huC (subset_univ _)).mono
    (fun ω h => h.2)
  have hDis (z : ℝ) (hz : z ∈ Icc l u) : |z-x.val| ≤ d := by
    rw [abs_le]
    have hx := x.property
    exact ⟨by dsimp [d]; linarith [hz.1,hx.2],by dsimp [d]; linarith [hz.2,hx.1]⟩
  have hDrift (z : ℝ) (hz : z ∈ Icc l u) :
      E.drift z * (z-x.val) ≤ (D.toNNReal : ℝ) * d := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((hD z hz).trans (Real.le_coe_toNNReal D)) (hDis z hz) (abs_nonneg _) D.toNNReal.coe_nonneg
  have hDiff (z : ℝ) (hz : z ∈ Icc l u) : E.diffusion z ≤ (A.toNNReal : ℝ) :=
    (le_abs_self _).trans ((hA z hz).trans (Real.le_coe_toNNReal A))
  let f₂ (z : ℝ) := (z-x.val)^2
  let f₄ (z : ℝ) := (z-x.val)^4
  have hBase : ContDiff ℝ 2 (fun z : ℝ => z-x.val) := contDiff_id.sub contDiff_const
  have hf₂ : ContDiff ℝ 2 f₂ := hBase.pow 2
  have hf₄ : ContDiff ℝ 2 f₄ := hBase.pow 4
  have hL₂ : deriv f₂ l ≤ 0 := by
    change deriv (fun z : ℝ => (z-x.val)^2) l ≤ 0
    rw [centeredSquared_deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr x.property.1)
  have hU₂ : 0 ≤ deriv f₂ u := by
    change 0 ≤ deriv (fun z : ℝ => (z-x.val)^2) u
    rw [centeredSquared_deriv]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr x.property.2)
  have hL₄ : deriv f₄ l ≤ 0 := by
    change deriv (fun z : ℝ => (z-x.val)^4) l ≤ 0
    rw [centeredFourth_deriv]
    have h : l-x.val ≤ 0 := sub_nonpos.mpr x.property.1
    have hCube : (l-x.val)^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hCube
  have hU₄ : 0 ≤ deriv f₄ u := by
    change 0 ≤ deriv (fun z : ℝ => (z-x.val)^4) u
    rw [centeredFourth_deriv]
    exact mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr x.property.2) _)
  have hRate₂ (z : ℝ) (hz : z ∈ Icc l u) :
      scalarDiffusionGenerator E.diffusion E.drift f₂ z ≤ C₂ := by
    have hFD : deriv f₂ = fun y => 2*(y-x.val) := centeredSquared_deriv _
    have hFDD : deriv (deriv f₂) z = 2 := centeredSquared_deriv₂ _ _
    rw [scalarDiffusionGenerator,hFDD,hFD]
    dsimp only [C₂]
    linarith only [hDiff z hz,hDrift z hz]
  have hRate₄ (z : ℝ) (hz : z ∈ Icc l u) :
      scalarDiffusionGenerator E.diffusion E.drift f₄ z ≤ C₄ * f₂ z := by
    have hFD : deriv f₄ = fun y => 4*(y-x.val)^3 := centeredFourth_deriv _
    have hFDD : deriv (deriv f₄) z = 12*(z-x.val)^2 := centeredFourth_deriv₂ _ _
    rw [scalarDiffusionGenerator,hFDD,hFD]
    have hRate : 12 * E.diffusion z + 4 * (E.drift z * (z-x.val)) ≤ C₄ := by
      dsimp only [C₄]
      linarith only [hDiff z hz,hDrift z hz]
    calc
      _ = (12 * E.diffusion z + 4 * (E.drift z * (z-x.val))) * f₂ z := by dsimp [f₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRate (sq_nonneg _)
  have hConst (q : ℝ≥0) (c : ℝ) :
      (∫ _ in Ioc (0 : ℝ) (q : ℝ), c) = c * (q : ℝ) := by
    simp only [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal q.coe_nonneg,smul_eq_mul,mul_comm]
  have h₂ (q : ℝ≥0) : (∫ ω, f₂ (Y q ω) ∂P) ≤ C₂ * (q : ℝ) := by
    have hI := (F.reflected_timeLaw_forward_dynkin_le hlu hNull x f₂ (fun _ => C₂) hf₂
      hL₂ hU₂ measurable_const C₂.toNNReal (fun _ => by simp [Real.norm_eq_abs,abs_of_nonneg hC₂,hC₂])
      hRate₂ q).2
    simpa only [Y,f₂,sub_self,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero,integral_const,
      probReal_univ,one_smul,hConst] using hI
  let g := (Icc l u).indicator (fun z : ℝ => C₄ * f₂ z)
  have hg : Measurable g :=
    (continuous_const.mul hf₂.continuous).measurable.indicator measurableSet_Icc
  have hgNorm (z : ℝ) : ‖g z‖ ≤ ((C₄*d^2).toNNReal : ℝ) := by
    by_cases hz : z ∈ Icc l u
    · dsimp only [g]
      rw [Set.indicator_of_mem hz,Real.norm_of_nonneg (mul_nonneg hC₄ (sq_nonneg _)),
        Real.toNNReal_of_nonneg (mul_nonneg hC₄ (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ hC₄
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hDis z hz) _
    · dsimp only [g]
      rw [Set.indicator_of_notMem hz,norm_zero]
      exact NNReal.coe_nonneg _
  have hGen (z : ℝ) (hz : z ∈ Icc l u) :
      scalarDiffusionGenerator E.diffusion E.drift f₄ z ≤ g z := by
    dsimp only [g]
    rw [Set.indicator_of_mem hz]
    exact hRate₄ z hz
  have hGN (z : ℝ) : 0 ≤ g z := by
    dsimp only [g]
    by_cases hz : z ∈ Icc l u
    · rw [indicator_of_mem hz]
      exact mul_nonneg hC₄ (sq_nonneg _)
    · rw [indicator_of_notMem hz]
  obtain ⟨hFi,hGi,hG⟩ := F.reflected_stopped_forward_dynkin_le hlu hNull x f₄ g hf₄
    hL₄ hU₄ hg (C₄*d^2).toNNReal hgNorm hGen q hqa hqc t (fun _ _ => hGN)
  refine ⟨hFi,?_⟩
  have hInt (q : ℝ≥0) : (∫ ω, g (Y q ω) ∂P) = C₄ * ∫ ω, f₂ (Y q ω) ∂P := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hRange] with ω hω
    exact indicator_of_mem (hω q) _
  have hTime (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (t : ℝ)) :
      (∫ ω, g (Y r.toNNReal ω) ∂P) ≤ (C₄*C₂) * (t : ℝ) := by
    rw [hInt]
    have hle : (r.toNNReal : ℝ) ≤ (t : ℝ) := by
      rw [Real.toNNReal_of_nonneg hr.1.le]
      exact hr.2
    calc
      _ ≤ C₄ * (C₂ * (r.toNNReal : ℝ)) := mul_le_mul_of_nonneg_left (h₂ r.toNNReal) hC₄
      _ = (C₄ * C₂) * (r.toNNReal : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (mul_nonneg hC₄ hC₂)
  have hBound := setIntegral_mono_on hGi (integrableOn_const measure_Ioc_lt_top.ne)
    measurableSet_Ioc hTime
  have hF₄₀ : f₄ x.val = 0 := by simp [f₄]
  rw [hF₄₀,sub_zero] at hG
  rw [hConst] at hBound
  rw [Real.toNNReal_of_nonneg (mul_nonneg hC₄ hC₂),pow_two,← mul_assoc]
  exact hG.trans hBound

/-- Terminal fourth displacement for the actual physical reflected path. -/
theorem exists_reflected_fourth_displacement_bound
    (hlu : l < u) (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N) :
    ∃ C : ℝ≥0, ∀ (x : Icc l u) (t : ℝ≥0),
      (∫ ω, ((F.reflected x).path t ω - x.val)^4 ∂P) ≤ (C : ℝ) * (t : ℝ)^2 := by
  obtain ⟨C,hC⟩ := F.exists_reflected_stopped_fourth_displacement_bound hlu hNull
  refine ⟨C,?_⟩
  intro x t
  let q (_ : ℝ≥0) (_ : Ω) : ℝ := 1
  have hqa : StronglyAdapted ℱ q := fun _ => stronglyMeasurable_const
  have hqc : ∀ᵐ ω ∂P, Continuous (q · ω) := ae_of_all _ fun _ => continuous_const
  have hCap (ω : Ω) : boundedClosedExitTime q t ω = t := by
    apply le_antisymm (boundedClosedExitTime_le q t ω)
    by_contra hh
    have hh' := boundedClosedExitTime_touch q t ω continuous_const (lt_of_not_ge hh)
    norm_num [q] at hh'
  simpa only [hCap] using (hC x q hqa hqc t).2

/-- Anchored path oscillation on an actual deterministic elapsed window.
This uses the physical displacement at the raw closed exit time. -/
theorem exists_reflected_oscillation_bound
    (hlu : l < u) (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N) :
    ∃ C : ℝ≥0, ∀ (x : Icc l u) (t : ℝ≥0) (ε : ℝ), 0 < ε →
      P {ω | ∃ r ≤ t, ε < |(F.reflected x).path r ω - x.val|} ≤
        (C : ℝ≥0∞) * (t : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4) := by
  obtain ⟨C,hC⟩ := F.exists_reflected_stopped_fourth_displacement_bound hlu hNull
  refine ⟨C,?_⟩
  intro x t ε hε
  let U := F.reflected x
  let q (r : ℝ≥0) (ω : Ω) := ε - |U.path r ω - x.val|
  have hqa : StronglyAdapted ℱ q := fun r => stronglyMeasurable_const.sub
    (continuous_abs.comp_stronglyMeasurable ((U.path_adapted r).sub stronglyMeasurable_const))
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  have hqc : ∀ᵐ ω ∂P, Continuous (q · ω) :=
    (U.path_regular E.regular (mem_univ _) hAl hlu huC (subset_univ _)).mono
      (fun ω h => continuous_const.sub (h.1.sub continuous_const).abs)
  let τ (ω : Ω) := boundedClosedExitTime q t ω
  let f (ω : Ω) := (U.path (τ ω) ω-x.val)^4
  let e := ENNReal.ofReal (ε^4)
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hε _)).ne'
  have heT : e ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨hf,hMean⟩ := hC x q hqa hqc t
  have hHit : ∀ᵐ ω ∂P,
      (∃ r ≤ t, ε < |U.path r ω - x.val|) → ε ≤ |U.path (τ ω) ω - x.val| := by
    filter_upwards [hqc] with ω hqcω hω
    obtain ⟨r,hr,hεr⟩ := hω
    have hQr : q r ω < 0 := sub_neg.mpr hεr
    have hτr : τ ω ≤ r := le_of_not_gt fun hlt =>
      (not_lt_of_ge hQr.le) (boundedClosedExitTime_before q t ω r hlt)
    have hQ : q (τ ω) ω ≤ 0 := by
      by_cases hlt : τ ω < t
      · exact boundedClosedExitTime_touch q t ω hqcω hlt
      · have hτEq := le_antisymm (hτr.trans hr) (le_of_not_gt hlt)
        have hrEq : r = τ ω := le_antisymm (hr.trans_eq hτEq.symm) hτr
        rw [← hrEq]
        exact hQr.le
    exact sub_nonpos.mp hQ
  have hEvent : ∀ᵐ ω ∂P,
      ω ∈ {ω | ∃ r ≤ t, ε < |U.path r ω - x.val|} →
      ω ∈ {ω | e ≤ ENNReal.ofReal (f ω)} := by
    filter_upwards [hHit] with ω hω hStop
    change ENNReal.ofReal (ε^4) ≤ ENNReal.ofReal ((U.path (τ ω) ω - x.val)^4)
    apply ENNReal.ofReal_le_ofReal
    have hh := pow_le_pow_left₀ hε.le (hω hStop) 4
    have he (v : ℝ) : |v|^4 = v^4 := by
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]
    exact hh.trans_eq (he _)
  have hfMeas : AEMeasurable (fun ω => ENNReal.ofReal (f ω)) P :=
    hf.aemeasurable.ennreal_ofReal
  refine (measure_mono_ae hEvent).trans ((meas_ge_le_lintegral_div hfMeas he0 heT).trans ?_)
  apply ENNReal.div_le_div_right
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ (fun ω => by dsimp [f]; positivity)),
    ← (ENNReal.ofReal_coe_nnreal (p := C)),← (ENNReal.ofReal_coe_nnreal (p := t)),
    ← ENNReal.ofReal_pow t.coe_nonneg,← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hMean

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

section Reversal

/-- A weighted displacement test is measurable in the starting point. -/
theorem measurable_kernel_weighted_displacement
    (K : Kernel ℝ ℝ) [IsSFiniteKernel K] (w : ℝ → ℝ≥0∞) (hw : Measurable w) (ε : ℝ) :
    Measurable (fun x => ∫⁻ y in {y | ε ≤ |y-x|}, w y ∂K x) := by
  let J : Set (ℝ × ℝ) := {p | ε ≤ |p.2-p.1|}
  have hJ : MeasurableSet J :=
    measurableSet_le measurable_const ((continuous_snd.sub continuous_fst).abs.measurable)
  let f := J.indicator (fun p : ℝ × ℝ => w p.2)
  have hf : Measurable f := (hw.comp measurable_snd).indicator hJ
  have hK : Measurable (fun x => ∫⁻ y, f (x,y) ∂K x) := hf.lintegral_kernel_prod_right'
  convert hK using 1
  funext x
  have hCut : MeasurableSet {y : ℝ | ε ≤ |y-x|} :=
    measurableSet_le measurable_const ((continuous_id.sub continuous_const).abs.measurable)
  rw [← lintegral_indicator hCut]
  rfl


/-- One symmetric displacement test under the actual reversible pair
measure can place an arbitrary nonnegative terminal weight at the
start. This is an equality of the two weighted tests before any tail
bound is used. -/
theorem lintegral_reversible_weighted_displacement
    (ν : Measure ℝ) [SFinite ν] (K : Kernel ℝ ℝ) [IsSFiniteKernel K]
    (hRev : (ν ⊗ₘ K).map Prod.swap = ν ⊗ₘ K)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) (ε : ℝ) :
    (∫⁻ x, ∫⁻ y in {y | ε ≤ |y-x|}, w y ∂K x ∂ν) =
      ∫⁻ x, w x * (K x {y | ε ≤ |y-x|}) ∂ν := by
  let J : Set (ℝ × ℝ) := {p | ε ≤ |p.2-p.1|}
  have hJ : MeasurableSet J :=
    measurableSet_le measurable_const ((continuous_snd.sub continuous_fst).abs.measurable)
  have hJx (x : ℝ) : MeasurableSet {y : ℝ | ε ≤ |y-x|} :=
    measurableSet_le measurable_const ((continuous_id.sub continuous_const).abs.measurable)
  let f := J.indicator (fun p : ℝ × ℝ => w p.2)
  have hf : Measurable f := (hw.comp measurable_snd).indicator hJ
  have hL : (∫⁻ p, f p ∂ν ⊗ₘ K) = ∫⁻ p, f (Prod.swap p) ∂ν ⊗ₘ K := by
    rw [← lintegral_map hf measurable_swap,hRev]
  change (∫⁻ p, f p ∂ν ⊗ₘ K) = ∫⁻ p, (f ∘ Prod.swap) p ∂ν ⊗ₘ K at hL
  rw [Measure.lintegral_compProd hf,Measure.lintegral_compProd (hf.comp measurable_swap)] at hL
  calc
    _ = ∫⁻ x, ∫⁻ y, f (x,y) ∂K x ∂ν := by
      apply lintegral_congr
      intro x
      rw [← lintegral_indicator (hJx x)]
      rfl
    _ = ∫⁻ x, ∫⁻ y, f (y,x) ∂K x ∂ν := hL
    _ = _ := by
      apply lintegral_congr
      intro x
      have he (y : ℝ) :
          f (y,x) = ({y : ℝ | ε ≤ |y-x|}).indicator (fun _ => w x) y := by
        have hAbs : |x-y| = |y-x| := abs_sub_comm x y
        by_cases h : ε ≤ |y-x|
        · rw [show f (y,x) = w x from indicator_of_mem (show (y,x) ∈ J by
            change ε ≤ |x-y|; rwa [hAbs]) _,indicator_of_mem (show y ∈ {y : ℝ | ε ≤ |y-x|} from h)]
        · rw [show f (y,x) = 0 from indicator_of_notMem (show (y,x) ∉ J by
            change ¬ ε ≤ |x-y|; rwa [hAbs]) _,indicator_of_notMem (show y ∉ {y : ℝ | ε ≤ |y-x|} from h)]
      simpa only [lintegral_indicator (hJx x),lintegral_const,Measure.restrict_apply_univ] using
        lintegral_congr he

/-- Quantitative terminal-weight displacement inequality for the
reversible pair measure on the physical speed reference. -/
theorem lintegral_reversible_weighted_displacement_le
    (ν : Measure ℝ) [SFinite ν] (K : Kernel ℝ ℝ) [IsSFiniteKernel K]
    (hRev : (ν ⊗ₘ K).map Prod.swap = ν ⊗ₘ K)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) (ε : ℝ) (C : ℝ≥0∞)
    (hTail : ∀ x : ℝ, K x {y | ε ≤ |y-x|} ≤ C) :
    (∫⁻ x, ∫⁻ y in {y | ε ≤ |y-x|}, w y ∂K x ∂ν) ≤ C * ∫⁻ x, w x ∂ν := by
  rw [lintegral_reversible_weighted_displacement ν K hRev w hw ε,← lintegral_const_mul _ hw]
  apply lintegral_mono fun x => ?_
  rw [mul_comm C]
  exact mul_le_mul_right (hTail x) _

/-- A reversible subprobability row contracts the integral of every
nonnegative measurable weight on its reference measure. -/
theorem lintegral_reversible_subprobability_weight_le {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [SFinite ν] (K : Kernel S S) [IsSFiniteKernel K]
    (hRev : (ν ⊗ₘ K).map Prod.swap = ν ⊗ₘ K) (hMass : ∀ x, K x univ ≤ 1)
    (w : S → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x, ∫⁻ y, w y ∂K x ∂ν) ≤ ∫⁻ x, w x ∂ν := by
  let f : S × S → ℝ≥0∞ := w ∘ Prod.snd
  have hf : Measurable f := hw.comp measurable_snd
  have hL : (∫⁻ p, f p ∂ν ⊗ₘ K) = ∫⁻ p, (f ∘ Prod.swap) p ∂ν ⊗ₘ K := by
    change (∫⁻ p, f p ∂ν ⊗ₘ K) = ∫⁻ p, f (Prod.swap p) ∂ν ⊗ₘ K
    rw [← lintegral_map hf measurable_swap,hRev]
  rw [Measure.lintegral_compProd hf,Measure.lintegral_compProd (hf.comp measurable_swap)] at hL
  change (∫⁻ x, ∫⁻ y, w y ∂K x ∂ν) = ∫⁻ x, ∫⁻ _y, w x ∂K x ∂ν at hL
  rw [hL]
  apply lintegral_mono fun x => ?_
  rw [lintegral_const]
  exact (mul_le_mul_right (hMass x) (w x)).trans_eq (mul_one _)

end Reversal

section Mixed

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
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

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1

include G hWall hlu in
/-- The fourth displacement moment of the actual killed mixed scalar
row is bounded by a fixed constant times the square of elapsed time. -/
theorem OneWallLifetimeKernelFamily.exists_mixed_fourth_displacement_bound :
    ∃ C : ℝ≥0, ∀ (t : ℝ≥0) (x : ℝ),
      (∫⁻ y, ENNReal.ofReal ((y-x)^4) ∂κ t x) ≤ (C : ℝ≥0∞) * (t : ℝ≥0∞)^2 := by
  obtain ⟨C,hC⟩ := G.exists_reflected_fourth_displacement_bound hlu (fun N _ => hNull N)
  refine ⟨C,?_⟩
  intro t x
  by_cases hx : x ∈ insert wall (Ioo l u)
  · have hxC : x ∈ Icc l u := by
      rcases hx with rfl | h
      · rw [hWall]
        cases isLower
        · exact ⟨hlu.le,le_rfl⟩
        · exact ⟨le_rfl,hlu.le⟩
      · exact Ioo_subset_Icc_self h
    let xc : Icc l u := ⟨x,hxC⟩
    let Y := (G.reflected xc).path
    let K := G.ambientReflectedTimeKernel hlu hNull L hb
    have hK : K t x = P.map (Y t) := by
      change (G.reflectedTimeLaw hlu t (projIcc l u hlu.le x)).map Subtype.val = _
      rw [projIcc_of_mem hlu.le hxC,G.map_reflectedTimeLaw_coe]
    have hκ := F.mixed_realTimeKernel_le_ambientReflectedTimeKernel G hWall hlu hNull R D L hb hρ hnoise t x
    apply (lintegral_mono' hκ (le_refl (fun y => ENNReal.ofReal ((y-x)^4)))).trans
    rw [show G.ambientReflectedTimeKernel hlu hNull L hb t x = P.map (Y t) from hK]
    have hY : Measurable (Y t) := (((G.reflected xc).path_adapted t).mono (ℱ.le t)).measurable
    have hf : Continuous (fun y : ℝ => (y-x)^4) := (continuous_id.sub continuous_const).pow 4
    rw [lintegral_map hf.measurable.ennreal_ofReal hY]
    have hAl : l-1 < l := by linarith
    have huC : u < u+1 := by linarith
    have hRange := (G.reflected xc).path_regular A.regular (mem_univ _) hAl hlu huC (subset_univ _)
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc l u) hf.continuousOn
    have hInt : Integrable (fun ω => (Y t ω-x)^4) P :=
      Integrable.of_bound (hf.measurable.comp hY).aestronglyMeasurable M
        (hRange.mono (fun ω h => hM _ (h.2 t)))
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun ω => by positivity)),
      ← (ENNReal.ofReal_coe_nnreal (p := C)),← (ENNReal.ofReal_coe_nnreal (p := t)),
      ← ENNReal.ofReal_pow t.coe_nonneg,← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hC xc t)
  · change (∫⁻ y, ENNReal.ofReal ((y-x)^4) ∂F.realStartKernel hNull R D L hb hρ hnoise (x,t)) ≤ _
    rw [F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (x,t) hx,lintegral_zero_measure]
    exact zero_le

include G hWall hlu in
/-- A uniform killed-row displacement tail, for both physical
orientations and also for a start at the reflecting endpoint. -/
theorem OneWallLifetimeKernelFamily.exists_mixed_displacement_tail :
    ∃ C : ℝ≥0, ∀ (t : ℝ≥0) (x ε : ℝ), 0 < ε →
      κ t x {y | ε ≤ |y-x|} ≤ (C : ℝ≥0∞) * (t : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4) := by
  obtain ⟨C,hC⟩ := F.exists_mixed_fourth_displacement_bound G hWall hlu hNull R D L hb hρ hnoise
  refine ⟨C,?_⟩
  intro t x ε hε
  let f (y : ℝ) := ENNReal.ofReal ((y-x)^4)
  let e := ENNReal.ofReal (ε^4)
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hε _)).ne'
  have heT : e ≠ ∞ := ENNReal.ofReal_ne_top
  have hf : Measurable f :=
    ((continuous_id.sub continuous_const).pow (n := 4)).measurable.ennreal_ofReal
  have hSub : {y : ℝ | ε ≤ |y-x|} ⊆ {y : ℝ | e ≤ f y} := by
    intro y hy
    change ENNReal.ofReal (ε^4) ≤ ENNReal.ofReal ((y-x)^4)
    apply ENNReal.ofReal_le_ofReal
    have hh := pow_le_pow_left₀ hε.le (show ε ≤ |y-x| from hy) 4
    have he : |y-x|^4 = (y-x)^4 := by
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]
    exact hh.trans_eq he
  exact (measure_mono hSub).trans
    ((meas_ge_le_lintegral_div hf.aemeasurable he0 heT).trans (ENNReal.div_le_div_right (hC t x) _))

include G hWall hlu hNull in
/-- The literal surviving path of the mixed process has the same
uniform anchored oscillation bound. Killing uses the actual lifetime,
with no additional continuation or event at the absorbing endpoint. -/
theorem OneWallLifetimeKernelFamily.exists_mixed_alive_oscillation_bound :
    ∃ C : ℝ≥0, ∀ (x : ↑(insert wall (Ioo l u))) (t : ℝ≥0) (ε : ℝ), 0 < ε →
      let U := F.actual x
      P {ω | (t : WithTop ℝ≥0) < U.lifetime ω ∧ ∃ r ≤ t, ε < |U.path r ω - x.val|} ≤
        (C : ℝ≥0∞) * (t : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4) := by
  obtain ⟨C,hC⟩ := G.exists_reflected_oscillation_bound hlu (fun N _ => hNull N)
  refine ⟨C,?_⟩
  intro x t ε hε U
  have hxC : x.val ∈ Icc l u := by
    rcases x.property with h | h
    · rw [Set.mem_singleton_iff.mp h,hWall]
      cases isLower
      · exact ⟨hlu.le,le_rfl⟩
      · exact ⟨le_rfl,hlu.le⟩
    · exact Ioo_subset_Icc_self h
  let xc : Icc l u := ⟨x.val,hxC⟩
  apply (measure_mono_ae (t := {ω | ∃ r ≤ t, ε < |(G.reflected xc).path r ω - x.val|}) ?_).trans
    (hC xc t ε hε)
  filter_upwards [U.ae_lifetime_and_absorbedPath_eq_finiteMixed A (G.reflected xc) hWall hlu
    (fun N _ => hNull N)] with ω hEq hω
  obtain ⟨hAlive,r,hr,hExit⟩ := hω
  refine ⟨r,hr,?_⟩
  rwa [← hEq.2.1 r ((WithTop.coe_le_coe.mpr hr).trans_lt hAlive)]

include hNull R D L hb hρ hnoise in
/-- The literal two-time marginal under survival to its last time. It is
the composition product of the earlier killed row and the original
killed mixed transition over the elapsed increment. -/
theorem OneWallLifetimeKernelFamily.mixed_killed_joint_twoTime
    (x : ↑(insert wall (Ioo l u))) (s t : ℝ≥0) :
    let U := F.actual x
    (P.restrict {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < U.lifetime ω}).map
      (fun ω => (U.path s ω,U.path (s+t) ω)) = F.law x s ⊗ₘ κ t := by
  intro U
  let A (r : ℝ≥0) := {ω | (r : WithTop ℝ≥0) < U.lifetime ω}
  let : IsFiniteMeasure (F.law x s) :=
    Measure.isFiniteMeasure_map (P.restrict (A s)) (U.path s)
  have hPath (r : ℝ≥0) : Measurable (U.path r) := ((U.path_adapted r).mono (ℱ.le r)).measurable
  let Z := fun ω => (U.path s ω,U.path (s+t) ω)
  have hZ : Measurable Z := (hPath s).prodMk (hPath (s+t))
  let μ := (P.restrict (A (s+t))).map Z
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  change μ = _
  apply Measure.ext_prod
  intro S T hS hT
  let B := U.path s ⁻¹' S
  have hBa : MeasurableSet[ℱ s] B := (U.path_adapted s).measurable hS
  have hBm : MeasurableSet B := hPath s hS
  have hR := F.restart_of_finite_stoppingTime hNull R D L hb hρ hnoise x
    (r := fun _ => s) (isStoppingTime_const ℱ s) t
    (A := B) (by
      change MeasurableSet[(isStoppingTime_const ℱ s).measurableSpace] B
      rw [IsStoppingTime.measurableSpace_const]
      exact hBa)
  change (P.restrict (B ∩ A (s+t))).map (U.path (s+t)) =
    ((P.restrict (B ∩ A s)).map (U.path s)).bind (κ t) at hR
  have hEarlier : (P.restrict (B ∩ A s)).map (U.path s) = (F.law x s).restrict S := by
    change (P.restrict (B ∩ A s)).map (U.path s) = ((P.restrict (A s)).map (U.path s)).restrict S
    rw [Measure.restrict_map (hPath s) hS,Measure.restrict_restrict hBm]
  rw [hEarlier] at hR
  calc
    _ = ((P.restrict (B ∩ A (s+t))).map (U.path (s+t))) T := by
      change ((P.restrict (A (s+t))).map Z) (S ×ˢ T) = _
      rw [Measure.map_apply hZ (hS.prod hT),Measure.map_apply (hPath _) hT,
        Measure.restrict_apply (hZ (hS.prod hT)),Measure.restrict_apply (hPath _ hT)]
      apply congrArg P
      ext ω
      simp only [Z,B,mem_inter_iff,mem_preimage,mem_prod]
      tauto
    _ = (((F.law x s).restrict S).bind (κ t)) T := by rw [hR]
    _ = _ := by rw [Measure.bind_apply hT (κ t).aemeasurable,Measure.compProd_apply_prod hS hT]

include hNull R D L hb hρ hnoise in
/-- The exact nonnegative terminal-weight test on an arbitrary earlier
displacement and a later surviving observation. The middle event is
evaluated on the actual path, and survival is imposed at the last time. -/
theorem OneWallLifetimeKernelFamily.mixed_killed_weighted_increment_eq
    (x : ↑(insert wall (Ioo l u))) (s t r : ℝ≥0) (ε : ℝ)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    let U := F.actual x
    (∫⁻ ω in {ω | ε ≤ |U.path (s+t) ω-U.path s ω| ∧
      ((s+t+r : ℝ≥0) : WithTop ℝ≥0) < U.lifetime ω}, w (U.path (s+t+r) ω) ∂P) =
        ∫⁻ u₀, ∫⁻ u₁ in {u₁ | ε ≤ |u₁-u₀|}, (∫⁻ z, w z ∂κ r u₁) ∂κ t u₀ ∂F.law x s := by
  intro U
  let A (v : ℝ≥0) := {ω | (v : WithTop ℝ≥0) < U.lifetime ω}
  let : IsFiniteMeasure (F.law x s) :=
    Measure.isFiniteMeasure_map (P.restrict (A s)) (U.path s)
  let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2-p.1|}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const ((continuous_snd.sub continuous_fst).abs.measurable)
  let X := U.path s
  let Y := U.path (s+t)
  let Z := fun ω => (X ω,Y ω)
  have hZa : Measurable[ℱ (s+t)] Z :=
    ((U.path_adapted s).mono (ℱ.mono le_self_add)).measurable.prodMk (U.path_adapted (s+t)).measurable
  have hZ : Measurable Z := hZa.mono (ℱ.le _) le_rfl
  have hY : Measurable Y := measurable_snd.comp hZ
  have hLast : Measurable (U.path (s+t+r)) :=
    ((U.path_adapted (s+t+r)).mono (ℱ.le _)).measurable
  let B := Z ⁻¹' S
  have hBa : MeasurableSet[ℱ (s+t)] B := hZa hS
  have hBm : MeasurableSet B := hZ hS
  have hR := F.restart_of_finite_stoppingTime hNull R D L hb hρ hnoise x
    (r := fun _ => s+t) (isStoppingTime_const ℱ (s+t)) r (A := B)
    (by
      change MeasurableSet[(isStoppingTime_const ℱ (s+t)).measurableSpace] B
      rw [IsStoppingTime.measurableSpace_const]
      exact hBa)
  change (P.restrict (B ∩ A (s+t+r))).map (U.path (s+t+r)) =
    ((P.restrict (B ∩ A (s+t))).map Y).bind (κ r) at hR
  let v (y : ℝ) := ∫⁻ z, w z ∂κ r y
  have hv : Measurable v := hw.lintegral_kernel
  let f := S.indicator (fun p : ℝ × ℝ => v p.2)
  have hf : Measurable f := (hv.comp measurable_snd).indicator hS
  calc
    _ = ∫⁻ z, w z ∂((P.restrict (B ∩ A (s+t+r))).map (U.path (s+t+r))) :=
      (lintegral_map hw hLast).symm
    _ = ∫⁻ y, v y ∂((P.restrict (B ∩ A (s+t))).map Y) := by
      rw [hR,Measure.lintegral_bind (κ r).aemeasurable hw.aemeasurable]
    _ = ∫⁻ ω, f (Z ω) ∂P.restrict (A (s+t)) := by
      rw [lintegral_map hv hY]
      have heq : f ∘ Z = B.indicator (fun ω => v (Y ω)) := by
        ext ω
        change S.indicator (fun p : ℝ × ℝ => v p.2) (Z ω) =
          B.indicator (fun y => v (Y y)) ω
        by_cases hω : ω ∈ B
        · rw [indicator_of_mem (show Z ω ∈ S from hω),indicator_of_mem hω]
        · rw [indicator_of_notMem (show Z ω ∉ S from hω),indicator_of_notMem hω]
      change (∫⁻ ω in B ∩ A (s+t), v (Y ω) ∂P) =
        ∫⁻ ω, (f ∘ Z) ω ∂P.restrict (A (s+t))
      rw [heq,lintegral_indicator hBm,Measure.restrict_restrict hBm]
    _ = ∫⁻ p, f p ∂F.law x s ⊗ₘ κ t := by
      rw [← lintegral_map hf hZ]
      exact congrArg (fun μ : Measure (ℝ × ℝ) => ∫⁻ p, f p ∂μ)
        (F.mixed_killed_joint_twoTime hNull R D L hb hρ hnoise x s t)
    _ = _ := by
      rw [Measure.lintegral_compProd hf]
      apply lintegral_congr
      intro y
      have hSet : MeasurableSet {z : ℝ | ε ≤ |z-y|} :=
        measurableSet_le measurable_const ((continuous_id.sub continuous_const).abs.measurable)
      rw [← lintegral_indicator hSet]
      rfl

include G hWall hlu in
/-- A single displacement on the actual mixed killed path, under the
physical speed reference and a terminal weight that is merely measurable.
A terminal weight propagated through any further killed time is included
with the same bound. -/
theorem OneWallLifetimeKernelFamily.exists_mixed_weighted_displacement_tail :
    ∃ C : ℝ≥0, ∀ (t r : ℝ≥0) (ε : ℝ), 0 < ε →
      ∀ (w : ℝ → ℝ≥0∞), Measurable w →
      (∫⁻ x, ∫⁻ y in {y | ε ≤ |y-x|}, (∫⁻ z, w z ∂κ r y) ∂κ t x ∂ν) ≤
        ((C : ℝ≥0∞) * (t : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4)) * ∫⁻ x, w x ∂ν := by
  let : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  obtain ⟨C,hC⟩ := F.exists_mixed_displacement_tail G hWall hlu hNull R D L hb hρ hnoise
  refine ⟨C,?_⟩
  intro t r ε hε w hw
  have hc : (l+u)/2 ∈ Ioo l u := ⟨by linarith,by linarith⟩
  have hRev (d : ℝ≥0) : (ν ⊗ₘ κ d).map Prod.swap = ν ⊗ₘ κ d :=
    F.speedPairMeasure_swap hNull R D L hb hρ hnoise hc one_pos d
  have hMass (x : ℝ) : κ r x univ ≤ 1 :=
    F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,r)
  have hWeight : Measurable (fun y => ∫⁻ z, w z ∂κ r y) :=
    hw.lintegral_kernel
  have h₁ := lintegral_reversible_weighted_displacement_le ν (κ t) (hRev t)
    (fun y => ∫⁻ z, w z ∂κ r y) hWeight ε _ (fun x => hC t x ε hε)
  have h₂ := lintegral_reversible_subprobability_weight_le ν (κ r) (hRev r) hMass w hw
  exact h₁.trans (mul_le_mul_right h₂ _)

include G hWall hlu hNull R D L hb hρ hnoise in
/-- Under the original speed reference, a displacement between two
arbitrary deterministic times has the uniform fourth-moment tail. The
actual raw path survives to the later weight observation, and the
estimate is independent of both outside elapsed times. -/
theorem OneWallLifetimeKernelFamily.exists_mixed_alive_weighted_increment_bound :
    ∃ C : ℝ≥0, ∀ (s t r : ℝ≥0) (ε : ℝ), 0 < ε →
      ∀ (w : ℝ → ℝ≥0∞), Measurable w →
      (∫⁻ x, if hx : x ∈ insert wall (Ioo l u) then
        let U := F.actual ⟨x,hx⟩
        ∫⁻ ω in {ω | ε ≤ |U.path (s+t) ω-U.path s ω| ∧
          ((s+t+r : ℝ≥0) : WithTop ℝ≥0) < U.lifetime ω}, w (U.path (s+t+r) ω) ∂P
        else 0 ∂ν) ≤
        ((C : ℝ≥0∞) * (t : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4)) * ∫⁻ x, w x ∂ν := by
  let : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  obtain ⟨C,hC⟩ := F.exists_mixed_weighted_displacement_tail G hWall hlu hNull R D L hb hρ hnoise
  refine ⟨C,?_⟩
  intro s t r ε hε w hw
  let g (y : ℝ) := ∫⁻ z in {z | ε ≤ |z-y|}, (∫⁻ v, w v ∂κ r z) ∂κ t y
  have hWeight : Measurable (fun z => ∫⁻ v, w v ∂κ r z) := hw.lintegral_kernel
  have hg : Measurable g := measurable_kernel_weighted_displacement (κ t) _ hWeight ε
  have hSpeed : ∀ᵐ x ∂ν, x ∈ Ioo l u :=
    ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R)
  have hc : (l+u)/2 ∈ Ioo l u := ⟨by linarith,by linarith⟩
  have hRev : (ν ⊗ₘ κ s).map Prod.swap = ν ⊗ₘ κ s :=
    F.speedPairMeasure_swap hNull R D L hb hρ hnoise hc one_pos s
  have hMass (x : ℝ) : κ s x univ ≤ 1 :=
    F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,s)
  calc
    _ = ∫⁻ x, ∫⁻ y, g y ∂κ s x ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hSpeed] with x hx
      have hx' : x ∈ insert wall (Ioo l u) := Or.inr hx
      rw [dite_eq_left hx']
      have hRow : κ s x = F.law ⟨x,hx'⟩ s :=
        F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,s) hx'
      rw [hRow]
      exact F.mixed_killed_weighted_increment_eq hNull R D L hb hρ hnoise ⟨x,hx'⟩ s t r ε w hw
    _ ≤ ∫⁻ y, g y ∂ν := lintegral_reversible_subprobability_weight_le ν (κ s) hRev hMass g hg
    _ ≤ _ := hC t r ε hε w hw

include G hWall hlu hNull R D L hb hρ hnoise in
/-- A countable deterministic increment cover gives a terminal-weighted
bound for the actual surviving anchored path exit. Each finite-time
test is Borel as a function of the starting point by killed restart. -/
theorem OneWallLifetimeKernelFamily.exists_mixed_alive_weighted_oscillation_bound_of_cover
    {J : Type*} [Countable J] :
    ∃ C : ℝ≥0, ∀ (T : ℝ≥0) (ε : ℝ) (s t r : J → ℝ≥0) (δ : J → ℝ),
      (∀ j, 0 < δ j) → (∀ j, s j+t j+r j = T) →
      (∀ p : C(ℝ≥0,ℝ), (∃ v ≤ T, ε < |p v-p 0|) →
        ∃ j, δ j ≤ |p (s j+t j)-p (s j)|) →
      ∀ (w : ℝ → ℝ≥0∞), Measurable w →
      (∫⁻ x, if hx : x ∈ insert wall (Ioo l u) then
        let U := F.actual ⟨x,hx⟩
        ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < U.lifetime ω ∧
          ∃ v ≤ T, ε < |U.path v ω-U.path 0 ω|}, w (U.path T ω) ∂P
        else 0 ∂ν) ≤
        (∑' j, (C : ℝ≥0∞) * (t j : ℝ≥0∞)^2 / ENNReal.ofReal ((δ j)^4)) * ∫⁻ x, w x ∂ν := by
  let : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  obtain ⟨C,hC⟩ := F.exists_mixed_alive_weighted_increment_bound G hWall hlu hNull R D L hb hρ hnoise
  refine ⟨C,?_⟩
  intro T ε s t r δ hδ hT hCover w hw
  let inc (j : J) (x : ℝ) := if hx : x ∈ insert wall (Ioo l u) then
    let U := F.actual ⟨x,hx⟩
    ∫⁻ ω in {ω | δ j ≤ |U.path (s j+t j) ω-U.path (s j) ω| ∧
      ((s j+t j+r j : ℝ≥0) : WithTop ℝ≥0) < U.lifetime ω}, w (U.path (s j+t j+r j) ω) ∂P
    else 0
  have hSpeed : ∀ᵐ x ∂ν, x ∈ Ioo l u :=
    ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R)
  have hInc (j : J) : AEMeasurable (inc j) ν := by
    let v (z : ℝ) := ∫⁻ z', w z' ∂κ (r j) z
    have hv : Measurable v := hw.lintegral_kernel
    let g (y : ℝ) := ∫⁻ z in {z | δ j ≤ |z-y|}, v z ∂κ (t j) y
    have hg : Measurable g := measurable_kernel_weighted_displacement (κ (t j)) v hv (δ j)
    have hMass : Measurable (fun x => ∫⁻ y, g y ∂κ (s j) x) := hg.lintegral_kernel
    refine hMass.aemeasurable.congr ?_
    filter_upwards [hSpeed] with x hx
    have hx' : x ∈ insert wall (Ioo l u) := Or.inr hx
    change (∫⁻ y, g y ∂κ (s j) x) = inc j x
    dsimp only [inc]
    rw [dite_eq_left hx']
    have hRow : κ (s j) x = F.law ⟨x,hx'⟩ (s j) :=
      F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,s j) hx'
    rw [hRow]
    exact (F.mixed_killed_weighted_increment_eq hNull R D L hb hρ hnoise
      ⟨x,hx'⟩ (s j) (t j) (r j) (δ j) w hw).symm
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  calc
    _ ≤ ∫⁻ x, ∑' j, inc j x ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hSpeed] with x hx
      have hx' : x ∈ insert wall (Ioo l u) := Or.inr hx
      rw [dite_eq_left hx']
      let U := F.actual ⟨x,hx'⟩
      let xc : Icc l u := ⟨x,Ioo_subset_Icc_self hx⟩
      let Z := G.reflected xc
      let Q (j : J) : Set Ω := {ω | δ j ≤ |U.path (s j+t j) ω-U.path (s j) ω| ∧
        (T : WithTop ℝ≥0) < U.lifetime ω}
      have hPath := U.ae_lifetime_and_absorbedPath_eq_finiteMixed A Z hWall hlu
        (fun N _ => hNull N)
      have hReg := Z.path_regular A.regular (mem_univ _) hAl hlu huC (subset_univ _)
      have hCoverAE : {ω | (T : WithTop ℝ≥0) < U.lifetime ω ∧
          ∃ v ≤ T, ε < |U.path v ω-U.path 0 ω|} ≤ᵐ[P] ⋃ j, Q j := by
        filter_upwards [hPath,hReg] with ω hEq hR hω
        obtain ⟨hAlive,v,hv,hExit⟩ := hω
        let p : C(ℝ≥0,ℝ) := ⟨(fun q => Z.path q ω),hR.1⟩
        have hPrefix (q : ℝ≥0) (hq : q ≤ T) : p q = U.path q ω :=
          (hEq.2.1 q ((WithTop.coe_le_coe.mpr hq).trans_lt hAlive)).symm
        have hFirst : ε < |p v-p 0| := by
          rw [hPrefix v hv,hPrefix 0 bot_le]
          exact hExit
        obtain ⟨j,hj⟩ := hCover p ⟨v,hv,hFirst⟩
        have hbT : s j+t j ≤ T := (le_self_add : s j+t j ≤ s j+t j+r j).trans_eq (hT j)
        have haT : s j ≤ T := (le_self_add : s j ≤ s j+t j).trans hbT
        rw [hPrefix _ hbT,hPrefix _ haT] at hj
        exact mem_iUnion.mpr ⟨j,hj,hAlive⟩
      calc
        _ ≤ ∫⁻ ω in ⋃ j, Q j, w (U.path T ω) ∂P :=
          lintegral_mono' (Measure.restrict_mono_ae hCoverAE) le_rfl
        _ ≤ ∑' j, ∫⁻ ω in Q j, w (U.path T ω) ∂P := lintegral_iUnion_le Q _
        _ = _ := by
          apply tsum_congr
          intro j
          dsimp only [inc]
          rw [dite_eq_left hx',hT j]
    _ = ∑' j, ∫⁻ x, inc j x ∂ν := lintegral_tsum hInc
    _ ≤ ∑' j, ((C : ℝ≥0∞) * (t j : ℝ≥0∞)^2 / ENNReal.ofReal ((δ j)^4)) *
        ∫⁻ x, w x ∂ν := ENNReal.tsum_le_tsum fun j => hC (s j) (t j) (r j) (δ j) (hδ j) w hw
    _ = _ := by rw [ENNReal.tsum_mul_right]

end Mixed

end InterlacingDiffusions.Stochastic.ScalarStartLaw
