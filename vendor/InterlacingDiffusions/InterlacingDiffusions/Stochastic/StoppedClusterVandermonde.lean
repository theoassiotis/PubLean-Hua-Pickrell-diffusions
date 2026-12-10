module

public import InterlacingDiffusions.Analysis.ClusterVandermondeGenerator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularLampertiChartWeight
public import InterlacingDiffusions.Stochastic.UnitWeightedContactItoPrefix
public import InterlacingDiffusions.Stochastic.CompleteFiltrationContinuousVersion

/-! A stopped local unit-diffusion cluster preserves the ordinary
Vandermonde in expectation up to a bounded exponential cost. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

private def clusterTest {n : ℕ} (v : (Unit ⊕ Fin n) → ℝ) : ℝ :=
  vandermonde (fun i => v (.inr i))

private def clusterDiscount {n : ℕ} (D : ℝ) (v : (Unit ⊕ Fin n) → ℝ) : ℝ :=
  Real.exp (-D * v (.inl ()))

private theorem contDiff_clusterTest (n : ℕ) :
    ContDiff ℝ 2 (clusterTest : ((Unit ⊕ Fin n) → ℝ) → ℝ) :=
  ((contDiff_clusterVandermonde n).of_le (by simp)).comp
    (contDiff_pi.mpr fun i : Fin n => contDiff_apply ℝ (fun _ : Unit ⊕ Fin n => ℝ) (Sum.inr i))

private theorem contDiff_clusterDiscount (n : ℕ) (D : ℝ) :
    ContDiff ℝ 2 (clusterDiscount (n := n) D) :=
  ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Unit ⊕ Fin n => ℝ) (Sum.inl ()))).exp)

private theorem clusterDiscount_space_partial {n : ℕ}
    (D : ℝ) (v : (Unit ⊕ Fin n) → ℝ) (i : Fin n) :
    vectorPartial (clusterDiscount D) (.inr i) v = 0 := by
  have he : (fun t => clusterDiscount D (Function.update v (.inr i) t)) = fun _ => clusterDiscount D v := by
    funext t
    simp [clusterDiscount]
  rw [vectorPartial_eq_deriv_update _ ((contDiff_clusterDiscount n D).differentiable (by norm_num)),he,deriv_const]

private theorem clusterDiscount_generator {n : ℕ} (β : Fin n → ℝ)
    (D : ℝ) (v : (Unit ⊕ Fin n) → ℝ) :
    unitItoGenerator β (clusterDiscount D) v = -D * clusterDiscount D v := by
  have hTime : vectorPartial (clusterDiscount D) (.inl ()) v = -D * clusterDiscount D v := by
    have he : (fun t => clusterDiscount D (Function.update v (.inl ()) t)) =
        fun t => Real.exp (-D*t) := by funext t; simp [clusterDiscount]
    rw [vectorPartial_eq_deriv_update _ ((contDiff_clusterDiscount n D).differentiable (by norm_num)),he]
    exact (((hasDerivAt_id (v (.inl ()))).const_mul (-D)).exp).deriv.trans (by simp [clusterDiscount,mul_comm])
  have hSecond (i : Fin n) :
      vectorSecondPartial (clusterDiscount D) (.inr i) (.inr i) v = 0 := by
    have he : (fun t => clusterDiscount D (Function.update v (.inr i) t)) =
        fun _ => clusterDiscount D v := by funext t; simp [clusterDiscount]
    rw [vectorSecondPartial_diag_eq_deriv_deriv_update _ (contDiff_clusterDiscount n D),he]
    simp
  simp only [unitItoGenerator,hTime,clusterDiscount_space_partial,hSecond,mul_zero,add_zero,
    Finset.sum_const_zero]

private theorem clusterTest_generator {n : ℕ} (β : Fin n → ℝ)
    (v : (Unit ⊕ Fin n) → ℝ) :
    unitItoGenerator β clusterTest v =
      ∑ i, β i * vectorPartial vandermonde i (fun j => v (.inr j)) := by
  let z (j : Fin n) := v (.inr j)
  have hTime : vectorPartial clusterTest (.inl ()) v = 0 := by
    have he : (fun t => clusterTest (Function.update v (.inl ()) t)) = fun _ => clusterTest v := by
      funext t
      unfold clusterTest
      congr 1
    rw [vectorPartial_eq_deriv_update _ ((contDiff_clusterTest n).differentiable (by norm_num)),he,deriv_const]
  have hUpdate (i : Fin n) : (fun t => clusterTest (Function.update v (.inr i) t)) =
      fun t => vandermonde (Function.update z i t) := by
    funext t
    unfold clusterTest
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [z,Function.update_of_ne hj]
  have hFirst (i : Fin n) :
      vectorPartial clusterTest (.inr i) v = vectorPartial vandermonde i z := by
    rw [vectorPartial_eq_deriv_update _ ((contDiff_clusterTest n).differentiable (by norm_num)),
      vectorPartial_eq_deriv_update _ ((contDiff_clusterVandermonde n).differentiable (by simp)),hUpdate]
  have hSecond (i : Fin n) :
      vectorSecondPartial clusterTest (.inr i) (.inr i) v = vectorSecondPartial vandermonde i i z := by
    rw [vectorSecondPartial_diag_eq_deriv_deriv_update _ (contDiff_clusterTest n),
      vectorSecondPartial_diag_eq_deriv_deriv_update _ ((contDiff_clusterVandermonde n).of_le (by simp)),hUpdate]
  simp only [unitItoGenerator,hTime,hFirst,hSecond,zero_add,Finset.sum_add_distrib,← Finset.mul_sum,
    clusterVandermonde_laplacian,mul_zero,add_zero,z]

/-- The Vandermonde moment on the event that the compact cluster survives
through the full horizon. A weak ordering is sufficient at the stopped
endpoint, including collision. The original independent unit Brownian
equations and the pairwise drift estimate are used only up to the stop. -/
theorem lintegral_vandermonde_le_exp_of_unit_prefix
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (T : ℝ≥0) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) (hρT : ∀ ω, ρ ω ≤ T)
    (X β : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hβI : ∀ i, ∀ᵐ ω ∂P,
      IntegrableOn (fun r : ℝ => β r.toNNReal ω i) (Ioc 0 (ρ ω : ℝ)) volume)
    (hXI : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, X t ω i-X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) = B i t ω-B i 0 ω)
    (L U : ℝ) (hBox : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, X t ω i ∈ Icc L U)
    (hSorted : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, Monotone (X t ω))
    (C : ℝ≥0)
    (hPair : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i j, i < j →
      β t ω j-β t ω i ≤ (C : ℝ)*(X t ω j-X t ω i))
    (x : Fin n → ℝ) (hStart : ∀ᵐ ω ∂P, X 0 ω = x) :
    (∫⁻ ω, ({ω | ρ ω = T} : Set Ω).indicator (fun ω => ENNReal.ofReal (vandermonde (X T ω))) ω ∂P)
      ≤ ENNReal.ofReal (Real.exp ((clusterPairCount n : ℝ)*C*(T : ℝ))) *
        ENNReal.ofReal (vandermonde x) := by
  let D : ℝ := (clusterPairCount n : ℝ)*C
  let F : ((Unit ⊕ Fin n) → ℝ) → ℝ := clusterTest
  let W : ((Unit ⊕ Fin n) → ℝ) → ℝ := clusterDiscount D
  have hF := contDiff_clusterTest n
  have hW := contDiff_clusterDiscount n D
  obtain ⟨M,hM⟩ := exists_unitTimeSpace_partial_bound_on_box (fun v => W v*F v) (hW.mul hF) T L U
  have hBound : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      ‖vectorPartial (fun v => W v*F v) (.inr i) (timeSpaceState X t ω)‖ ≤ (M : ℝ) := by
    filter_upwards [hBox] with ω hw t ht
    apply hM
    · exact ⟨t.coe_nonneg,by exact_mod_cast ht.trans (hρT ω)⟩
    · exact hw t ht
  have hXstop := stronglyAdapted_min_stop_of_ae_continuous hNull hXa hXc 0 ρ hρ
  have hBstop (i : Fin n) :=
    stronglyAdapted_min_stop_of_ae_continuous hNull (hBa i) (hB i).cont 0 ρ hρ
  let zeroPush (_ : Fin n) (_ : Ω) : StieltjesFunction ℝ≥0 := 0
  have hPushC (i : Fin n) : ∀ᵐ ω ∂P, Continuous (stoppedStieltjes (zeroPush i ω) (ρ ω)) :=
    Eventually.of_forall fun ω => continuous_stoppedStieltjes _ (by
      change Continuous (fun t : ℝ≥0 => (0 : StieltjesFunction ℝ≥0) t)
      simp only [StieltjesFunction.zero_apply,continuous_const]) _
  have hPush0 (i : Fin n) : ∀ᵐ ω ∂P, zeroPush i ω 0 = 0 := by simp [zeroPush]
  have hPushA (i : Fin n) : StronglyAdapted ℱ
      (fun t ω => zeroPush i ω (min t (ρ ω))-zeroPush i ω (min t (ρ ω))) := by
    intro t
    simp only [sub_self,stronglyMeasurable_const]
  have hNC : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial W (.inr i) (timeSpaceState X t ω))
        =ᵐ[(zeroPush i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) ∧
      (fun t => vectorPartial W (.inr i) (timeSpaceState X t ω))
        =ᵐ[(zeroPush i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) := by
    exact Eventually.of_forall fun ω i => by
      simp only [zeroPush,StieltjesFunction.measure_zero,Measure.restrict_zero,
        ae_zero,Filter.EventuallyEq,Filter.eventually_bot,and_self]
  obtain ⟨N,hNI,hN0,hIto⟩ := unitBrownian_weighted_contact_ito_on_prefix
    B hB hBa hind hcross hjoint ρ hρ T hρT X β hXstop
    (hXc.mono fun ω h => h.comp (continuous_id.min continuous_const))
    hBstop hβI zeroPush zeroPush hPushC hPushC hPush0 hPush0 hPushA
    (hXI.mono fun ω h t ht i => by simpa [zeroPush] using h t ht i) F W hF hW M hBound hNC
  let stopped (ω : Ω) := W (timeSpaceState X (ρ ω) ω)*F (timeSpaceState X (ρ ω) ω)
  have hGen : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      W (timeSpaceState X t ω) * unitItoGenerator (β t ω) F (timeSpaceState X t ω) +
      F (timeSpaceState X t ω) * unitItoGenerator (β t ω) W (timeSpaceState X t ω) +
      ∑ i, vectorPartial W (.inr i) (timeSpaceState X t ω) *
        vectorPartial F (.inr i) (timeSpaceState X t ω) ≤ 0 := by
    filter_upwards [hSorted,hPair] with ω ho hd t ht
    have hDr := clusterVandermonde_drift_le (X t ω) (β t ω) (C : ℝ) (ho t ht) (hd t ht)
    have hLe := mul_le_mul_of_nonneg_left hDr
      (show 0 ≤ W (timeSpaceState X t ω) from (Real.exp_pos _).le)
    simp only [F,W,clusterTest_generator,clusterDiscount_generator,
      clusterDiscount_space_partial,zero_mul,Finset.sum_const_zero,add_zero,timeSpaceState_space]
    change W (timeSpaceState X t ω) * _ + vandermonde (X t ω) *
      (-D * W (timeSpaceState X t ω)) ≤ 0
    dsimp only [D]
    nlinarith only [hLe]
  have hEnd : ∀ᵐ ω ∂P, stopped ω ≤ vandermonde x + N ω := by
    filter_upwards [hIto,hStart,hGen] with ω he hx hg
    have h0 : W (timeSpaceState X 0 ω)*F (timeSpaceState X 0 ω) = vandermonde x := by
      simp [W,F,clusterDiscount,clusterTest,hx]
    have hPush (i : Fin n) : signedStieltjesIntegral (zeroPush i) (zeroPush i)
        (fun t q => W (timeSpaceState X t q)*vectorPartial F (.inr i) (timeSpaceState X t q)) (ρ ω) ω = 0 := by
      simp [signedStieltjesIntegral]
    dsimp only at he
    rw [h0] at he
    simp only [hPush,Finset.sum_const_zero,add_zero] at he
    have hIntegral : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        W (timeSpaceState X r.toNNReal ω)*unitItoGenerator (β r.toNNReal ω) F (timeSpaceState X r.toNNReal ω) +
        F (timeSpaceState X r.toNNReal ω)*unitItoGenerator (β r.toNNReal ω) W (timeSpaceState X r.toNNReal ω) +
        ∑ i, vectorPartial W (.inr i) (timeSpaceState X r.toNNReal ω) *
          vectorPartial F (.inr i) (timeSpaceState X r.toNNReal ω)) ≤ 0 :=
      setIntegral_nonpos measurableSet_Ioc fun r hr => hg _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    change stopped ω ≤ _
    linarith only [show stopped ω - vandermonde x = _ from he,hIntegral]
  have hNonneg : ∀ᵐ ω ∂P, 0 ≤ stopped ω := by
    filter_upwards [hSorted] with ω ho
    exact mul_nonneg (Real.exp_pos _).le (vandermonde_nonneg (ho _ le_rfl))
  have hρm : Measurable ρ := by
    simpa only [WithTop.untopD_coe] using hρ.measurable'.untopD (0 : ℝ≥0)
  have hStopM : Measurable (fun ω => X (ρ ω) ω) := by
    have h := (hXstop T).measurable.mono (ℱ.le T) le_rfl
    have he : (fun ω => X (ρ ω) ω) = fun ω => X (min T (ρ ω)) ω :=
      funext fun ω => by rw [min_eq_right (hρT ω)]
    rw [he]
    exact h
  have hm : Measurable stopped := by
    change Measurable (fun ω => Real.exp (-D*(ρ ω : ℝ))*vandermonde (X (ρ ω) ω))
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul (NNReal.continuous_coe.measurable.comp hρm))).mul
      ((contDiff_clusterVandermonde n).continuous.measurable.comp hStopM)
  have hInt : Integrable stopped P := by
    obtain ⟨K,hK⟩ := (isCompact_Icc (a := (fun _ : Fin n => L)) (b := fun _ => U)).exists_bound_of_continuousOn
      (contDiff_clusterVandermonde n).continuous.continuousOn
    apply Integrable.of_bound hm.aestronglyMeasurable K
    filter_upwards [hBox] with ω hv
    have hc : X (ρ ω) ω ∈ Icc (fun _ : Fin n => L) (fun _ => U) :=
      ⟨fun i => (hv _ le_rfl i).1,fun i => (hv _ le_rfl i).2⟩
    have hex : Real.exp (-D*(ρ ω : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (ρ ω).coe_nonneg)
    change ‖Real.exp (-D*(ρ ω : ℝ))*vandermonde (X (ρ ω) ω)‖ ≤ K
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ((mul_le_mul_of_nonneg_right hex (norm_nonneg _)).trans_eq (one_mul _)).trans (hK _ hc)
  have hMean : (∫ ω, stopped ω ∂P) ≤ vandermonde x := by
    calc
      _ ≤ ∫ ω, vandermonde x + N ω ∂P := integral_mono_ae hInt ((integrable_const (vandermonde x)).add hNI) hEnd
      _ = vandermonde x := by rw [integral_add (integrable_const (vandermonde x)) hNI,hN0]; simp
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (D*(T : ℝ))*stopped ω) ∂P := by
      apply lintegral_mono
      intro ω
      by_cases he : ρ ω = T
      · rw [indicator_of_mem (show ω ∈ _ from he)]
        apply le_of_eq
        congr 1
        change _ = Real.exp (D*(T : ℝ)) *
          (Real.exp (-D*(ρ ω : ℝ))*vandermonde (X (ρ ω) ω))
        rw [he,← mul_assoc,← Real.exp_add]
        have hz : D*(T : ℝ) + -D*(T : ℝ) = 0 := by ring
        rw [hz,Real.exp_zero,one_mul]
      · rw [indicator_of_notMem (show ω ∉ _ from he)]
        exact bot_le
    _ = ENNReal.ofReal (Real.exp (D*(T : ℝ))) * ENNReal.ofReal (∫ ω, stopped ω ∂P) := by
      simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_const_mul _ hm.ennreal_ofReal,← ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
    _ ≤ _ := by gcongr

end InterlacingDiffusions.Stochastic
