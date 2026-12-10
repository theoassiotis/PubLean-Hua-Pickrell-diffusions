module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerUpperLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerOpenComparison

/-! The reverse Euler estimate on genuine open path-survival charts. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem lintegral_euler_damped_minimum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (Y : ℝ≥0 → Ω → Fin r → ℝ) (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hEq : ∀ᵐ ω ∂P, Y 0 ω = x ∧ ∀ i s t, s ≤ t → t ≤ T →
      Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i))
    {g : (Fin r → ℝ) → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {ψ : ℝ → ℝ≥0∞} (hψ : Continuous ψ) (hψ1 : ∀ a, ψ a ≤ 1)
    {H : (Fin r → ℝ) → ℝ≥0∞} (hH : Continuous H) {C : ℝ≥0} (hHC : ∀ a, H a ≤ (C : ℝ≥0∞)) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
    (∫⁻ ω, (∏ i, eulerEndpointDamping L M T (x i) (Y T ω i)) *
        (ψ (uniformEulerPathMinimum g T (fun t => Y t ω)) * H (Y T ω)) ∂P) ≤
      ∫⁻ ω, ψ (uniformEulerPathMinimum g T (fun t => Z t ω)) * H (Z T ω) ∂P := by
  let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
  let G (n : ℕ) := uniformEulerMinimumTest (n := n) x g ψ H
  have hG (n : ℕ) : Measurable (G n) := measurable_uniformEulerMinimumTest x hg.continuous hψ.measurable hH.measurable
  have hBound (n : ℕ) (z : Fin r → Fin (n+1) → ℝ) : G n z ≤ (C : ℝ≥0∞) :=
    (mul_le_mul' (hψ1 _) (hHC _)).trans_eq (one_mul _)
  have hClose : ∀ᵐ ω ∂P, ∀ i ε, 0 < ε → ∀ᶠ n in atTop, ∀ k : Fin (n+2),
      |uniformEulerState β (x i) (fun t => B i t ω) T n k - Y (uniformEulerTimes T n k) ω i| ≤ ε := by
    filter_upwards [hY,hEq] with ω hω he i ε hε
    exact uniformEulerState_eventually_close hβ (x i) ((continuous_apply i).comp hω)
      (congrFun he.1 i) T (he.2 i) ε hε
  apply lintegral_uniformEuler_rank_damped_limit hB ℱ hBa hind hInd hβ hM x hT G hG C hBound
  · filter_upwards [hClose] with ω h i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h i (ε/2) (by linarith)] with n hn
    rw [Real.dist_eq]
    have he := hn (Fin.last (n+1))
    rw [uniformEulerTimes,Fin.val_last,uniformItoTime_last] at he
    exact he.trans_lt (by linarith)
  · filter_upwards [hY,hClose] with ω hω hω'
    apply tendsto_uniformEulerMinimumTest x hg hψ hψ1 hH hHC hω
    intro ε hε
    filter_upwards [eventually_all.mpr (fun i => hω' i ε hε)] with n hn k
    apply (dist_pi_le_iff hε.le).2
    intro i
    rw [show uniformEulerObservedState x (fun j => uniformBrownianEulerTail β (B j) (x j) T n ω) k i =
      uniformEulerState β (x i) (fun t => B i t ω) T n k from rfl,Real.dist_eq]
    exact hn i k
  · filter_upwards [ae_all_iff.mpr (fun i => (hB i).cont)] with ω hω
    have hc : Continuous (fun t => Z t ω) := continuous_pi (fun i =>
      (continuous_const.add (hω i)).sub continuous_const)
    apply tendsto_uniformEulerMinimumTest x hg hψ hψ1 hH hHC hc
    intro ε hε
    filter_upwards with n k
    apply (dist_pi_le_iff hε.le).2
    intro i
    have hi := uniformEulerState_zero (x i) (fun t => B i t ω) T n k
    rw [show uniformEulerObservedState x (fun i => uniformBrownianEulerTail (fun _ => 0) (B i) (x i) T n ω) k i =
      uniformEulerState (fun _ => 0) (x i) (fun t => B i t ω) T n k from rfl,hi]
    simpa only [Z,dist_self] using hε.le

private theorem tendsto_dampedSensorCutoff (s : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (min 1 ((n : ℝ)*s))) atTop
      (𝓝 (if 0 < s then (1 : ℝ≥0∞) else 0)) := by
  by_cases hs : 0 < s
  · rw [ite_eq_left hs]
    obtain ⟨N,hN⟩ := exists_nat_ge (1/s)
    have hNs : 1 ≤ (N : ℝ)*s := (div_le_iff₀ hs).mp hN
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hMul := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ n by exact_mod_cast hn) hs.le
    simp only [min_eq_left (hNs.trans hMul),ENNReal.ofReal_one]
  · rw [ite_eq_right hs]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (ENNReal.ofReal_eq_zero.mpr ((min_le_right _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hs)))).symm

/-- On the literal open survival event, the damped law of the additive
coordinate system is dominated by the undamped Brownian reference. -/
theorem lintegral_brownianEuler_open_survival_damped_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (Y : ℝ≥0 → Ω → Fin r → ℝ) (hYM : ∀ t, AEMeasurable (Y t) P)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hEq : ∀ᵐ ω ∂P, Y 0 ω = x ∧ ∀ i s t, s ≤ t → t ≤ T →
      Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i))
    {U : Set (Fin r → ℝ)} (hU : IsOpen U)
    {H : (Fin r → ℝ) → ℝ≥0∞} (hH : Continuous H) {C : ℝ≥0} (hHC : ∀ a, H a ≤ (C : ℝ≥0∞)) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
    (∫⁻ ω, (∏ i, eulerEndpointDamping L M T (x i) (Y T ω i)) *
        ({ω | ∀ t ≤ T, Y t ω ∈ U}.indicator (fun ω => H (Y T ω))) ω ∂P) ≤
      ∫⁻ ω, ({ω | ∀ t ≤ T, Z t ω ∈ U}.indicator (fun ω => H (Z T ω))) ω ∂P := by
  classical
  let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
  let W (ω : Ω) := ∏ i, eulerEndpointDamping L M T (x i) (Y T ω i)
  obtain ⟨g,hg,hgU⟩ := exists_lipschitz_positive_iff_mem_open hU
  let ψ (n : ℕ) (s : ℝ) := ENNReal.ofReal (min 1 ((n : ℝ)*s))
  have hψ (n : ℕ) : Continuous (ψ n) := ENNReal.continuous_ofReal.comp
    (continuous_const.min (continuous_const.mul continuous_id))
  have hψ1 (n : ℕ) (s : ℝ) : ψ n s ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hBm (j : Fin r) (t : ℝ≥0) : Measurable (B j t) := ((hBa j t).mono (ℱ.le t)).measurable
  have hZM (t : ℝ≥0) : AEMeasurable (Z t) P :=
    (Measurable.of_eval fun j => (measurable_const.add (hBm j t)).sub (hBm j 0)).aemeasurable
  have hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    (ae_all_iff.mpr (fun j => (hB j).cont)).mono fun _ h =>
      continuous_pi fun j => (continuous_const.add (h j)).sub continuous_const
  have hWm : AEMeasurable W P := Finset.univ.aemeasurable_fun_prod fun j _ =>
    (measurable_eulerEndpointDamping L M T (x j)).comp_aemeasurable
      ((measurable_pi_apply j).comp_aemeasurable (hYM T))
  have hW1 (ω : Ω) : W ω ≤ 1 :=
    Finset.prod_le_one fun i _ => eulerEndpointDamping_le_one L M T (x i) (Y T ω i)
  have hLim (X : ℝ≥0 → Ω → Fin r → ℝ) (hXM : ∀ t, AEMeasurable (X t) P)
      (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (w : Ω → ℝ≥0∞) (hw : AEMeasurable w P)
      (hw1 : ∀ ω, w ω ≤ 1) :
      Tendsto (fun n => ∫⁻ ω, w ω * (ψ n (uniformEulerPathMinimum g T (fun t => X t ω)) * H (X T ω)) ∂P)
        atTop (𝓝 (∫⁻ ω, w ω *
          ({ω | ∀ t ≤ T, X t ω ∈ U}.indicator (fun ω => H (X T ω))) ω ∂P)) := by
    have hMin := aemeasurable_uniformEulerPathMinimum hg.continuous T X hXM hX
    have hXm := hH.measurable.comp_aemeasurable (hXM T)
    apply tendsto_lintegral_of_dominated_convergence' (fun _ => (C : ℝ≥0∞))
    · intro n
      exact hw.mul (((hψ n).measurable.comp_aemeasurable hMin).mul hXm)
    · intro n
      exact ae_of_all _ fun ω => (mul_le_mul' (hw1 ω)
        (mul_le_mul' (hψ1 n _) (hHC _))).trans_eq (by simp)
    · simp
    · filter_upwards [hX] with ω hω
      have hA := ENNReal.Tendsto.mul_const
        (tendsto_dampedSensorCutoff (uniformEulerPathMinimum g T (fun t => X t ω)))
        (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (hHC (X T ω))))
      have hB' := ENNReal.Tendsto.const_mul hA (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hw1 ω)))
      have he : 0 < uniformEulerPathMinimum g T (fun t => X t ω) ↔ ∀ t ≤ T, X t ω ∈ U := by
        rw [uniformEulerPathMinimum_pos_iff hg.continuous hω]
        simp only [hgU]
      change Tendsto _ atTop (𝓝 (w ω * (if ∀ t ≤ T, X t ω ∈ U then H (X T ω) else 0)))
      simpa only [ψ,he,ite_mul,one_mul,zero_mul] using hB'
  have hL := hLim Y hYM hY W hWm hW1
  have hR := hLim Z hZM hZ (fun _ => 1) aemeasurable_const (fun _ => le_rfl)
  apply le_of_tendsto_of_tendsto hL (by simpa only [one_mul] using hR)
  exact Eventually.of_forall fun n => lintegral_euler_damped_minimum_le hB ℱ hBa hind hInd
    hβ hM x hT Y hY hEq hg (hψ n) (hψ1 n) hH hHC

private theorem eulerEndpointDamping_product_lower {r : ℕ} (L M T : ℝ≥0)
    (x y : Fin r → ℝ) (D : ℝ) (hD : ∀ i, |y i-x i| ≤ D) :
    ENNReal.ofReal (Real.exp ((r : ℝ)*(-(M : ℝ)*D-(L : ℝ)*(T : ℝ)-(M : ℝ)^2/2*(T : ℝ)))) ≤
      ∏ i, eulerEndpointDamping L M T (x i) (y i) := by
  let b := -(M : ℝ)*D-(L : ℝ)*(T : ℝ)-(M : ℝ)^2/2*(T : ℝ)
  change ENNReal.ofReal (Real.exp ((r : ℝ)*b)) ≤ _
  rw [Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos b).le]
  have hConst : (∏ _ : Fin r, ENNReal.ofReal (Real.exp b)) = ENNReal.ofReal (Real.exp b)^r := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← hConst]
  apply Finset.prod_le_prod
  intro i _
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (hD i) M.coe_nonneg
  dsimp [b,eulerEndpointDamping]
  linarith only [h]

/-- On a bounded open survival chart all Borel terminal events of the
actual additive drift law are dominated by the killed Brownian reference.
The constant uses the same Lipschitz and drift bounds as the lower comparison. -/
theorem brownianEuler_open_survival_terminalMeasure_upper {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (Y : ℝ≥0 → Ω → Fin r → ℝ) (hYM : ∀ t, AEMeasurable (Y t) P)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hEq : ∀ᵐ ω ∂P, Y 0 ω = x ∧ ∀ i s t, s ≤ t → t ≤ T →
      Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i))
    {U : Set (Fin r → ℝ)} (hU : IsOpen U) (D : ℝ) (hD : ∀ y ∈ U, ∀ i, |y i-x i| ≤ D) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
    openSurvivalTerminalMeasure P Y U T (fun _ => 1) ≤
      ENNReal.ofReal (Real.exp ((r : ℝ)*((M : ℝ)*D+(L : ℝ)*(T : ℝ)+(M : ℝ)^2/2*(T : ℝ)))) •
        openSurvivalTerminalMeasure P Z U T (fun _ => 1) := by
  let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
  let W (ω : Ω) := ∏ i, eulerEndpointDamping L M T (x i) (Y T ω i)
  have hWm : AEMeasurable W P := Finset.univ.aemeasurable_fun_prod fun j _ =>
    (measurable_eulerEndpointDamping L M T (x j)).comp_aemeasurable
      ((measurable_pi_apply j).comp_aemeasurable (hYM T))
  have hW1 (ω : Ω) : W ω ≤ 1 :=
    Finset.prod_le_one fun i _ => eulerEndpointDamping_le_one L M T (x i) (Y T ω i)
  have hBm (i : Fin r) (t : ℝ≥0) : Measurable (B i t) := ((hBa i t).mono (ℱ.le t)).measurable
  have hZM (t : ℝ≥0) : AEMeasurable (Z t) P :=
    (Measurable.of_eval fun i => (measurable_const.add (hBm i t)).sub (hBm i 0)).aemeasurable
  have hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    (ae_all_iff.mpr (fun j => (hB j).cont)).mono fun _ h =>
      continuous_pi fun j => (continuous_const.add (h j)).sub continuous_const
  let μ := openSurvivalTerminalMeasure P Y U T W
  let ν := openSurvivalTerminalMeasure P Z U T (fun _ => 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_openSurvivalTerminalMeasure P Y U T W hW1
  let _ : IsFiniteMeasure ν := isFiniteMeasure_openSurvivalTerminalMeasure P Z U T _ (fun _ => le_rfl)
  have hcomp : μ ≤ ν := by
    apply Measure.le_iff.mpr
    intro S hS
    simpa only [add_zero] using measure_le_add_of_bounded_continuous_tests μ ν 0
      (fun H hH hHC => by
        rw [add_zero,lintegral_openSurvivalTerminalMeasure P Y T hYM hY hU W hWm H hH.measurable,
          lintegral_openSurvivalTerminalMeasure P Z T hZM hZ hU _ aemeasurable_const H hH.measurable]
        simp only [one_mul]
        exact lintegral_brownianEuler_open_survival_damped_le hB ℱ hBa hind hInd
          hβ hM x hT Y hYM hY hEq hU hH (C := 1) (by simpa only [ENNReal.coe_one] using hHC)) S hS
  let A := (r : ℝ)*((M : ℝ)*D+(L : ℝ)*(T : ℝ)+(M : ℝ)^2/2*(T : ℝ))
  let C := ENNReal.ofReal (Real.exp A)
  have hCW (ω : Ω) (hLive : ∀ t ≤ T, Y t ω ∈ U) : 1 ≤ C * W ω := by
    have h := eulerEndpointDamping_product_lower L M T x (Y T ω) D (hD _ (hLive T le_rfl))
    have he : (r : ℝ)*(-(M : ℝ)*D-(L : ℝ)*(T : ℝ)-(M : ℝ)^2/2*(T : ℝ)) = -A := by dsimp [A]; ring
    rw [he] at h
    have hInv : C * ENNReal.ofReal (Real.exp (-A)) = 1 := by
      rw [show C = ENNReal.ofReal (Real.exp A) from rfl,← ENNReal.ofReal_mul (Real.exp_pos A).le,
        ← Real.exp_add,add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one]
    rw [← hInv]
    exact mul_le_mul' le_rfl h
  change openSurvivalTerminalMeasure P Y U T (fun _ => 1) ≤ C • ν
  have hcomp' : C • μ ≤ C • ν := by
    apply Measure.le_iff.mpr
    intro S hS
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.le_iff.mp hcomp S hS)
  refine le_trans ?_ hcomp'
  apply Measure.le_iff.mpr
  intro S hS
  let H : (Fin r → ℝ) → ℝ≥0∞ := S.indicator 1
  have hH : Measurable H := measurable_const.indicator hS
  rw [Measure.smul_apply,smul_eq_mul,← lintegral_indicator_one hS,← lintegral_indicator_one hS]
  change (∫⁻ x, H x ∂openSurvivalTerminalMeasure P Y U T (fun _ => 1)) ≤ C * ∫⁻ x, H x ∂μ
  rw [lintegral_openSurvivalTerminalMeasure P Y T hYM hY hU _ aemeasurable_const H hH,
    lintegral_openSurvivalTerminalMeasure P Y T hYM hY hU W hWm H hH,
    ← lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  let Sω : Set Ω := {ω | ∀ t ≤ T, Y t ω ∈ U}
  change 1 * Sω.indicator (fun ω => H (Y T ω)) ω ≤
    C * (W ω * Sω.indicator (fun ω => H (Y T ω)) ω)
  by_cases hs : ω ∈ Sω
  · rw [indicator_of_mem hs, ← mul_assoc]
    exact mul_le_mul' (hCW ω hs) le_rfl
  · rw [indicator_of_notMem hs, mul_zero, mul_zero, mul_zero]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
