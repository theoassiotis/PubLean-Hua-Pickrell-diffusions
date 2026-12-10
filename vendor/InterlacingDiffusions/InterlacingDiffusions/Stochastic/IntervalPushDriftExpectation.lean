module

public import InterlacingDiffusions.Stochastic.IntervalPushExpectation
public import InterlacingDiffusions.Stochastic.UnitBrownianDriftIto
public import InterlacingDiffusions.Stochastic.RandomHorizonStieltjesMeasurability
public import InterlacingDiffusions.Reflection.StieltjesStopped

/-! Expected contact pushes on an additive Lamperti chart with drift. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open InterlacingDiffusions.Reflection LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Absolute accumulated drift of the middle coordinate and both walls. -/
def intervalDriftVariation {Ω : Type*} (β : ℝ≥0 → Ω → Fin 3 → ℝ)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin 3, ∫ r in Ioc (0 : ℝ) (T : ℝ), |β r.toNNReal ω i|

/-- The spatial derivative in the regularized test is uniformly bounded
by two on separated ordered triples, so the drift costs at most twice
its accumulated absolute variation. -/
theorem intervalPushItoTest_driftIntegral_abs_le {Ω : Type*} {ε : ℝ} (hε : ε ≠ 0)
    (X β : ℝ≥0 → Ω → Fin 3 → ℝ) (ω : Ω) (T : ℝ≥0)
    (hβ : ∀ i : Fin 3, IntegrableOn (fun r : ℝ => β r.toNNReal ω i) (Ioc 0 (T : ℝ)) volume)
    (hOrd : ∀ r ∈ Ioc (0 : ℝ) (T : ℝ), X r.toNNReal ω 0 ≤ X r.toNNReal ω 1 ∧
      X r.toNNReal ω 1 ≤ X r.toNNReal ω 2 ∧ X r.toNNReal ω 0 < X r.toNNReal ω 2) :
    |∑ i : Fin 3, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorPartial (intervalPushItoTest ε) (Sum.inr i) (timeSpaceState X r.toNNReal ω) *
        β r.toNNReal ω i| ≤ 2 * intervalDriftVariation β T ω := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))
  let D (i : Fin 3) (r : ℝ) := vectorPartial (intervalPushItoTest ε) (Sum.inr i)
    (timeSpaceState X r.toNNReal ω)
  change |∑ i : Fin 3, ∫ r, D i r * β r.toNNReal ω i ∂μ| ≤
    2 * ∑ i : Fin 3, ∫ r, |β r.toNNReal ω i| ∂μ
  calc
    _ ≤ ∑ i : Fin 3, |∫ r, D i r * β r.toNNReal ω i ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, 2 * ∫ r, |β r.toNNReal ω i| ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← integral_const_mul,← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le ((hβ i).abs.const_mul 2)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
        with r hr
      rw [Real.norm_eq_abs,abs_mul]
      have h := intervalPushItoTest_spatial_partial_abs_le_two hε (timeSpaceState X r.toNNReal ω)
        (hOrd r hr).1 (hOrd r hr).2.1 (hOrd r hr).2.2 i
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

private def intervalDriftContactTerm {Ω : Type*} (X : ℝ≥0 → Ω → Fin 3 → ℝ)
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0) (ε : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  signedStieltjesIntegral (kL 1) (kU 1)
    (fun t p => vectorPartial (intervalPushItoTest ε) (Sum.inr 1) (timeSpaceState X t p)) T ω

private theorem intervalDriftContactTerm_eq {Ω : Type*} (X : ℝ≥0 → Ω → Fin 3 → ℝ)
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0) {z l r : C(ℝ≥0, ℝ)} {ω : Ω}
    (S : TwoWallSolution z l r)
    (hX : ∀ t, X t ω 0 = l t ∧ X t ω 1 = S.path t ∧ X t ω 2 = r t)
    (hL : kL 1 ω = S.lowerPush) (hU : kU 1 ω = S.upperPush)
    {ε : ℝ} (hε : ε ≠ 0) (T : ℝ≥0) :
    intervalDriftContactTerm X kL kU ε T ω =
      let f (t : ℝ≥0) := deriv (fun x => intervalPushRegularized ε (l t) x (r t)) (S.path t)
      (∫ t in Icc 0 T, f t ∂S.lowerPush.measure) -
        (∫ t in Icc 0 T, f t ∂S.upperPush.measure) := by
  have hf (t : ℝ≥0) :
      vectorPartial (intervalPushItoTest ε) (Sum.inr 1) (timeSpaceState X t ω) =
        deriv (fun x => intervalPushRegularized ε (l t) x (r t)) (S.path t) := by
    rw [intervalPushItoTest_partial_position hε]
    simp only [timeSpaceState, Sum.elim_inr, (hX t).1, (hX t).2.1, (hX t).2.2]
  simp only [intervalDriftContactTerm, signedStieltjesIntegral, hf, hL, hU]

/-- The same contact integral is obtained from the frozen path
and frozen push measures, since its entire interval precedes the cutoff. -/
private theorem intervalDriftContactTerm_eq_frozen {Ω : Type*}
    (X : ℝ≥0 → Ω → Fin 3 → ℝ)
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0)
    (ρ : Ω → ℝ≥0) (ε : ℝ) (ω : Ω) :
    intervalDriftContactTerm X kL kU ε (ρ ω) ω =
      intervalDriftContactTerm (fun t w => X (min t (ρ w)) w)
        (fun i w => stoppedStieltjes (kL i w) (ρ w))
        (fun i w => stoppedStieltjes (kU i w) (ρ w)) ε (ρ ω) ω := by
  let f (t : ℝ≥0) := vectorPartial (intervalPushItoTest ε) (Sum.inr 1) (timeSpaceState X t ω)
  let g (t : ℝ≥0) := vectorPartial (intervalPushItoTest ε) (Sum.inr 1)
    (timeSpaceState (fun s w => X (min s (ρ w)) w) t ω)
  change stieltjesNetPrimitive (kL 1 ω) (kU 1 ω) f (ρ ω) =
    stieltjesNetPrimitive (stoppedStieltjes (kL 1 ω) (ρ ω))
      (stoppedStieltjes (kU 1 ω) (ρ ω)) g (ρ ω)
  rw [stieltjesNetPrimitive_stopped,min_self]
  have h (k : StieltjesFunction ℝ≥0) : stieltjesPrimitive k f (ρ ω) = stieltjesPrimitive k g (ρ ω) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp [f,g,timeSpaceState]
    rw [min_eq_left ht.2]
  simp only [stieltjesNetPrimitive,h]

private theorem intervalPushItoTest_generatorIntegral_abs_le_on_prefix {ε : ℝ} (hε : ε ≠ 0)
    (X : ℝ≥0 → Fin 3 → ℝ) (hX : Continuous X) (T : ℝ≥0)
    (h : ∀ t ≤ T, X t 0 ≤ X t 1 ∧ X t 1 ≤ X t 2 ∧ X t 0 < X t 2) :
    |(1/2 : ℝ) * ∑ i : Fin 3, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial (intervalPushItoTest ε) (Sum.inr i) (Sum.inr i)
          (Sum.elim (fun _ => (r.toNNReal : ℝ)) (X r.toNNReal))| ≤
      9 * ∫ r in Ioc (0 : ℝ) (T : ℝ), (X r.toNNReal 2 - X r.toNNReal 0)⁻¹ := by
  let Y (t : ℝ≥0) := X (min t T)
  have hY : Continuous Y := hX.comp (continuous_id.min continuous_const)
  have hEq (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) : Y r.toNNReal = X r.toNNReal := by
    change X (min r.toNNReal T) = X r.toNNReal
    rw [min_eq_left ((Real.toNNReal_le_iff_le_coe).mpr hr.2)]
  have hUpper (i : Fin 3) :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial (intervalPushItoTest ε) (Sum.inr i) (Sum.inr i)
        (Sum.elim (fun _ => (r.toNNReal : ℝ)) (Y r.toNNReal))) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial (intervalPushItoTest ε) (Sum.inr i) (Sum.inr i)
        (Sum.elim (fun _ => (r.toNNReal : ℝ)) (X r.toNNReal)) :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [hEq r hr]
  have hGap : (∫ r in Ioc (0 : ℝ) (T : ℝ), (Y r.toNNReal 2 - Y r.toNNReal 0)⁻¹) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), (X r.toNNReal 2 - X r.toNNReal 0)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [hEq r hr]
  have hBound := intervalPushItoTest_generatorIntegral_abs_le hε Y hY
    (fun t => h (min t T) (min_le_right _ _)) T
  simp only [hUpper,hGap] at hBound
  exact hBound

private theorem stieltjes_Icc_abs_integral_le_two_on_prefix (k : StieltjesFunction ℝ≥0)
    (hk : Continuous k) (hk0 : k 0 = 0) (T : ℝ≥0) (f : ℝ≥0 → ℝ)
    (hf : ∀ t ≤ T, |f t| ≤ 2) :
    |∫ t in Icc 0 T, f t ∂k.measure| ≤ 2 * k T := by
  have hEq : (∫ t in Icc 0 T, f t ∂k.measure) =
      ∫ t in Icc 0 T, f (min t T) ∂k.measure :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [min_eq_left ht.2]
  rw [hEq]
  exact stieltjes_Icc_abs_integral_le_two k hk hk0 T _ (fun t => hf (min t T) (min_le_right _ _))

set_option maxHeartbeats 1700000 in
/-- The actual two-sided pushes of an additive unit-noise chart are
integrable at a bounded stopping time. The two-wall geometry is used
only through the stopped time. -/
theorem integral_intervalPushes_on_bounded_prefix_le_with_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (B : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (X β : ℝ≥0 → Ω → Fin 3 → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hβI : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => β r.toNNReal ω i) volume s t)
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i t, (fun ω => X t ω i-X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t)) =ᵐ[P]
      fun ω => B i t ω-B i 0 ω)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    (hLive : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, X t ω 0 ≤ X t ω 1 ∧
      X t ω 1 ≤ X t ω 2 ∧ X t ω 0 < X t ω 2)
    (hS : ∀ᵐ ω ∂P, ∃ (z l r : C(ℝ≥0, ℝ)) (S : TwoWallSolution z l r),
      (∀ t, X (min t (ρ ω)) ω 0 = l t ∧ X (min t (ρ ω)) ω 1 = S.path t ∧
        X (min t (ρ ω)) ω 2 = r t) ∧
      stoppedStieltjes (kL 1 ω) (ρ ω) = S.lowerPush ∧
      stoppedStieltjes (kU 1 ω) (ρ ω) = S.upperPush)
    (hGap : Integrable (fun ω => intervalGap X (ρ ω) ω) P)
    (hWalls : Integrable (fun ω => intervalWallVariation kL kU (ρ ω) ω) P)
    (hReciprocal : Integrable (fun ω => intervalReciprocal X (ρ ω) ω) P)
    (hDrift : Integrable (fun ω => intervalDriftVariation β (ρ ω) ω) P) :
    Integrable (fun ω => kL 1 ω (ρ ω) + kU 1 ω (ρ ω)) P ∧
    (∫ ω, kL 1 ω (ρ ω) + kU 1 ω (ρ ω) ∂P) ≤
      (∫ ω, intervalGap X (ρ ω) ω ∂P)/4 + 2*(∫ ω, intervalWallVariation kL kU (ρ ω) ω ∂P) +
        9*(∫ ω, intervalReciprocal X (ρ ω) ω ∂P) + 2*(∫ ω, intervalDriftVariation β (ρ ω) ω ∂P) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : ε n ≠ 0 := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A (n : ℕ) := fun ω => intervalDriftContactTerm X kL kU (ε n) (ρ ω) ω
  let X' (t : ℝ≥0) (ω : Ω) := X (min t (ρ ω)) ω
  let kL' (i : Fin 3) (ω : Ω) := stoppedStieltjes (kL i ω) (ρ ω)
  let kU' (i : Fin 3) (ω : Ω) := stoppedStieltjes (kU i ω) (ρ ω)
  have hFreeze (n : ℕ) (ω : Ω) : A n ω = intervalDriftContactTerm X' kL' kU' (ε n) (ρ ω) ω :=
    intervalDriftContactTerm_eq_frozen X kL kU ρ (ε n) ω
  let b := (∫ ω, intervalGap X (ρ ω) ω ∂P)/4 + 2*(∫ ω, intervalWallVariation kL kU (ρ ω) ω ∂P) +
    9*(∫ ω, intervalReciprocal X (ρ ω) ω ∂P) + 2*(∫ ω, intervalDriftVariation β (ρ ω) ω ∂P)
  have hNonneg (n : ℕ) : 0 ≤ᵐ[P] A n := by
    filter_upwards [hLive, hS] with ω hw hs
    obtain ⟨z,l,r,S,hX,hL,hU⟩ := hs
    have hsep (t) : l t < r t := by
      rw [← (hX t).1, ← (hX t).2.2]
      exact (hw _ (min_le_right _ _)).2.2
    change 0 ≤ A n ω
    rw [hFreeze,intervalDriftContactTerm_eq X' kL' kU' S hX hL hU (hε n) (ρ ω)]
    rw [S.intervalPushRegularized_contact hsep (ε n) (ρ ω)]
    exact add_nonneg (integral_nonneg fun _ => intervalPushWeight_nonneg _ _)
      (integral_nonneg fun _ => intervalPushWeight_nonneg _ _)
  have hρM : Measurable ρ := by
    apply measurable_of_Iic
    intro t
    change MeasurableSet {ω | ρ ω ≤ t}
    simpa only [WithTop.coe_le_coe] using ℱ.le t _ (hρ t)
  have hMeas (n : ℕ) : AEStronglyMeasurable (A n) P := by
    let F := intervalPushItoTest (ε n)
    exact aestronglyMeasurable_signedStieltjesIntegral_random_horizon P (kL 1) (kU 1)
      (fun t ω => vectorPartial F (Sum.inr 1) (timeSpaceState X t ω)) ρ hρM (hkL 1) (hkU 1)
      (hXc.mono fun ω hω => (vectorPartial_continuous F
        (contDiff_intervalPushItoTest (hε n)) (Sum.inr 1)).comp
        (timeSpaceState_continuous X ω hω))
      (fun t => Continuous.comp_stronglyMeasurable
        (vectorPartial_continuous F (contDiff_intervalPushItoTest (hε n)) (Sum.inr 1))
        ((timeSpaceState_stronglyAdapted ℱ X hXa t).mono (ℱ.le t)))
      (fun t => (hRa 1 t).mono (ℱ.le t))
  have hEst (n : ℕ) : Integrable (A n) P ∧ (∫ ω, A n ω ∂P) ≤ b := by
    let F := intervalPushItoTest (ε n)
    have hb : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
        ‖vectorPartial F (Sum.inr i) (timeSpaceState X t ω)‖ ≤ (2 : ℝ) := by
      filter_upwards [hLive] with ω hw t ht i
      simpa only [Real.norm_eq_abs] using
        intervalPushItoTest_spatial_partial_abs_le_two (hε n) (timeSpaceState X t ω)
          (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2 i
    obtain ⟨M,hMI,hMZero,hEq⟩ := unitBrownian_drift_ito_bounded_stopping
      B hB hBa hind hcross hjoint X β hXa hXc hβI kL kU hkL hkU hkL0 hkU0 hRa hXI
      F (contDiff_intervalPushItoTest (hε n)) ρ hρ T hρT 2
      (hb.mono fun _ hh t ht i => by exact_mod_cast hh t ht i)
    let bound (ω : Ω) := intervalGap X (ρ ω) ω / 4 +
      2 * intervalWallVariation kL kU (ρ ω) ω + 9 * intervalReciprocal X (ρ ω) ω +
        2 * intervalDriftVariation β (ρ ω) ω - M ω
    have hBound : A n ≤ᵐ[P] bound := by
      filter_upwards [hEq, hLive, hXc, hb, ae_all_iff.mpr hkL, ae_all_iff.mpr hkU,
        ae_all_iff.mpr hkL0, ae_all_iff.mpr hkU0,ae_all_iff.mpr hβI] with
          ω hEq' hw hcont hgb hLc hUc hL0 hU0 hβω
      let R (i : Fin 3) := signedStieltjesIntegral (kL i) (kU i)
        (fun t p => vectorPartial F (Sum.inr i) (timeSpaceState X t p)) (ρ ω) ω
      let D : ℝ := (1/2 : ℝ) * ∑ i : Fin 3, ∫ u in Ioc (0 : ℝ) (ρ ω : ℝ),
        vectorSecondPartial F (Sum.inr i) (Sum.inr i) (timeSpaceState X u.toNNReal ω)
      let Dβ : ℝ := ∑ i : Fin 3, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        vectorPartial F (Sum.inr i) (timeSpaceState X r.toNNReal ω) * β r.toNNReal ω i
      have hDβ : |Dβ| ≤ 2 * intervalDriftVariation β (ρ ω) ω :=
        intervalPushItoTest_driftIntegral_abs_le (hε n) X β ω (ρ ω)
          (fun i => (hβω i 0 (ρ ω : ℝ)).1)
          (fun r hr => hw r.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hr.2))
      have hR (i : Fin 3) : |R i| ≤ 2 * kL i ω (ρ ω) + 2 * kU i ω (ρ ω) :=
        (abs_sub _ _).trans (add_le_add
          (stieltjes_Icc_abs_integral_le_two_on_prefix (kL i ω) (hLc i) (hL0 i) (ρ ω) _
            (fun t ht => by simpa only [← Real.norm_eq_abs] using hgb t ht i))
          (stieltjes_Icc_abs_integral_le_two_on_prefix (kU i ω) (hUc i) (hU0 i) (ρ ω) _
            (fun t ht => by simpa only [← Real.norm_eq_abs] using hgb t ht i)))
      have hD : |D| ≤ 9 * intervalReciprocal X (ρ ω) ω :=
        intervalPushItoTest_generatorIntegral_abs_le_on_prefix (hε n) (fun t => X t ω) hcont (ρ ω) hw
      have hT := intervalPushItoTest_bounds (hε n) (timeSpaceState X (ρ ω) ω)
        (hw (ρ ω) le_rfl).1 (hw (ρ ω) le_rfl).2.1 (hw (ρ ω) le_rfl).2.2
      have h0 := intervalPushItoTest_bounds (hε n) (timeSpaceState X 0 ω)
        (hw 0 zero_le).1 (hw 0 zero_le).2.1 (hw 0 zero_le).2.2
      have hEq'' : F (timeSpaceState X (ρ ω) ω) - F (timeSpaceState X 0 ω) =
          M ω + Dβ + (R 0 + A n ω + R 2) + D := by
        simp only [F, intervalPushItoTest_partial_time (hε n), integral_zero,
          add_zero, Fin.sum_univ_three] at hEq'
        simpa only [R,A,intervalDriftContactTerm,D,Dβ,F,Fin.sum_univ_three,add_assoc] using hEq'
      have hEnd : F (timeSpaceState X (ρ ω) ω) ≤ intervalGap X (ρ ω) ω / 4 := hT.2
      change A n ω ≤ intervalGap X (ρ ω) ω / 4 +
        2 * (kL 0 ω (ρ ω) + kU 0 ω (ρ ω) + kL 2 ω (ρ ω) + kU 2 ω (ρ ω)) + 9 * intervalReciprocal X (ρ ω) ω +
        2 * intervalDriftVariation β (ρ ω) ω - M ω
      linarith only [hEq'',hEnd,h0.1,hR 0,hR 2,hD,hDβ,neg_abs_le (R 0),
        neg_abs_le (R 2),neg_abs_le D,neg_abs_le Dβ]
    have hBounds := ((hGap.div_const 4).add (hWalls.const_mul 2)).add (hReciprocal.const_mul 9)
    have hBI : Integrable bound P := (hBounds.add (hDrift.const_mul 2)).sub hMI
    have hAI : Integrable (A n) P := hBI.mono' (hMeas n) <|
      (hNonneg n).and hBound |>.mono fun ω hω => by
        rw [Real.norm_of_nonneg hω.1]
        exact hω.2
    refine ⟨hAI, (integral_mono_ae hAI hBI hBound).trans_eq ?_⟩
    change (∫ ω, (((((fun p => intervalGap X (ρ p) p / 4) +
      (fun p => 2 * intervalWallVariation kL kU (ρ p) p)) +
      (fun p => 9 * intervalReciprocal X (ρ p) p)) +
      (fun p => 2 * intervalDriftVariation β (ρ p) p)) - M) ω ∂P) = b
    dsimp only [b]
    rw [integral_sub' (hBounds.add (hDrift.const_mul 2)) hMI,
      integral_add' hBounds (hDrift.const_mul 2),
      integral_add' ((hGap.div_const 4).add (hWalls.const_mul 2)) (hReciprocal.const_mul 9),
      integral_add' (hGap.div_const 4) (hWalls.const_mul 2),integral_div,
      integral_const_mul,integral_const_mul,integral_const_mul,hMZero,sub_zero]
  apply integrable_nonneg_limit_of_integral_le
    (fun n => (hEst n).1) hNonneg ?_ (fun n => (hEst n).2)
  filter_upwards [hLive,hS] with ω hw hs
  obtain ⟨z,l,r,S,hX,hL,hU⟩ := hs
  have hsep (t) : l t < r t := by
    rw [← (hX t).1, ← (hX t).2.2]
    exact (hw _ (min_le_right _ _)).2.2
  have hLEnd : kL 1 ω (ρ ω) = S.lowerPush (ρ ω) := by
    simpa only [stoppedStieltjes_apply,min_self] using
      congrArg (fun k : StieltjesFunction ℝ≥0 => k (ρ ω)) hL
  have hUEnd : kU 1 ω (ρ ω) = S.upperPush (ρ ω) := by
    simpa only [stoppedStieltjes_apply,min_self] using
      congrArg (fun k : StieltjesFunction ℝ≥0 => k (ρ ω)) hU
  change Tendsto (fun n => A n ω) atTop (𝓝 (kL 1 ω (ρ ω) + kU 1 ω (ρ ω)))
  rw [hLEnd,hUEnd]
  have ht := S.tendsto_intervalPushRegularized_contact hsep (ρ ω) hε hε0
  exact ht.congr' (Eventually.of_forall fun n =>
    (hFreeze n ω |>.trans (intervalDriftContactTerm_eq X' kL' kU' S hX hL hU (hε n) (ρ ω))).symm)

set_option maxHeartbeats 1700000 in
/-- The actual two-sided pushes of an additive unit-noise chart are
integrable at a bounded stopping time. The expected sum is bounded by
the stopped endpoint gap, wall variations, inverse-gap accumulation,
and absolute drift of the three coordinates. -/
theorem integral_intervalPushes_at_bounded_stopping_le_with_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (B : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (X β : ℝ≥0 → Ω → Fin 3 → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hβI : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => β r.toNNReal ω i) volume s t)
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i t, (fun ω => X t ω i-X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t)) =ᵐ[P]
      fun ω => B i t ω-B i 0 ω)
    (hLive : ∀ᵐ ω ∂P, ∀ t, X t ω 0 ≤ X t ω 1 ∧
      X t ω 1 ≤ X t ω 2 ∧ X t ω 0 < X t ω 2)
    (hS : ∀ᵐ ω ∂P, ∃ (z l r : C(ℝ≥0, ℝ)) (S : TwoWallSolution z l r),
      (∀ t, X t ω 0 = l t ∧ X t ω 1 = S.path t ∧ X t ω 2 = r t) ∧
      kL 1 ω = S.lowerPush ∧ kU 1 ω = S.upperPush)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    (hGap : Integrable (fun ω => intervalGap X (ρ ω) ω) P)
    (hWalls : Integrable (fun ω => intervalWallVariation kL kU (ρ ω) ω) P)
    (hReciprocal : Integrable (fun ω => intervalReciprocal X (ρ ω) ω) P)
    (hDrift : Integrable (fun ω => intervalDriftVariation β (ρ ω) ω) P) :
    Integrable (fun ω => kL 1 ω (ρ ω) + kU 1 ω (ρ ω)) P ∧
    (∫ ω, kL 1 ω (ρ ω) + kU 1 ω (ρ ω) ∂P) ≤
      (∫ ω, intervalGap X (ρ ω) ω ∂P)/4 + 2*(∫ ω, intervalWallVariation kL kU (ρ ω) ω ∂P) +
        9*(∫ ω, intervalReciprocal X (ρ ω) ω ∂P) + 2*(∫ ω, intervalDriftVariation β (ρ ω) ω ∂P) := by
  have hL : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, X t ω 0 ≤ X t ω 1 ∧
      X t ω 1 ≤ X t ω 2 ∧ X t ω 0 < X t ω 2 :=
    hLive.mono fun _ hw t _ => hw t
  have hC : ∀ᵐ ω ∂P, ∃ (z l r : C(ℝ≥0, ℝ)) (S : TwoWallSolution z l r),
      (∀ t, X (min t (ρ ω)) ω 0 = l t ∧ X (min t (ρ ω)) ω 1 = S.path t ∧
        X (min t (ρ ω)) ω 2 = r t) ∧
      stoppedStieltjes (kL 1 ω) (ρ ω) = S.lowerPush ∧
      stoppedStieltjes (kU 1 ω) (ρ ω) = S.upperPush := by
    filter_upwards [hS] with ω hω
    obtain ⟨z,l,r,S,hX,hL,hU⟩ := hω
    exact ⟨_,_,_,S.stopped (ρ ω), fun t => hX (min t (ρ ω)),
      congrArg (fun k => stoppedStieltjes k (ρ ω)) hL,
      congrArg (fun k => stoppedStieltjes k (ρ ω)) hU⟩
  exact integral_intervalPushes_on_bounded_prefix_le_with_drift B hB hBa hind hcross hjoint
    X β hXa hXc hβI kL kU hkL hkU hkL0 hkU0 hRa hXI ρ hρ T hρT hL hC
    hGap hWalls hReciprocal hDrift

set_option maxHeartbeats 1700000 in
/-- The actual two-sided pushes of an additive unit-noise chart are
integrable. The expected sum is bounded by the endpoint gap, the two
wall variations, the inverse-gap time integral, and the absolute drift
accumulated by all three coordinates. -/
theorem integral_intervalPushes_le_with_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (B : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (X β : ℝ≥0 → Ω → Fin 3 → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hβI : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => β r.toNNReal ω i) volume s t)
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i t, (fun ω => X t ω i-X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t)) =ᵐ[P]
      fun ω => B i t ω-B i 0 ω)
    (hLive : ∀ᵐ ω ∂P, ∀ t, X t ω 0 ≤ X t ω 1 ∧
      X t ω 1 ≤ X t ω 2 ∧ X t ω 0 < X t ω 2)
    (hS : ∀ᵐ ω ∂P, ∃ (z l r : C(ℝ≥0, ℝ)) (S : TwoWallSolution z l r),
      (∀ t, X t ω 0 = l t ∧ X t ω 1 = S.path t ∧ X t ω 2 = r t) ∧
      kL 1 ω = S.lowerPush ∧ kU 1 ω = S.upperPush)
    (T : ℝ≥0)
    (hGap : Integrable (intervalGap X T) P)
    (hWalls : Integrable (intervalWallVariation kL kU T) P)
    (hReciprocal : Integrable (intervalReciprocal X T) P)
    (hDrift : Integrable (intervalDriftVariation β T) P) :
    Integrable (fun ω => kL 1 ω T + kU 1 ω T) P ∧
    (∫ ω, kL 1 ω T + kU 1 ω T ∂P) ≤
      (∫ ω, intervalGap X T ω ∂P)/4 + 2*(∫ ω, intervalWallVariation kL kU T ω ∂P) +
        9*(∫ ω, intervalReciprocal X T ω ∂P) + 2*(∫ ω, intervalDriftVariation β T ω ∂P) :=
  integral_intervalPushes_at_bounded_stopping_le_with_drift B hB hBa hind hcross hjoint
    X β hXa hXc hβI kL kU hkL hkU hkL0 hkU0 hRa hXI hLive hS
    (fun _ => T) (isStoppingTime_const ℱ T) T (fun _ => le_rfl)
    hGap hWalls hReciprocal hDrift

end InterlacingDiffusions.Stochastic
