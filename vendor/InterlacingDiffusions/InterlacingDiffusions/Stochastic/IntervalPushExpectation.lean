module

public import InterlacingDiffusions.Stochastic.IntervalPushBrownianFormula
public import InterlacingDiffusions.Stochastic.IntervalPushItoBounds

/-! The expected contact pushes on a separated Brownian interval are bounded
by the endpoint gap, the variation of the walls, and the reciprocal gap. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open InterlacingDiffusions.Reflection LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Fatou's lemma for an almost-sure limit of nonnegative real integrable
functions with a uniform bound on their integrals. -/
theorem integrable_nonneg_limit_of_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {F : ℕ → Ω → ℝ} {b : ℝ}
    (hF : ∀ n, Integrable (F n) P) (hFn : ∀ n, 0 ≤ᵐ[P] F n)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (hb : ∀ n, (∫ ω, F n ω ∂P) ≤ b) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ b := by
  have hn : 0 ≤ᵐ[P] f := by
    filter_upwards [hlim, ae_all_iff.mpr hFn] with ω hω hpos
    exact ge_of_tendsto' hω hpos
  have hb0 : 0 ≤ b := (integral_nonneg_of_ae (hFn 0)).trans (hb 0)
  have hLin (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (F n ω) ∂P) ≤ ENNReal.ofReal b := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (hFn n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have ht : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ ENNReal.ofReal b := by
    have he : (fun ω => ENNReal.ofReal (f ω)) =ᵐ[P] fun ω =>
        liminf (fun n => ENNReal.ofReal (F n ω)) atTop :=
      hlim.mono fun ω hω => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (fun n => (hF n).aemeasurable.ennreal_ofReal)).trans ?_
    apply liminf_le_of_le (by isBoundedDefault)
    intro a ha
    obtain ⟨n, hn⟩ := ha.exists
    exact hn.trans (hLin n)
  have hi : Integrable f P :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF n).aestronglyMeasurable) hlim,
      (hasFiniteIntegral_iff_ofReal hn).mpr (ht.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at ht
  exact (ENNReal.ofReal_le_ofReal_iff hb0).mp ht

def intervalGap {Ω : Type*} (X : ℝ≥0 → Ω → Fin 3 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω 2 - X t ω 0

def intervalReciprocal {Ω : Type*} (X : ℝ≥0 → Ω → Fin 3 → ℝ)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (T : ℝ), (intervalGap X r.toNNReal ω)⁻¹

def intervalWallVariation {Ω : Type*} (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  kL 0 ω T + kU 0 ω T + kL 2 ω T + kU 2 ω T

private def intervalContactTerm {Ω : Type*} (X : ℝ≥0 → Ω → Fin 3 → ℝ)
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0) (ε : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  signedStieltjesIntegral (kL 1) (kU 1)
    (fun t p => vectorPartial (intervalPushItoTest ε) (Sum.inr 1) (timeSpaceState X t p)) T ω

private theorem intervalContactTerm_eq {Ω : Type*} (X : ℝ≥0 → Ω → Fin 3 → ℝ)
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0) {z l r : C(ℝ≥0, ℝ)} {ω : Ω}
    (S : TwoWallSolution z l r)
    (hX : ∀ t, X t ω 0 = l t ∧ X t ω 1 = S.path t ∧ X t ω 2 = r t)
    (hL : kL 1 ω = S.lowerPush) (hU : kU 1 ω = S.upperPush)
    {ε : ℝ} (hε : ε ≠ 0) (T : ℝ≥0) :
    intervalContactTerm X kL kU ε T ω =
      let f (t : ℝ≥0) := deriv (fun x => intervalPushRegularized ε (l t) x (r t)) (S.path t)
      (∫ t in Icc 0 T, f t ∂S.lowerPush.measure) -
        (∫ t in Icc 0 T, f t ∂S.upperPush.measure) := by
  have hf (t : ℝ≥0) :
      vectorPartial (intervalPushItoTest ε) (Sum.inr 1) (timeSpaceState X t ω) =
        deriv (fun x => intervalPushRegularized ε (l t) x (r t)) (S.path t) := by
    rw [intervalPushItoTest_partial_position hε]
    simp only [timeSpaceState, Sum.elim_inr, (hX t).1, (hX t).2.1, (hX t).2.2]
  simp only [intervalContactTerm, signedStieltjesIntegral, hf, hL, hU]

/-- The sum of both contact pushes is measurable on any separated
interval with the actual two-wall support and an adapted signed push. -/
theorem aestronglyMeasurable_intervalPushes_total
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ}
    (X : ℝ≥0 → Ω → Fin 3 → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL 1 ω)) (hkU : ∀ᵐ ω ∂P, Continuous (kU 1 ω))
    (hRa : StronglyAdapted ℱ (fun t ω => kL 1 ω t - kU 1 ω t))
    (hLive : ∀ᵐ ω ∂P, ∀ t, X t ω 0 < X t ω 2)
    (hS : ∀ᵐ ω ∂P, ∃ (z l r : C(ℝ≥0, ℝ)) (S : TwoWallSolution z l r),
      (∀ t, X t ω 0 = l t ∧ X t ω 1 = S.path t ∧ X t ω 2 = r t) ∧
      kL 1 ω = S.lowerPush ∧ kU 1 ω = S.upperPush)
    (T : ℝ≥0) : AEStronglyMeasurable (fun ω => kL 1 ω T + kU 1 ω T) P := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : ε n ≠ 0 := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n => intervalContactTerm X kL kU (ε n) T) (fun n => ?_) ?_
  · let F := intervalPushItoTest (ε n)
    exact aestronglyMeasurable_signedStieltjesIntegral P (kL 1) (kU 1)
      (fun t ω => vectorPartial F (Sum.inr 1) (timeSpaceState X t ω)) T hkL hkU
      (hXc.mono fun ω hω => ((vectorPartial_continuous F
          (contDiff_intervalPushItoTest (hε n)) (Sum.inr 1)).comp (by
        apply continuous_pi
        intro i
        cases i with
        | inl j => exact continuous_subtype_val
        | inr j => exact (continuous_apply j).comp hω)).continuousOn)
      (fun t => Continuous.comp_stronglyMeasurable
        (vectorPartial_continuous F (contDiff_intervalPushItoTest (hε n)) (Sum.inr 1))
        (by
          apply Measurable.stronglyMeasurable
          apply measurable_pi_iff.mpr
          intro i
          cases i with
          | inl j => exact measurable_const
          | inr j => exact (measurable_pi_apply j).comp ((hXa t).mono (ℱ.le t)).measurable))
      (fun t => (hRa t).mono (ℱ.le t))
  · filter_upwards [hLive,hS] with ω hw hs
    obtain ⟨z,l,r,S,hX,hL,hU⟩ := hs
    have hsep (t) : l t < r t := by rw [← (hX t).1, ← (hX t).2.2]; exact hw t
    change Tendsto (fun n => intervalContactTerm X kL kU (ε n) T ω) atTop
      (𝓝 (kL 1 ω T + kU 1 ω T))
    rw [hL,hU]
    exact (S.tendsto_intervalPushRegularized_contact hsep T hε hε0).congr'
      (Eventually.of_forall fun n => (intervalContactTerm_eq X kL kU S hX hL hU (hε n) T).symm)

set_option maxHeartbeats 1700000 in
/-- The two actual pushes on a separated interval are integrable with the
stated bound whenever the endpoint gap, the walls' total variation and the
time integral of the inverse gap are integrable. -/
theorem integral_intervalPushes_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (X : ℝ≥0 → Ω → Fin 3 → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i T, (fun ω => X T ω i - X 0 ω i - (kL i ω T - kU i ω T)) =ᵐ[P]
      continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun _ _ => (1 : ℝ))
        (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const) T)
    (hLive : ∀ᵐ ω ∂P, ∀ t, X t ω 0 ≤ X t ω 1 ∧
      X t ω 1 ≤ X t ω 2 ∧ X t ω 0 < X t ω 2)
    (hS : ∀ᵐ ω ∂P, ∃ (z l r : C(ℝ≥0, ℝ)) (S : TwoWallSolution z l r),
      (∀ t, X t ω 0 = l t ∧ X t ω 1 = S.path t ∧ X t ω 2 = r t) ∧
      kL 1 ω = S.lowerPush ∧ kU 1 ω = S.upperPush)
    (T : ℝ≥0)
    (hGap : Integrable (intervalGap X T) P)
    (hWalls : Integrable (intervalWallVariation kL kU T) P)
    (hReciprocal : Integrable (intervalReciprocal X T) P) :
    Integrable (fun ω => kL 1 ω T + kU 1 ω T) P ∧
    (∫ ω, kL 1 ω T + kU 1 ω T ∂P) ≤
      (∫ ω, intervalGap X T ω ∂P)/4 + 2*(∫ ω, intervalWallVariation kL kU T ω ∂P) +
        9*(∫ ω, intervalReciprocal X T ω ∂P) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : ε n ≠ 0 := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A (n : ℕ) := intervalContactTerm X kL kU (ε n) T
  let b := (∫ ω, intervalGap X T ω ∂P)/4 + 2*(∫ ω, intervalWallVariation kL kU T ω ∂P) +
    9*(∫ ω, intervalReciprocal X T ω ∂P)
  have hNonneg (n : ℕ) : 0 ≤ᵐ[P] A n := by
    filter_upwards [hLive, hS] with ω hw hs
    obtain ⟨z,l,r,S,hX,hL,hU⟩ := hs
    have hsep (t) : l t < r t := by rw [← (hX t).1, ← (hX t).2.2]; exact (hw t).2.2
    change 0 ≤ intervalContactTerm X kL kU (ε n) T ω
    rw [intervalContactTerm_eq X kL kU S hX hL hU (hε n) T]
    rw [S.intervalPushRegularized_contact hsep (ε n) T]
    exact add_nonneg (integral_nonneg fun _ => intervalPushWeight_nonneg _ _)
      (integral_nonneg fun _ => intervalPushWeight_nonneg _ _)
  have hStateC (ω : Ω) (hω : Continuous (fun t => X t ω)) :
      Continuous (fun t => timeSpaceState X t ω) := by
    apply continuous_pi
    intro i
    cases i with
    | inl j => exact continuous_subtype_val
    | inr j => exact (continuous_apply j).comp hω
  have hStateM (t : ℝ≥0) : StronglyMeasurable (timeSpaceState X t) := by
    apply Measurable.stronglyMeasurable
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | inl j => exact measurable_const
    | inr j => exact (measurable_pi_apply j).comp ((hXa t).mono (ℱ.le t)).measurable
  have hMeas (n : ℕ) : AEStronglyMeasurable (A n) P := by
    let F := intervalPushItoTest (ε n)
    exact aestronglyMeasurable_signedStieltjesIntegral P (kL 1) (kU 1)
      (fun t ω => vectorPartial F (Sum.inr 1) (timeSpaceState X t ω)) T (hkL 1) (hkU 1)
      (hXc.mono fun ω hω => ((vectorPartial_continuous F
        (contDiff_intervalPushItoTest (hε n)) (Sum.inr 1)).comp
        (hStateC ω hω)).continuousOn)
      (fun t => Continuous.comp_stronglyMeasurable
        (vectorPartial_continuous F (contDiff_intervalPushItoTest (hε n)) (Sum.inr 1))
        (hStateM t))
      (fun t => (hRa 1 t).mono (ℱ.le t))
  have hEst (n : ℕ) : Integrable (A n) P ∧ (∫ ω, A n ω ∂P) ≤ b := by
    let F := intervalPushItoTest (ε n)
    have hb : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial F (Sum.inr i) (timeSpaceState X t ω)‖ ≤ (2 : ℝ) := by
      filter_upwards [hLive] with ω hw t i
      simpa only [Real.norm_eq_abs] using
        intervalPushItoTest_spatial_partial_abs_le_two (hε n) (timeSpaceState X t ω)
          (hw t).1 (hw t).2.1 (hw t).2.2 i
    obtain ⟨M,hMI,hMZero,hEq⟩ := unitBrownian_ito_fixedTime hB hBa hind hcross hjoint
      X hXa hXc kL kU hkL hkU hkL0 hkU0 hRa hXI F
      (contDiff_intervalPushItoTest (hε n)) 2 (by exact_mod_cast hb) T
    let bound (ω : Ω) := intervalGap X T ω / 4 +
      2 * intervalWallVariation kL kU T ω + 9 * intervalReciprocal X T ω - M ω
    have hBound : A n ≤ᵐ[P] bound := by
      filter_upwards [hEq, hLive, hXc, hb, ae_all_iff.mpr hkL, ae_all_iff.mpr hkU,
        ae_all_iff.mpr hkL0, ae_all_iff.mpr hkU0] with ω hEq' hw hcont hgb hLc hUc hL0 hU0
      let R (i : Fin 3) := signedStieltjesIntegral (kL i) (kU i)
        (fun t p => vectorPartial F (Sum.inr i) (timeSpaceState X t p)) T ω
      let D : ℝ := (1/2 : ℝ) * ∑ i : Fin 3, ∫ u in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial F (Sum.inr i) (Sum.inr i) (timeSpaceState X u.toNNReal ω)
      have hR (i : Fin 3) : |R i| ≤ 2 * kL i ω T + 2 * kU i ω T :=
        (abs_sub _ _).trans (add_le_add
          (stieltjes_Icc_abs_integral_le_two (kL i ω) (hLc i) (hL0 i) T _
            (fun t => by simpa only [← Real.norm_eq_abs] using hgb t i))
          (stieltjes_Icc_abs_integral_le_two (kU i ω) (hUc i) (hU0 i) T _
            (fun t => by simpa only [← Real.norm_eq_abs] using hgb t i)))
      have hD : |D| ≤ 9 * intervalReciprocal X T ω :=
        intervalPushItoTest_generatorIntegral_abs_le (hε n) (fun t => X t ω) hcont hw T
      have hT := intervalPushItoTest_bounds (hε n) (timeSpaceState X T ω)
        (hw T).1 (hw T).2.1 (hw T).2.2
      have h0 := intervalPushItoTest_bounds (hε n) (timeSpaceState X 0 ω)
        (hw 0).1 (hw 0).2.1 (hw 0).2.2
      have hEq'' : F (timeSpaceState X T ω) - F (timeSpaceState X 0 ω) =
          M ω + R 0 + A n ω + R 2 + D := by
        simp only [F, intervalPushItoTest_partial_time (hε n), integral_zero,
          add_zero, Fin.sum_univ_three] at hEq'
        simpa only [R,A,intervalContactTerm,D,F,Fin.sum_univ_three,add_assoc] using hEq'
      have hEnd : F (timeSpaceState X T ω) ≤ intervalGap X T ω / 4 := hT.2
      change A n ω ≤ intervalGap X T ω / 4 +
        2 * (kL 0 ω T + kU 0 ω T + kL 2 ω T + kU 2 ω T) + 9 * intervalReciprocal X T ω - M ω
      linarith only [hEq'', hEnd, h0.1, hR 0, hR 2, hD, neg_abs_le (R 0),
        neg_abs_le (R 2), neg_abs_le D]
    have hBI : Integrable bound P :=
      (((hGap.div_const 4).add (hWalls.const_mul 2)).add (hReciprocal.const_mul 9)).sub hMI
    have hAI : Integrable (A n) P := hBI.mono' (hMeas n) <|
      (hNonneg n).and hBound |>.mono fun ω hω => by
        rw [Real.norm_of_nonneg hω.1]
        exact hω.2
    refine ⟨hAI, (integral_mono_ae hAI hBI hBound).trans_eq ?_⟩
    change (∫ ω, ((((fun p => intervalGap X T p / 4) +
      (fun p => 2 * intervalWallVariation kL kU T p)) +
      (fun p => 9 * intervalReciprocal X T p)) - M) ω ∂P) = b
    dsimp only [b]
    rw [integral_sub' (((hGap.div_const 4).add (hWalls.const_mul 2)).add
        (hReciprocal.const_mul 9)) hMI,
      integral_add' ((hGap.div_const 4).add (hWalls.const_mul 2)) (hReciprocal.const_mul 9),
      integral_add' (hGap.div_const 4) (hWalls.const_mul 2), integral_div,
      integral_const_mul, integral_const_mul, hMZero, sub_zero]
  apply integrable_nonneg_limit_of_integral_le
    (fun n => (hEst n).1) hNonneg ?_ (fun n => (hEst n).2)
  filter_upwards [hLive,hS] with ω hw hs
  obtain ⟨z,l,r,S,hX,hL,hU⟩ := hs
  have hsep (t) : l t < r t := by rw [← (hX t).1, ← (hX t).2.2]; exact (hw t).2.2
  change Tendsto (fun n => A n ω) atTop (𝓝 (kL 1 ω T + kU 1 ω T))
  rw [hL,hU]
  have ht := S.tendsto_intervalPushRegularized_contact hsep T hε hε0
  exact ht.congr' (Eventually.of_forall fun n =>
    (intervalContactTerm_eq X kL kU S hX hL hU (hε n) T).symm)

end InterlacingDiffusions.Stochastic
