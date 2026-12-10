module

public import InterlacingDiffusions.Stochastic.InitialContactExpectedPush
public import InterlacingDiffusions.Stochastic.IntervalPushExpectation

/-! Each genuine delayed push converges to the corresponding classical
push once the two positive-time pushes have been glued. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open InterlacingDiffusions.Reflection
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic

/-- A nonnegative increasing sequence with uniformly bounded integrals
has an almost surely finite pointwise supremum. -/
theorem ae_bounded_of_integral_le_of_ae_monotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (F : ℕ → Ω → ℝ) (hF : ∀ k, Integrable (F k) P)
    (hmon : ∀ᵐ p ∂P, Monotone (fun k => F k p) ∧ ∀ k, 0 ≤ F k p)
    (hE : ∃ C : ℝ, ∀ k, (∫ p, F k p ∂P) ≤ C) :
    ∀ᵐ p ∂P, ∃ C : ℝ, ∀ k, F k p ≤ C := by
  obtain ⟨C,hC⟩ := hE
  let A (k : ℕ) (p : Ω) := ENNReal.ofReal (F k p)
  let U (p : Ω) := ⨆ k, A k p
  have hA (k : ℕ) : AEMeasurable (A k) P := (hF k).aemeasurable.ennreal_ofReal
  have hU : AEMeasurable U P := AEMeasurable.iSup hA
  have hAm : ∀ᵐ p ∂P, Monotone (fun k => A k p) :=
    hmon.mono fun _ h _ _ hl => ENNReal.ofReal_le_ofReal (h.1 hl)
  have hI : ∫⁻ p, U p ∂P ≤ ENNReal.ofReal C := by
    rw [show (∫⁻ p, U p ∂P) = ⨆ k, ∫⁻ p, A k p ∂P from lintegral_iSup' hA hAm]
    apply iSup_le
    intro k
    change (∫⁻ p, ENNReal.ofReal (F k p) ∂P) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hF k) (hmon.mono fun _ h => h.2 k)]
    exact ENNReal.ofReal_le_ofReal (hC k)
  filter_upwards [ae_lt_top' hU (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI),hmon] with p hp hm
  refine ⟨(U p).toReal,fun k => ?_⟩
  have h := ENNReal.toReal_mono hp.ne (le_iSup (fun j => A j p) k)
  simpa only [A,ENNReal.toReal_ofReal (hm.2 k)] using h

theorem tendsto_delayedPushes_of_restarts (D : ClosedWallData)
    (hsep : ∀ t : ℝ≥0, 0 < t → D.lower t < D.upper t)
    (S : TwoWallSolution D.input D.lower D.upper)
    (hS : ∀ a : ℝ≥0, ∀ ha : 0 < a,
      (S.restart a).lowerPush = (D.positiveRestart hsep a ha).lowerPush ∧
      (S.restart a).upperPush = (D.positiveRestart hsep a ha).upperPush)
    (T : ℝ≥0) (hT : 0 < T) :
    Tendsto (fun n => D.delayedLowerPush hsep n T + D.delayedUpperPush hsep n T) atTop
      (𝓝 (S.lowerPush T + S.upperPush T)) := by
  have ha : ∀ᶠ n in atTop, initialContactTime n < T :=
    (tendsto_order.mp initialContactTime_tendsto).2 T hT
  have hl : Tendsto (fun n => S.lowerPush (initialContactTime n)) atTop (𝓝 (S.lowerPush 0)) :=
    S.continuous_lower.continuousAt.tendsto.comp initialContactTime_tendsto
  have hu : Tendsto (fun n => S.upperPush (initialContactTime n)) atTop (𝓝 (S.upperPush 0)) :=
    S.continuous_upper.continuousAt.tendsto.comp initialContactTime_tendsto
  have hl' : Tendsto (fun n => S.lowerPush T - S.lowerPush (initialContactTime n)) atTop
      (𝓝 (S.lowerPush T - S.lowerPush 0)) := tendsto_const_nhds.sub hl
  have hu' : Tendsto (fun n => S.upperPush T - S.upperPush (initialContactTime n)) atTop
      (𝓝 (S.upperPush T - S.upperPush 0)) := tendsto_const_nhds.sub hu
  have ht := hl'.add hu'
  rw [S.lower_zero,S.upper_zero,sub_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [ha] with n hn
  let a := initialContactTime n
  have hh := hS a (initialContactTime_pos n)
  change (S.lowerPush T-S.lowerPush a) + (S.upperPush T-S.upperPush a) =
    (D.positiveRestart hsep a (initialContactTime_pos n)).lowerPush (T-a) +
      (D.positiveRestart hsep a (initialContactTime_pos n)).upperPush (T-a)
  rw [← hh.1,← hh.2]
  change _ = (S.lowerPush (a+(T-a))-S.lowerPush a) + (S.upperPush (a+(T-a))-S.upperPush a)
  rw [add_tsub_cancel_of_le hn.le]


/-- Almost-sure classical pushes with integrable total variation at the
chosen horizon. The individual processes agree with the genuine separated
restart regulators. -/
structure IntegrableInitialContactPushes {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ClosedWallData) (T : ℝ≥0) where
  lower : Ω → StieltjesFunction ℝ≥0
  upper : Ω → StieltjesFunction ℝ≥0
  continuous_lower : ∀ ω, Continuous (lower ω)
  continuous_upper : ∀ ω, Continuous (upper ω)
  lower_zero : ∀ ω, lower ω 0 = 0
  upper_zero : ∀ ω, upper ω 0 = 0
  total_measurable : ∀ t, AEStronglyMeasurable (fun ω => lower ω t + upper ω t) P
  total_integrable : Integrable (fun ω => lower ω T + upper ω T) P
  solution : ∀ᵐ ω ∂P, ∃ S : TwoWallSolution (D ω).input (D ω).lower (D ω).upper,
    S.path = closedWallMap (D ω) ∧ S.lowerPush = lower ω ∧ S.upperPush = upper ω ∧
    ∃ hsep : ∀ t : ℝ≥0, 0 < t → (D ω).lower t < (D ω).upper t,
      ∀ a : ℝ≥0, ∀ ha : 0 < a,
        (S.restart a).lowerPush = ((D ω).positiveRestart hsep a ha).lowerPush ∧
        (S.restart a).upperPush = ((D ω).positiveRestart hsep a ha).upperPush

set_option maxHeartbeats 1200000 in
theorem exists_integrableInitialContactPushes_of_ae_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (D : Ω → ClosedWallData) (T : ℝ≥0) (hT : 0 < T)
    (A : ℝ≥0 → ℕ → Ω → ℝ)
    (hD : ∀ᵐ ω ∂P, ∃ hsep : ∀ t : ℝ≥0, 0 < t → (D ω).lower t < (D ω).upper t,
      ∀ t n, A t n ω = (D ω).delayedLowerPush hsep n t + (D ω).delayedUpperPush hsep n t)
    (hM : ∀ t n, AEStronglyMeasurable (A t n) P)
    (hI : ∀ n, Integrable (A T n) P)
    (hBound : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, A T n ω ≤ M)
    (C : ℝ) (hE : ∀ n, (∫ ω, A T n ω ∂P) ≤ C) :
    Nonempty (IntegrableInitialContactPushes P D T) := by
  classical
  let Good (ω : Ω) (S : TwoWallSolution (D ω).input (D ω).lower (D ω).upper) :=
    S.path = closedWallMap (D ω) ∧
      ∃ hsep : ∀ t : ℝ≥0, 0 < t → (D ω).lower t < (D ω).upper t,
        ∀ a : ℝ≥0, ∀ ha : 0 < a,
          (S.restart a).lowerPush = ((D ω).positiveRestart hsep a ha).lowerPush ∧
          (S.restart a).upperPush = ((D ω).positiveRestart hsep a ha).upperPush
  have hGood : ∀ᵐ ω ∂P, ∃ S, Good ω S :=
    ae_exists_twoWallSolution_of_ae_bounded_delayedTotal D T hT (A T)
      (hD.mono fun _ ⟨hs,he⟩ => ⟨hs,he T⟩) hBound
  let Z : StieltjesFunction ℝ≥0 := ⟨fun _ => 0,fun _ _ _ => le_rfl,fun _ => continuousWithinAt_const⟩
  let L (ω : Ω) : StieltjesFunction ℝ≥0 :=
    if h : ∃ S, Good ω S then h.choose.lowerPush else Z
  let U (ω : Ω) : StieltjesFunction ℝ≥0 :=
    if h : ∃ S, Good ω S then h.choose.upperPush else Z
  have hLc (ω : Ω) : Continuous (L ω) := by
    dsimp only [L]
    split
    · expose_names
      exact h.choose.continuous_lower
    · exact continuous_const
  have hUc (ω : Ω) : Continuous (U ω) := by
    dsimp only [U]
    split
    · expose_names
      exact h.choose.continuous_upper
    · exact continuous_const
  have hLz (ω : Ω) : L ω 0 = 0 := by
    dsimp only [L]
    split
    · expose_names
      exact h.choose.lower_zero
    · rfl
  have hUz (ω : Ω) : U ω 0 = 0 := by
    dsimp only [U]
    split
    · expose_names
      exact h.choose.upper_zero
    · rfl
  have hSU : ∀ᵐ ω ∂P, ∃ S, Good ω S ∧ S.lowerPush = L ω ∧ S.upperPush = U ω := by
    filter_upwards [hGood] with ω hω
    refine ⟨hω.choose,hω.choose_spec,?_,?_⟩
    · simp [L,hω]
    · simp [U,hω]
  have hlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun n => A t n ω) atTop (𝓝 (L ω t+U ω t)) := by
    filter_upwards [hD,hSU] with ω hω hS
    obtain ⟨hs,he⟩ := hω
    obtain ⟨S,⟨_,hs',hRE⟩,hl,hu⟩ := hS
    by_cases ht : t = 0
    · subst t
      have hz (n : ℕ) : A 0 n ω = 0 := by rw [he]; simp
      simp only [hz,hLz,hUz,add_zero]
      exact tendsto_const_nhds
    · have htp : 0 < t := pos_iff_ne_zero.mpr ht
      have h := tendsto_delayedPushes_of_restarts (D ω) hs' S hRE t htp
      rw [hl,hu] at h
      exact h.congr' (Eventually.of_forall fun n => (he t n).symm)
  have hNonneg (n : ℕ) : 0 ≤ᵐ[P] A T n :=
    (ae_delayedTotal_monotone_nonneg D T (A T) (hD.mono fun _ ⟨hs,he⟩ => ⟨hs,he T⟩)).mono
      fun _ h => h.2 n
  refine ⟨⟨L,U,hLc,hUc,hLz,hUz,fun t => aestronglyMeasurable_of_tendsto_ae atTop (hM t) (hlim t),
    (integrable_nonneg_limit_of_integral_le hI hNonneg (hlim T) hE).1,?_⟩⟩
  exact hSU.mono fun _ ⟨S,⟨hP,hR⟩,hL,hU⟩ => ⟨S,hP,hL,hU,hR⟩

end InterlacingDiffusions.Stochastic
