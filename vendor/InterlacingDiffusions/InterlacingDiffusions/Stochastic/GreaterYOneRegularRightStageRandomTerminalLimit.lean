module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomCutoff

/-! Eventwise passage to the terminal time for compact tests of the one-wall construction. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.RandomStageConstruction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Ω → Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall y}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ}
  {a b : ℝ → ℝ} {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : RandomStageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G E x)

local notation "κ" => randomClock G E C.gaps
local notation "X" => randomPath G E C.gaps x C.prefixes

local notation "Idx" => (Fin n ⊕ Fin (n+1))

local notation "τ" => G.collisionTime

theorem state_physical_and_interlaces_before_collision :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) < τ ω →
      (∀ i, state C r ω i ∈ insert wall I) ∧
        greaterYInterlaces (fun i => state C r ω (.inl i)) (fun i => state C r ω (.inr i)) ∧
        StrictMono (fun i => state C r ω (.inr i)) := by
  filter_upwards [C.eventually_observe_live] with ω hω r hr
  obtain ⟨j,hj⟩ := (hω r hr).exists
  have he : rawState C j r ω = state C r ω := by
    funext i
    cases i with
    | inl i => exact (hj.2.1 i).1
    | inr i => rfl
  rw [← he]
  have hPhys := rawState_physical_of_le_clock C hj.1.le
  exact ⟨hPhys.1,rawState_interlaces_of_le_clock C hj.1.le,hPhys.2⟩

/-- A bounded positive-delay identity reaches the terminal time with the
same original earlier event. The initial test may be evaluated at a
physical wall or at a moving contact. -/
theorem killedTest_terminal_setIntegral_eq_of_positiveDelay
    (Q : ℝ → (Idx → ℝ) → ℝ) (g : (Idx → ℝ) → ℝ)
    (hQ : ∀ w : Idx → ℝ, (∀ i, w i ∈ insert wall I) →
      ContinuousOn (fun r => Q r w) (Ioi 0))
    (hInitialMeas : ∀ T > 0, AEStronglyMeasurable (fun ω => Q T (Sum.elim x (y ω))) P)
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ ε > 0, ∀ w : Idx → ℝ, (∀ i, w i ∈ insert wall I) →
      greaterYInterlaces (fun i => w (.inl i)) (fun i => w (.inr i)) →
      StrictMono (fun i => w (.inr i)) → ‖Q ε w‖ ≤ M)
    {δ : ℕ → ℝ≥0} (hδ₀ : Tendsto δ atTop (𝓝 0)) (hδ : ∀ j, 0 < δ j)
    (hInit : ∀ w : Idx → ℝ, (∀ i, w i ∈ insert wall I) →
      greaterYInterlaces (fun i => w (.inl i)) (fun i => w (.inr i)) →
      Tendsto (fun j => Q (δ j) w) atTop (𝓝 (g w)))
    (hDelay : ∀ (θ : ℝ) (s t : ℝ≥0), s ≤ t → (t : ℝ) < θ →
      ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      let V := killedTest C (fun v w => Q (θ-v) w)
      Integrable (fun ω => V t ω-V s ω) P ∧
        (∫ ω in A, V t ω-V s ω ∂P) = 0)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let Actual := killedTest C (fun _ => g) t
    let Back := killedTest C (fun _ => Q ((t : ℝ)-s)) s
    Integrable Actual P ∧ Integrable Back P ∧
      (∫ ω in A, Actual ω ∂P) = ∫ ω in A, Back ω ∂P := by
  let ε (j : ℕ) : ℝ := δ j
  let θ (j : ℕ) := (t : ℝ) + ε j
  let V (θ : ℝ) := killedTest C (fun v w => Q (θ-v) w)
  let Actual := killedTest C (fun _ => g) t
  have hε (j : ℕ) : 0 < ε j := NNReal.coe_pos.mpr (hδ j)
  have hεz : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa only [ε,NNReal.coe_zero,Function.comp_def] using
      NNReal.continuous_coe.continuousAt.tendsto.comp hδ₀
  have hθ (j : ℕ) : (t : ℝ) < θ j := lt_add_of_pos_right _ (hε j)
  have hInt (T : ℝ) (v : ℝ≥0) (hv : (v : ℝ) < T) : Integrable (V T v) P := by
    have hTpos : 0 < T := (NNReal.coe_nonneg v).trans_lt hv
    have hb0 : ∀ᵐ ω ∂P, ‖Q T (Sum.elim x (y ω))‖ ≤ M := by
      filter_upwards [state_physical_and_interlaces_before_collision C] with ω hw
      have h0 : (0 : WithTop ℝ≥0) < τ ω :=
        bot_le.trans_lt (C.clock_strict_before_collision 0 ω)
      have hphys := hw 0 h0
      simpa only [state_initial] using hBound T hTpos _ hphys.1 hphys.2.1 hphys.2.2
    have hi0 : Integrable (fun ω => Q T (Sum.elim x (y ω))) P :=
      (integrable_const M).mono' (hInitialMeas T hTpos) hb0
    have h := (hDelay T 0 v zero_le hv univ MeasurableSet.univ).1.add hi0
    apply h.congr
    exact Eventually.of_forall fun ω => by
      change V T v ω - V T 0 ω + Q T (Sum.elim x (y ω)) = V T v ω
      have hz : V T 0 ω = Q T (Sum.elim x (y ω)) := by
        simp only [V,killedTest_zero,NNReal.coe_zero,sub_zero]
      rw [hz,sub_add_cancel]
  have hBound' (v : ℝ≥0) (hv : v ≤ t) (j : ℕ) : ∀ᵐ ω ∂P, ‖V (θ j) v ω‖ ≤ M := by
    filter_upwards [state_physical_and_interlaces_before_collision C] with ω hw
    by_cases h : (v : WithTop ℝ≥0) < τ ω
    · simp only [V,killedTest,ite_eq_left h]
      exact hBound _ (sub_pos.mpr ((NNReal.coe_le_coe.mpr hv).trans_lt (hθ j))) _
        (hw v h).1 (hw v h).2.1 (hw v h).2.2
    · simpa only [V,killedTest,ite_eq_right h,norm_zero] using hM
  have hT : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) t ω) atTop (𝓝 (Actual ω)) := by
    filter_upwards [state_physical_and_interlaces_before_collision C] with ω hw
    by_cases h : (t : WithTop ℝ≥0) < τ ω
    · have he (j : ℕ) : θ j - (t : ℝ) = ε j := by dsimp [θ]; ring
      simpa only [V,Actual,killedTest,ite_eq_left h,he,Function.comp_def] using
        hInit _ (hw t h).1 (hw t h).2.1
    · simpa only [V,Actual,killedTest,ite_eq_right h] using
        (tendsto_const_nhds (x := (0 : ℝ)))
  have hS : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) s ω) atTop (𝓝 (V t s ω)) := by
    filter_upwards [state_physical_and_interlaces_before_collision C] with ω hw
    by_cases h : (s : WithTop ℝ≥0) < τ ω
    · let w := state C s ω
      have hpos : 0 < (t : ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
      have hc : ContinuousOn (fun ε : ℝ => Q ε w) (Ioi 0) := hQ w (hw s h).1
      have htime : Tendsto (fun j => θ j-(s : ℝ)) atTop (𝓝 ((t : ℝ)-s)) := by
        simpa only [θ,add_zero] using
          ((tendsto_const_nhds (x := (t : ℝ))).add hεz).sub_const (s : ℝ)
      simpa only [V,killedTest,ite_eq_left h,w,Function.comp_def] using
        ((hc _ hpos).continuousAt (Ioi_mem_nhds hpos)).tendsto.comp htime
    · simpa only [V,killedTest,ite_eq_right h] using (tendsto_const_nhds (x := (0 : ℝ)))
  change Integrable Actual P ∧ Integrable (V t s) P ∧
    (∫ ω in A, Actual ω ∂P) = ∫ ω in A, V t s ω ∂P
  exact setIntegral_eq_of_dominated_cutoff_limits A (fun j => V (θ j) t) (fun j => V (θ j) s)
    Actual (V t s) (fun _ => M)
    (fun j => (hInt _ _ (hθ j)).aestronglyMeasurable)
    (fun j => (hInt _ _ ((NNReal.coe_lt_coe.mpr hst).trans (hθ j))).aestronglyMeasurable)
    (integrable_const _) (fun j => (hBound' t le_rfl j).and (hBound' s hst.le j)) hT hS
    (fun j => (hDelay _ _ _ hst.le (hθ j) A hA).2)

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.RandomStageConstruction
