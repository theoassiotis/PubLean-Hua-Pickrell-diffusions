module

public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapTerminal
public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapCutoffCollapse
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularAmbientBlockKernel

/-! Remove the backward time delay on the actual random physical
greater-Y process. Bounds are for signed tests on the closed carrier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage
open ScalarStartLaw
open GreaterYRegularCompactStage (observationSet)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  {G : EqualFiniteMixedRandomStage.LowerFamily P YB hYB ℱ hYBa hindY a d l u y}
  {J : EqualRegularLeftStage.RandomStageGaps ℱ y} {ξ : Fin n → Ω → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G J ξ)

local notation "Idx" => Fin n ⊕ Fin (n+1)
local notation "K" => Icc l u
local notation "τ" => reflectedFirstCollisionTime G.path
local notation "Live" => greaterYTwoRegularLiveState n l u

include C in
theorem collision_pos (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, 0 < τ ω := by
  filter_upwards [C.lower_regular] with ω hreg
  have h := (lt_reflectedFirstCollisionTime_iff_of_continuous G.path 0 ω hreg.1).mpr
    (fun ⟨r,hr,hn⟩ => hn (by
      have hz : r = 0 := le_antisymm hr bot_le
      rw [hz,G.path_initial]
      exact (hy ω).injective))
  simpa only [WithTop.coe_zero] using h

/-- The physical closed state and strict autonomous rank survive
simultaneously before the original collision. -/
theorem live_state_mem_twoRegular (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < τ ω → state C v ω ∈ Live := by
  filter_upwards [C.eventually_observe_live,C.lower_patch,C.lower_regular] with ω hw hP hReg v hv
  obtain ⟨j,hj,hX,_⟩ := (hw v hv).exists
  have hEq : rawState C j (min v (clock G J j ω)) ω = state C v ω := by
    funext i
    cases i with
    | inl i => exact congrFun hX i
    | inr i =>
      rw [min_eq_left hj.le]
      exact congrFun (hP j v (hj.le.trans (clock_le_horizon G J j ω))).symm i
  have hObs := capped_state_mem_observationSet C v v le_rfl j ω
  rw [hEq,min_eq_left hj.le] at hObs
  have hOrd : StrictMono (G.path v ω) :=
    strictMono_of_no_collision (fun r => G.path r ω) hReg.1
      ((G.path_initial ω).symm ▸ hy ω) v (fun r hr => by
        by_contra hbad
        exact ((lt_reflectedFirstCollisionTime_iff_of_continuous G.path v ω hReg.1).mp hv) ⟨r,hr,hbad⟩)
  exact ⟨hObs.2,hOrd,mem_univ_pi.mp hObs.1.2⟩

/-- A uniform bound for a fixed signed product test suffices to remove
the remaining-time offset before positivity of the determinant is known. -/
theorem killedTest_terminal_setIntegral_eq_of_positiveDelay
    (Q : ℝ → (Idx → ℝ) → ℝ) (g : (Idx → ℝ) → ℝ) (good : Set (Idx → ℝ))
    (hQ : ContinuousOn (uncurry Q) (Ioi 0 ×ˢ (univ.pi fun _ : Idx => K)))
        (hLive : ∀ᵐ ω ∂P, ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < τ ω → state C v ω ∈ Live)
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ ε > 0, ∀ w : Idx → ℝ, (∀ i, w i ∈ K) → ‖Q ε w‖ ≤ M)
    {δ : ℕ → ℝ≥0} (hδ₀ : Tendsto δ atTop (𝓝 0)) (hδ : ∀ j, 0 < δ j)
    (hInit : ∀ w ∈ good, Tendsto (fun j => Q (δ j) w) atTop (𝓝 (g w)))
    (hInt : ∀ (θ : ℝ) (v : ℝ≥0), (v : ℝ) < θ →
      Integrable (killedTest C (fun r w => Q (θ-r) w) v) P)
    (hDelay : ∀ (θ : ℝ) (s t : ℝ≥0), s ≤ t → (t : ℝ) < θ →
      ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      let V := killedTest C (fun v w => Q (θ-v) w)
      (∫ ω in A, V t ω-V s ω ∂P) = 0)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hGood : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → state C t ω ∈ good) :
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
  have hBound' (v : ℝ≥0) (hv : v ≤ t) (j : ℕ) : ∀ᵐ ω ∂P, ‖V (θ j) v ω‖ ≤ M := by
    filter_upwards [hLive] with ω hw
    by_cases h : (v : WithTop ℝ≥0) < τ ω
    · simp only [V,killedTest,ite_eq_left h]
      exact hBound _ (sub_pos.mpr ((NNReal.coe_le_coe.mpr hv).trans_lt (hθ j))) _
        (hw v h).2.2
    · simpa only [V,killedTest,ite_eq_right h,norm_zero] using hM
  have hT : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) t ω) atTop (𝓝 (Actual ω)) := by
    filter_upwards [hGood] with ω hw
    by_cases h : (t : WithTop ℝ≥0) < τ ω
    · have he (j : ℕ) : θ j - (t : ℝ) = ε j := by dsimp [θ]; ring
      simpa only [V,Actual,killedTest,ite_eq_left h,he,Function.comp_def] using
        hInit _ (hw h)
    · simpa only [V,Actual,killedTest,ite_eq_right h] using
        (tendsto_const_nhds (x := (0 : ℝ)))
  have hS : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) s ω) atTop (𝓝 (V t s ω)) := by
    filter_upwards [hLive] with ω hw
    by_cases h : (s : WithTop ℝ≥0) < τ ω
    · let w := state C s ω
      have hpos : 0 < (t : ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
      have hc : ContinuousOn (fun ε : ℝ => Q ε w) (Ioi 0) := by
        exact hQ.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun ε he => ⟨he,mem_univ_pi.mpr (hw s h).2.2⟩)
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
    (fun j => (hDelay _ _ _ hst.le (hθ j) A hA))

end InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage
