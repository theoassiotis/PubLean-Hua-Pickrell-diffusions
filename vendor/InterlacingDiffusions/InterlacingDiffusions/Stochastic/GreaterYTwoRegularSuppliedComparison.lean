module

public import InterlacingDiffusions.Stochastic.GreaterYTwoRegularSuppliedLowerComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularPairKilledLaw

/-! The original supplied pair and both actual upper pushes agree with
its physical two-regular reference on the same Brownian basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (S : SuppliedGreaterYTwoRegular P B hB ℱ hBa hind a b d l u x y)
  (G : PhysicalReflectedLowerRow P n (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a d l u y)
  (C : StageConstruction (b := b) (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G x)

local notation "δ" => C.delta
local notation "T" => scalarInteriorHorizon
local notation "κ" => fun j => clock G (δ j) (T j)

/-- The compact gap cutoffs exhaust the entire supplied and constructed
live segment, so the first collision and lower path agree. -/
theorem suppliedGreaterYTwoRegular_lower_lifetime_and_path
    (hStages : ∀ j, ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < S.lifetime ω ∧ ∀ t ≤ κ j ω, S.lower t ω = G.path t ω) :
    ∀ᵐ ω ∂P, S.lifetime ω = G.collisionTime ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.collisionTime ω → S.lower t ω = G.path t ω := by
  filter_upwards [S.lower_live,ae_all_iff.mpr hStages] with ω hLive hStage
  have hLifeRef (ω : Ω) : lifetime G δ ω = G.collisionTime ω :=
    lifetime_eq_collisionTime G δ C.delta_pos C.delta_zero C.gap ω
  have hCover (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < S.lifetime ω) : ∃ j, t < κ j ω := by
    have hLive' (s : ℝ≥0) (hs : s ≤ t) := hLive s ((WithTop.coe_le_coe.mpr hs).trans_lt ht)
    have hCont : ContinuousOn (S.lower · ω) (Icc 0 t) := fun s hs => (hLive' s hs.2).2.2.continuousWithinAt
    have hGap := eventually_gapParameter_le_liveGaps (S.lower · ω) hCont
      (fun s hs => (hLive' s hs).2.1) C.delta_zero
    obtain ⟨m,hm⟩ := scalarInteriorHorizon_covers t
    have hTime : ∀ᶠ j : ℕ in atTop, t < T j :=
      (eventually_ge_atTop m).mono fun j hj => hm.trans_le (scalarInteriorHorizon_monotone hj)
    obtain ⟨j,hGaps,hCap⟩ := (hGap.and hTime).exists
    refine ⟨j,?_⟩
    by_contra! hbad
    let r := κ j ω
    have hq := interlacingGapControl_process ℱ (δ j) G.path G.adapted G.continuous
    have hTouch := boundedClosedExitTime_touch (interlacingGapSensor (δ j) G.path) (T j) ω
      (hq.2.2.2 ω) (hbad.trans_lt hCap)
    have hs : 0 < interlacingGapSensor (δ j) G.path r ω := by
      change 0 < 1 - adjacentGapControl (δ j) (G.path r ω)
      rw [← (hStage j).2 r le_rfl,(adjacentGapControl_properties (δ j) (C.delta_pos j) _).2.1
        (fun i => hGaps i r hbad),sub_zero]
      exact zero_lt_one
    exact (not_le_of_gt hs) hTouch
  have hGe : lifetime G δ ω ≤ S.lifetime ω := iSup_le fun j => (hStage j).1.le
  have hLife : S.lifetime ω = lifetime G δ ω := by
    apply le_antisymm _ hGe
    by_contra! hbad
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hbad)
    obtain ⟨j,hj⟩ := hCover r (hr.trans_lt hbad)
    have hl := (lt_lifetime_iff G δ ω r).mpr ⟨j,hj⟩
    exact (lt_irrefl _) (hl.trans_eq hr.symm)
  have he := hLife.trans (hLifeRef ω)
  refine ⟨he,fun t ht => ?_⟩
  obtain ⟨j,hj⟩ := hCover t (ht.trans_eq he.symm)
  exact (hStage j).2 t hj.le

/-- The supplied two-regular pair agrees before its exact first lower
collision. Each upper comparison uses both actual moving constraints. -/
theorem suppliedGreaterYTwoRegular_agrees_with_construction
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb Ld : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u)) (hd : LipschitzOnWith Ld d (Icc l u))
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N) :
    S.lifetime =ᵐ[P] G.collisionTime ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < G.collisionTime ω → S.observation t ω = pairObservation C t ω := by
  obtain ⟨K,_,_,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dl Du Lb hb
  have hLower := suppliedGreaterYTwoRegular_lower_stages_agree S G C hlu Ld K hd hN hNull
  have hLife := suppliedGreaterYTwoRegular_lower_lifetime_and_path S G C hLower
  refine ⟨hLife.mono fun _ h => h.1,?_⟩
  have hUpper (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i, S.upper t ω i = rawX G δ x C.prefixes j t ω i := by
    have hStage := hLower j
    obtain ⟨V⟩ := S.upper_prefix (κ j) (clock_isStoppingTime G (δ j) (T j))
      ⟨T j,clock_le_horizon G _ _⟩ (hStage.mono fun _ h => h.1)
    let V' : TwoRegularJointStage.SuppliedTwoRegularRankedReflectedPrefix P _ _ ℱ _ _
        (fun z => Real.sqrt (2*a z)) b (InterlacingWallIndices.greaterY n) l u S.upper G.path (κ j) := {
      lower := V.lower
      upper := V.upper
      equation := V.equation
      path_eq := V.path_eq
      lower_support := fun i => by
        filter_upwards [hStage,V.lower_support i] with ω hs hV
        filter_upwards [hV,ae_restrict_mem (μ := (V.equation i).lowerPush ω |>.measure)
          measurableSet_Iic] with t ht hκ
        rw [← hs.2 t hκ]
        exact ht
      upper_support := fun i => by
        filter_upwards [hStage,V.upper_support i] with ω hs hV
        filter_upwards [hV,ae_restrict_mem (μ := (V.equation i).upperPush ω |>.measure)
          measurableSet_Iic] with t ht hκ
        rw [← hs.2 t hκ]
        exact ht }
    have hInc : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, greaterYInterlaces (S.upper t ω) (G.path t ω) := by
      filter_upwards [S.interlaces,hStage] with ω hI hL t ht
      rw [← hL.2 t ht]
      exact hI t ((WithTop.coe_le_coe.mpr ht).trans_lt hL.1)
    exact (StageConstruction.supplied_upper_prefix_agreement G C R hlu Dl Du Lb hb j V' S.upper_initial hInc).mono
      fun _ h t ht i => (h t ht i).1.symm
  filter_upwards [ae_all_iff.mpr hUpper,C.patch,hLife] with ω hs hp hl t ht
  have hEq : lifetime G δ ω = G.collisionTime ω := lifetime_eq_collisionTime G δ C.delta_pos C.delta_zero C.gap ω
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G δ ω t).mp (ht.trans_eq hEq.symm)
  exact Prod.ext (funext fun i => (hs j t hj.le i).trans (hp j t hj.le i).1) (hl.2 t ht)

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
