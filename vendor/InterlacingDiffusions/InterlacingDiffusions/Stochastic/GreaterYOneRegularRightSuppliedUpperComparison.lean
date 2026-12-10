module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightSuppliedLowerPath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairKilledLaw

/-! On the same physical lower clock, pathwise uniqueness identifies
both actual upper pushes at their adjacent moving walls. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (C : SourceConstruction B hB ℱ hBa hind a b d I wall x y)
  (S : SuppliedRightReflectedGreaterY P B hB ℱ hBa hind a b d I wall x y)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)

local notation "E" => C.exhaustion
local notation "δ" => C.upper.delta
local notation "T" => scalarInteriorHorizon
local notation "G" => C.lowerRow
local notation "κ" => fun j => clock G (δ j) ((E).cutoff j) (T j)
local notation "lo" => fun j => lower G (δ j) ((E).cutoff j) (T j)
local notation "hi" => fun j => upper G (δ j) ((E).cutoff j) (T j)
local notation "Ξ" => InterlacingWallIndices.greaterY n

include R D hb in
/-- The actual supplied upper prefix and both its regulators agree with
those of the constructed equations through each common closed cutoff. -/
theorem suppliedRightUpperPrefix_agrees (j : ℕ)
    (hStage : ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ κ j ω, S.lower t ω = (G).path t ω) :
    ∃ U : SuppliedRankedReflectedPrefix P (fun i => B (.inl i)) (fun i => hB (.inl i))
      ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun z => Real.sqrt (2*a z)) b
      Ξ S.upper S.lower (κ j),
      ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
        (U.equation i).path t ω = ((C.upper.prefixes j).equation i).path t ω ∧
        (U.equation i).lowerPush ω t = ((C.upper.prefixes j).equation i).lowerPush ω t ∧
        (U.equation i).upperPush ω t = ((C.upper.prefixes j).equation i).upperPush ω t := by
  have hc := clock_isStoppingTime G (δ j) ((E).cutoff j) (T j)
  obtain ⟨U⟩ := S.upper_prefix (κ j) hc ⟨T j,clock_le_horizon G _ _ _⟩
    (hStage.mono fun _ h => h.1)
  refine ⟨U,?_⟩
  have hLo (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : Fin n) :
      lo j i ω t = (G).path t ω i.castSucc := by
    change walls G (δ j) ((E).cutoff j) (T j) t ω i.castSucc = _
    rw [walls_eq_path G _ _ _ ω t ht]
  have hHi (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : Fin n) :
      hi j i ω t = (G).path t ω i.succ := by
    change walls G (δ j) ((E).cutoff j) (T j) t ω i.succ = _
    rw [walls_eq_path G _ _ _ ω t ht]
  have hBounds (i : Fin n) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      lo j i ω t ≤ (U.equation i).path t ω ∧ (U.equation i).path t ω ≤ hi j i ω t := by
    filter_upwards [hStage,U.path_eq,S.interlaces] with ω hL hPath hI t ht
    have h := hI t ((WithTop.coe_le_coe.mpr ht).trans_lt hL.1) i
    rw [hPath t ht i,hLo ω t ht i,hHi ω t ht i,← hL.2 t ht]
    exact h
  have hLP (i : Fin n) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).lowerPush ω).measure.restrict (Iic (κ j ω)),
      (U.equation i).path t ω = lo j i ω t := by
    filter_upwards [hStage,U.path_eq,U.lower_rank i] with ω hL hPath hRank
    filter_upwards [hRank,ae_restrict_mem measurableSet_Iic] with t ht htC
    obtain ⟨k,hk,hEq⟩ := ht
    have hki : i.castSucc = k := Option.some.inj hk
    rw [← hki] at hEq
    rw [hPath t htC i,hLo ω t htC i,← hL.2 t htC]
    exact hEq
  have hUP (i : Fin n) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).upperPush ω).measure.restrict (Iic (κ j ω)),
      (U.equation i).path t ω = hi j i ω t := by
    filter_upwards [hStage,U.path_eq,U.upper_rank i] with ω hL hPath hRank
    filter_upwards [hRank,ae_restrict_mem measurableSet_Iic] with t ht htC
    obtain ⟨k,hk,hEq⟩ := ht
    have hki : i.succ = k := Option.some.inj hk
    rw [← hki] at hEq
    rw [hPath t htC i,hHi ω t htC i,← hL.2 t htC]
    exact hEq
  obtain ⟨K,hbC,_,hN⟩ := exists_closed_coefficients R D E j Lb hb
  have hSide : ∀ z ∈ I, z < wall := fun _ hz => (E).strict_side_of_mem R.ordConnected D.endpoint_outside hz
  have hLeft (ω : Ω) (i : Fin (n+1)) : (E).cutoff j ≤ y i := ((C.lowerFamily i).initial_gap j ω).le
  have hVD (i : Fin n) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, (U.equation i).path t ω ∈ Icc ((E).cutoff j) wall := by
    filter_upwards [hBounds i] with ω h t ht
    have hD (i' : Fin (n+1)) := domain_through G (C.upper.delta_pos j) (fun _ => C.upper.gap j) hLeft
      hSide _ ω t ht i'
    obtain ⟨hL,hU⟩ := h t ht
    rw [hLo ω t ht i] at hL
    rw [hHi ω t ht i] at hU
    exact ⟨(hD i.castSucc).1.trans hL,hU.trans (hD i.succ).2⟩
  have hEach (i : Fin n) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      (U.equation i).path t ω = ((C.upper.prefixes j).equation i).path t ω ∧
      (U.equation i).lowerPush ω t = ((C.upper.prefixes j).equation i).lowerPush ω t ∧
      (U.equation i).upperPush ω t = ((C.upper.prefixes j).equation i).upperPush ω t := by
    let V := (U.equation i).restrictPrefixWithSupport (κ j) (Eventually.of_forall fun _ => le_rfl)
      (lo j i) (hi j i) ((hBounds i).mono fun _ h t ht => (h t ht).1)
      ((hBounds i).mono fun _ h t ht => (h t ht).2) (hLP i) (hUP i)
    let W := C.upper.upperPrefix j i
    have h₀ : V.path 0 =ᵐ[P] W.path 0 := by
      filter_upwards [U.path_eq,S.upper_initial] with ω hp hx
      change (U.equation i).path 0 ω = ((C.upper.prefixes j).equation i).path 0 ω
      rw [hp 0 bot_le i,hx i,(C.upper.prefixes j).initial i ω]
    have hDom : ∀ᵐ ω ∂P, ∀ t, t ≤ κ j ω → W.path t ω ∈ Icc ((E).cutoff j) wall :=
      Eventually.of_forall fun ω t _ => (C.upper.prefixes j).domain i ω t
    have hGap : ∀ᵐ ω ∂P, ∀ t, t ≤ κ j ω → lo j i ω t < hi j i ω t := by
      apply Eventually.of_forall
      intro ω t ht
      rw [hLo ω t ht i,hHi ω t ht i]
      exact strictMono_through G (C.upper.delta_pos j) (fun _ => C.upper.gap j) _ ω t ht i.castSucc_lt_succ
    exact V.path_push_unique_of_contact W (sensor_adapted G (δ j) ((E).cutoff j))
      (Eventually.of_forall (sensor_continuous G (δ j) ((E).cutoff j))) scalarLinearYWModulus K
      (fun z hz z' hz' _ => hN z hz z' hz') (hVD i) hDom Lb hbC h₀ hGap
  filter_upwards [ae_all_iff.mpr hEach] with ω h t ht i
  exact h i t ht

include R D hb in
/-- The complete supplied predeath pair agrees with the constructed pair
on the original basis. The supplied lifetime is the first physical lower
collision. -/
theorem suppliedRightReflectedGreaterY_agrees_with_construction
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (Ld : ℝ≥0) (hd : LipschitzOnWith Ld d I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N) :
    S.lifetime =ᵐ[P] (G).collisionTime ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < (G).collisionTime ω → S.observation t ω = C.upper.pairObservation t ω := by
  have hLower := suppliedRightLowerStages_agree C S Rd Dd Ld hd hNull
  have hLife := suppliedRightLower_lifetime_and_path_of_stages C S hLower
  refine ⟨hLife.mono fun _ h => h.1,?_⟩
  have hUpper (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
      S.upper t ω i = ((C.upper.prefixes j).equation i).path t ω := by
    obtain ⟨U,hU⟩ := suppliedRightUpperPrefix_agrees C S R D Lb hb j (hLower j)
    filter_upwards [hU,U.path_eq] with ω he hu t ht i
    exact (hu t ht i).symm.trans (he t ht i).1
  filter_upwards [ae_all_iff.mpr hUpper,C.upper.patch,hLife] with ω hu hp hl t ht
  have ht' : (t : WithTop ℝ≥0) < lifetime G E δ ω := ht.trans_eq (C.upper.lifetime_eq_collision ω).symm
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G E δ ω t).mp ht'
  exact Prod.ext (funext fun i => (hu j t hj.le i).trans (hp j t hj.le i).1) (hl.2 t ht)

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
