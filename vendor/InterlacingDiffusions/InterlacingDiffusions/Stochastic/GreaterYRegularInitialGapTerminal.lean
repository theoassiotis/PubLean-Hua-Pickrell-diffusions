module

public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapLivePrefix
public import InterlacingDiffusions.Stochastic.GreaterYRegularLiveContact
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes

/-! Strict positive-time support of the actual random-start greater-Y
paths, including both physical lower reflectors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 950000

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage.StageConstruction
open GreaterYRegularInitialGapStage ScalarStartLaw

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


variable (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G J ξ)

local notation "κ" => (fun j => clock G J j)
local notation "X" => GreaterYRegularInitialGapStage.path G J ξ C.prefixes
local notation "I" => Ioo l u
local notation "Box" => Icc l u
local notation "τ" => reflectedFirstCollisionTime G.path

/-- The actual random positions on the original completed basis. -/
def pairObservation (t : ℝ≥0) (ω : Ω) : (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  (X t ω,G.path t ω)

theorem pairObservation_adapted : StronglyAdapted ℱ C.pairObservation :=
  fun t => (path_adapted G J ξ C.prefixes t).prodMk (G.path_adapted t)

theorem pairObservation_initial (ω : Ω) :
    C.pairObservation 0 ω = ((fun i => ξ i ω),y ω) :=
  Prod.ext (path_initial G J ξ C.prefixes ω) (G.path_initial ω)

theorem pairObservation_continuousAt_before_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => C.pairObservation s ω) t := by
  filter_upwards [C.path_push_continuousAt_before_collision,C.lower_regular] with ω hp hy t ht
  exact (hp t ht).1.prodMk hy.1.continuousAt

variable {b₀ : ℝ → ℝ} (E : ScalarTwoRegularExtension a b₀ l u) (hlu : l < u)
  (hb : ContinuousOn b (Icc l u)) (hd : ContinuousOn d (Icc l u))
  (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)

include E hlu hb hd hInd in
/-- A fixed positive-time observation on each actual selected stage
strictly separates all adjacent coordinates and all physical endpoints. -/
theorem ae_stage_strictRank (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω →
      Sum.elim (fun i => ((C.prefixes j).equation i).path t ω) (G.raw j t ω) ∈
        rankedInteriorTerminal (greaterYFlowRankEquiv n) I := by
  obtain ⟨_,hσ,hσpos,f,hf,hNorm⟩ := scalarTwoRegularUnitNoise_data E
  have hX (i : Fin n) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (C.upperPrefix j i).path s ω ∈ Box :=
    Eventually.of_forall fun ω s _ => (C.prefixes j).domain i ω s
  have hPair (i : Fin n) (k : Fin (n+1)) :=
    (C.upperPrefix j i).fixedTime_reflectedWallContact_null_of_C2
      (G j k).equation (hInd i k) hlu Subset.rfl f hf hb hd hσ hσpos hNorm (hX i) ht
  have hW (k : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, stoppedWall G J j k ω s = (G j k).equation.path s ω := by
    exact Eventually.of_forall fun ω s hs => by
      change G.raw j (min s (κ j ω)) ω k = G.raw j s ω k
      rw [min_eq_left hs]
  have hL (i : Fin n) : ∀ᵐ ω ∂P,
      ¬(t ≤ κ j ω ∧ t ≤ scalarInteriorHorizon j ∧
        stoppedWall G J j i.castSucc ω t < stoppedWall G J j i.succ ω t ∧
        ((C.prefixes j).equation i).path t ω = G.raw j t ω i.castSucc) := by
    apply ae_iff.mpr
    simpa only [not_not,EqualFiniteMixedRandomStage.LowerFamily.raw,upperPrefix,ReflectedPrefixEquation.restrictPrefix,
      ReflectedPrefixEquation.restrictPrefixOfContact] using (hPair i i.castSucc).1
        ((hW i.castSucc).mono fun _ hw s hs _ => hw s hs)
  have hU (i : Fin n) : ∀ᵐ ω ∂P,
      ¬(t ≤ κ j ω ∧ t ≤ scalarInteriorHorizon j ∧
        stoppedWall G J j i.castSucc ω t < stoppedWall G J j i.succ ω t ∧
        ((C.prefixes j).equation i).path t ω = G.raw j t ω i.succ) := by
    apply ae_iff.mpr
    simpa only [not_not,EqualFiniteMixedRandomStage.LowerFamily.raw,upperPrefix,ReflectedPrefixEquation.restrictPrefix,
      ReflectedPrefixEquation.restrictPrefixOfContact] using (hPair i i.succ).2
        ((hW i.succ).mono fun _ hw s hs _ => hw s hs)
  have hAtom (k : Fin (n+1)) (e : ℝ) :
      ∀ᵐ ω ∂P, ¬(t ≤ scalarInteriorHorizon j ∧ G.raw j t ω k = e) :=
    ae_iff.mpr (by simpa only [not_not,EqualFiniteMixedRandomStage.LowerFamily.raw] using
      (G j k).equation.fixedTime_null_of_C2_unitNoise f hf hd hσ hσpos hNorm hlu ht e)
  filter_upwards [ae_all_iff.mpr hL,ae_all_iff.mpr hU,ae_all_iff.mpr (fun k => hAtom k l),
    ae_all_iff.mpr (fun k => hAtom k u),ae_all_iff.mpr hW] with ω hl hu hal hau hw htω
  have htT := htω.trans (clock_le_horizon G J j ω)
  have hY (k : Fin (n+1)) : G.raw j t ω k ∈ I := by
    have hm := G.raw_mem j ω t k
    exact ⟨lt_of_le_of_ne hm.1 (fun he => hal k ⟨htT,he.symm⟩),
      lt_of_le_of_ne hm.2 (fun he => hau k ⟨htT,he⟩)⟩
  let xp (i : Fin n) := ((C.prefixes j).equation i).path t ω
  have hi (i : Fin n) : G.raw j t ω i.castSucc < xp i ∧ xp i < G.raw j t ω i.succ := by
    have hB := (C.prefixes j).bounds i ω t
    rw [min_eq_left htT,hw i.castSucc t htω,hw i.succ t htω] at hB
    have hSep := stoppedWalls_separated G J j i ω t
    exact ⟨lt_of_le_of_ne hB.1 (fun he => hl i ⟨htω,htT,hSep,he.symm⟩),
      lt_of_le_of_ne hB.2 (fun he => hu i ⟨htω,htT,hSep,he⟩)⟩
  refine ⟨strictMono_greaterYFlowRankEquiv _ _ hi,fun k => ?_⟩
  rcases he : greaterYFlowRankEquiv n k with i | i
  · simpa only [Function.comp_apply,he,Sum.elim_inl] using
      (show xp i ∈ I from ⟨(hY i.castSucc).1.trans (hi i).1,(hi i).2.trans (hY i.succ).2⟩)
  · simpa only [Function.comp_apply,he,Sum.elim_inr] using hY i

include E hlu hb hd hInd in
/-- Survival of the original lower row is the only killing test
in the strict ranked deterministic-time law. -/
theorem ae_live_strictRank {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      Sum.elim (C.pairObservation t ω).1 (C.pairObservation t ω).2 ∈
        rankedInteriorTerminal (greaterYFlowRankEquiv n) I := by
  filter_upwards [ae_all_iff.mpr (fun j => C.ae_stage_strictRank E hlu hb hd hInd j ht),
    C.patch,C.lower_patch,C.lifetime_ae_eq_collisionTime] with ω hs hp hl he hτ
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G J ω t).mp (he ▸ hτ)
  have hx : (fun i => ((C.prefixes j).equation i).path t ω) = X t ω :=
    funext fun i => (hp j t hj.le i).1
  have hy := hl j t (hj.le.trans (clock_le_horizon G J j ω))
  change Sum.elim (X t ω) (G.path t ω) ∈ rankedInteriorTerminal (greaterYFlowRankEquiv n) I
  rw [← hx,hy]
  exact hs j hj.le

end InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage.StageConstruction
