module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageLive
public import InterlacingDiffusions.Stochastic.InterlacingContactAtomlessness
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks

/-! Fixed positive-time atomlessness for both moving contacts of the
actual greater-Y stages, including at the lower row's reflecting wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 450000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

section CommonClock
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {l wall : ℝ} {a b d : ℝ → ℝ}
  {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ j, IsBrownianReal (B j) P}
  {hBa : ∀ j, StronglyAdapted ℱ (B j)}
  {hind : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P}
  {κ : Ω → ℝ≥0} {lo hi : Fin n → Ω → C(ℝ≥0,ℝ)}
  (U : ∀ i, ReflectedPrefixEquation P (B (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
    (fun r => Real.sqrt (2*a r)) b (lo i) (hi i) κ)
  (Y : ∀ i, OneWallPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    (fun r => Real.sqrt (2*a r)) d false (scalarConstantWall wall) κ)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
  (hInd : ∀ (i : Fin n) (k : Fin (n+1)), IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)

include R D Rd Dd hInd in
/-- Both moving contacts with a right-reflected lower row are atomless
on a compact common prefix. The argument depends only on the actual
prefix equations, so it applies to fixed as well as random starts. -/
theorem ae_strictRightOneWall_movingContacts
    (hlw : l < wall) (hDom : Icc l wall \ {wall} ⊆ I)
    (hU : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω, (U i).path s ω ∈ Icc l wall)
    (hY : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω, (Y i).path s ω ∈ Icc l wall)
    (hMatch : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i,
      lo i ω s = (Y i.castSucc).path s ω ∧ hi i ω s = (Y i.succ).path s ω)
    {t : ℝ≥0} (ht : 0 < t)
    (hSep : ∀ᵐ ω ∂P, t ≤ κ ω → ∀ i, lo i ω t < hi i ω t) :
    ∀ᵐ ω ∂P, t ≤ κ ω → ∀ i,
      (Y i.castSucc).path t ω < (U i).path t ω ∧ (U i).path t ω < (Y i.succ).path t ω := by
  have hDc : ContinuousOn d (Icc l wall) := (Dd.continuousOn_compact Rd hDom).2
  have hBoth (i : Fin n) (k : Fin (n+1)) :=
    (U i).fixedTime_oneWallContact_null_of_bcPlus (hInd i k) (Y k) (hY k) R false
      hlw D hDom hlw (Subset.rfl : Icc l wall ⊆ Icc l wall) hDc (hU i) ht
  have hNoL (i : Fin n) : ∀ᵐ ω ∂P, ¬ (t ≤ κ ω ∧ t ≤ κ ω ∧ lo i ω t < hi i ω t ∧
      (U i).path t ω = (Y i.castSucc).path t ω) := by
    apply ae_iff.mpr
    simpa only [not_not] using (hBoth i i.castSucc).1 (hMatch.mono fun _ h s hs _ => (h s hs i).1)
  have hNoU (i : Fin n) : ∀ᵐ ω ∂P, ¬ (t ≤ κ ω ∧ t ≤ κ ω ∧ lo i ω t < hi i ω t ∧
      (U i).path t ω = (Y i.succ).path t ω) := by
    apply ae_iff.mpr
    simpa only [not_not] using (hBoth i i.succ).2 (hMatch.mono fun _ h s hs _ => (h s hs i).2)
  have hL := ae_all_iff.mpr (fun i => (U i).lower_bound)
  have hR := ae_all_iff.mpr (fun i => (U i).upper_bound)
  filter_upwards [ae_all_iff.mpr hNoL,ae_all_iff.mpr hNoU,hL,hR,hSep,hMatch]
    with ω hNoL hNoU hL hR hSep hMatch htκ i
  obtain ⟨hML,hMR⟩ := hMatch t htκ i
  exact ⟨lt_of_le_of_ne (hML ▸ hL i t htκ) (fun h => hNoL i ⟨htκ,htκ,hSep htκ i,h.symm⟩),
    lt_of_le_of_ne (hMR ▸ hR i t htκ) (fun h => hNoU i ⟨htκ,htκ,hSep htκ i,h⟩)⟩

end CommonClock

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.StageConstruction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall (fun _ => y)}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ}
  {a b d : ℝ → ℝ}
  {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ j, IsBrownianReal (B j) P}
  {hBa : ∀ j, StronglyAdapted ℱ (B j)}
  {hind : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G E x)
  (F : ∀ i, ScalarOneWallFamily P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    (fun r => Real.sqrt (2*a r)) d E (fun _ => y i))
  (hMatch : ∀ᵐ ω ∂P, ∀ t i, G.path t ω i = (F i).path t ω)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
  (hLeft : ∀ j i, E.cutoff j ≤ y i) (hSide : ∀ r ∈ I, r < wall)
  (hInd : ∀ (i : Fin n) (k : Fin (n+1)), IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)

local notation "κ" => (fun j => clock G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j))
local notation "X" => path G E C.delta x C.prefixes

include F hMatch R D Rd Dd hLeft hSide hInd in
/-- The two actual moving contacts are strict at a positive fixed time
on a surviving compact stage. The lower coordinate retains its genuine
one-wall regulator at the physical right endpoint. -/
theorem ae_strictMovingContacts_at_positive (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω → ∀ i : Fin n,
      G.path t ω i.castSucc < ((C.prefixes j).equation i).path t ω ∧
      ((C.prefixes j).equation i).path t ω < G.path t ω i.succ := by
  let l := E.cutoff j
  let U (i : Fin n) := C.upperPrefix j i
  let Y (k : Fin (n+1)) := lowerOneWallEquation (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    F G hMatch C.delta j k
  have hPath := lowerOneWallEquation_path (B := B) (hB := hB) (hBa := hBa) (hind := hind) F G hMatch C.delta
  have hGeo (ω : Ω) (s : ℝ≥0) (hs : s ≤ κ j ω) (k : Fin (n+1)) :
      G.path s ω k ∈ Icc l wall :=
    domain_through G (C.delta_pos j) (fun _ => C.gap j) (fun _ => hLeft j) hSide _ ω s hs k
  have hY (k : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (Y k).path s ω ∈ Icc l wall := by
    filter_upwards [hPath] with ω hp s hs
    rw [show (Y k).path s ω = G.path s ω k from hp j k s hs]
    exact hGeo ω s hs k
  have hX (i : Fin n) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (U i).path s ω ∈ Icc l wall :=
    Eventually.of_forall fun ω s _ => (C.prefixes j).domain i ω s
  have hMatchU : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, ∀ i,
      lower G (C.delta j) l (scalarInteriorHorizon j) i ω s = (Y i.castSucc).path s ω ∧
      upper G (C.delta j) l (scalarInteriorHorizon j) i ω s = (Y i.succ).path s ω := by
    filter_upwards [hPath] with ω hp s hs i
    change walls G (C.delta j) l (scalarInteriorHorizon j) s ω i.castSucc = (Y i.castSucc).path s ω ∧
      walls G (C.delta j) l (scalarInteriorHorizon j) s ω i.succ = (Y i.succ).path s ω
    rw [walls_eq_path G _ _ _ ω s hs]
    exact ⟨(hp j i.castSucc s hs).symm,(hp j i.succ s hs).symm⟩
  have hSep : ∀ᵐ ω ∂P, t ≤ κ j ω → ∀ i,
      lower G (C.delta j) l (scalarInteriorHorizon j) i ω t <
        upper G (C.delta j) l (scalarInteriorHorizon j) i ω t := by
    apply Eventually.of_forall
    intro ω hs i
    change walls G (C.delta j) l (scalarInteriorHorizon j) t ω i.castSucc <
      walls G (C.delta j) l (scalarInteriorHorizon j) t ω i.succ
    rw [walls_eq_path G _ _ _ ω t hs]
    exact strictMono_through G (C.delta_pos j) (fun _ => C.gap j) _ ω t hs i.castSucc_lt_succ
  have hCut := ae_strictRightOneWall_movingContacts (B := B) U Y R D Rd Dd hInd
    (E.wall_gap j) (E.chart_subset j) hX hY hMatchU ht hSep
  filter_upwards [hCut,hPath] with ω hCut hp hs i
  have h := hCut hs i
  rw [show (Y i.castSucc).path t ω = G.path t ω i.castSucc from hp j i.castSucc t hs,
    show (Y i.succ).path t ω = G.path t ω i.succ from hp j i.succ t hs] at h
  exact h

include F hMatch R D Rd Dd hLeft hSide hInd in
/-- A positive deterministic live joint observation is in the strict
interior terminal chamber. Every compact predecessor has strict contacts
and the actual lower row supplies positive-time interior support. -/
theorem ae_live_strictRankInterior {t : ℝ≥0} (ht : 0 < t)
    (hLowerInterior : ∀ᵐ ω ∂P, ∀ k, G.path t ω k ∈ I) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < G.collisionTime ω →
      Sum.elim (X t ω) (G.path t ω) ∘ greaterYFlowRankEquiv n ∈
        interiorStrictChamber I (2*n+1) := by
  have hStage := ae_all_iff.mpr (fun j => C.ae_strictMovingContacts_at_positive
    F hMatch R D Rd Dd hLeft hSide hInd j ht)
  filter_upwards [hStage,C.eventually_observe_live,hLowerInterior] with ω hStrict hObs hLow hs
  obtain ⟨j,hj,hPatch,_⟩ := (hObs t hs).exists
  have hMove (i : Fin n) : G.path t ω i.castSucc < X t ω i ∧ X t ω i < G.path t ω i.succ := by
    simpa only [(hPatch i).1] using hStrict j hj.le i
  refine ⟨strictMono_greaterYFlowRankEquiv _ _ hMove,fun k => ?_⟩
  rcases he : greaterYFlowRankEquiv n k with i | i
  · simpa only [Function.comp_def,he,Sum.elim_inl] using R.ordConnected.out
      (hLow i.castSucc) (hLow i.succ) ⟨(hMove i).1.le,(hMove i).2.le⟩
  · simpa only [Function.comp_def,he,Sum.elim_inr] using hLow i

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.StageConstruction
