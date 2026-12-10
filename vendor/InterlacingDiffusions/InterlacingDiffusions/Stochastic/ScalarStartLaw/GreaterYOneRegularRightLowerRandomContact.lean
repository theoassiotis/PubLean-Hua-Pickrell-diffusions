module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageLowerContact
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomLaw
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightLowerContact
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes

/-! The random-start source pair has no terminal contact or wall atom
at positive deterministic times, independently of its determinant law. -/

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

/-- For a continuous representative, first lower collision is already
a stopping time in the lower row's own filtration. -/
theorem LowerRow.collisionTime_isStoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {I : Set ℝ} {wall : ℝ} {y : Ω → Fin (n+1) → ℝ} (G : LowerRow ℱ n I wall y) :
    IsStoppingTime ℱ G.collisionTime := by
  intro t
  convert measurableSet_collisionEvent ℱ G.path G.adapted G.continuous t using 1
  ext ω
  change G.collisionTime ω ≤ (t : WithTop ℝ≥0) ↔ ω ∈ collisionEvent G.path t
  rw [← not_lt,G.lt_collisionTime_iff,not_not]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Ω → Fin (n+1) → ℝ} {x : Fin n → ℝ}
  {a b d : ℝ → ℝ}
  {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ j, IsBrownianReal (B j) P}
  {hBa : ∀ j, StronglyAdapted ℱ (B j)}
  {hind : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P}

section Stages
variable {E : ScalarOneWallExhaustion I false wall} {G : LowerRow ℱ n I wall y}
  (C : RandomStageConstruction (a := a) (b := b) (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G E x)
  (F : ∀ i, ScalarOneWallFamily P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    (fun r => Real.sqrt (2*a r)) d E (fun ω => y ω i))
  (hMatch : ∀ᵐ ω ∂P, ∀ t i, G.path t ω i = (F i).path t ω)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
  (hLeft : ∀ j ω i, E.cutoff j ≤ y ω i) (hSide : ∀ r ∈ I, r < wall)
  (hInd : ∀ (i : Fin n) (k : Fin (n+1)), IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)

local notation "κ" => randomClock G E C.gaps
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I

include F hMatch R D Rd Dd hLeft hSide hInd in
/-- Both moving contacts are strict on each actual compact surviving
stage with a time-zero random lower start and its genuine reflection. -/
theorem RandomStageConstruction.ae_strictMovingContacts_at_positive (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω → ∀ i : Fin n,
      G.path t ω i.castSucc < ((C.prefixes j).equation i).path t ω ∧
        ((C.prefixes j).equation i).path t ω < G.path t ω i.succ := by
  let l := E.cutoff j
  let U (i : Fin n) := C.upperPrefix j i
  let Y (k : Fin (n+1)) := randomLowerOneWallEquation (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    F G hMatch C.gaps j k
  have hPath := randomLowerOneWallEquation_path (B := B) (hB := hB) (hBa := hBa) (hind := hind) F G hMatch C.gaps
  have hY (k : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (Y k).path s ω ∈ Icc l wall := by
    filter_upwards [hPath] with ω hp s hs
    rw [show (Y k).path s ω = G.path s ω k from hp j k s hs]
    exact random_domain_through G E C.gaps hLeft hSide j ω s hs k
  have hX (i : Fin n) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (U i).path s ω ∈ Icc l wall :=
    Eventually.of_forall fun ω s _ => (C.prefixes j).domain i ω s
  have hMatchU : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, ∀ i,
      randomLower G E C.gaps j i ω s = (Y i.castSucc).path s ω ∧
        randomUpper G E C.gaps j i ω s = (Y i.succ).path s ω := by
    filter_upwards [hPath] with ω hp s hs i
    change randomWalls G E C.gaps j s ω i.castSucc = (Y i.castSucc).path s ω ∧
      randomWalls G E C.gaps j s ω i.succ = (Y i.succ).path s ω
    rw [randomWalls_eq_path G E C.gaps j ω s hs]
    exact ⟨(hp j i.castSucc s hs).symm,(hp j i.succ s hs).symm⟩
  have hSep : ∀ᵐ ω ∂P, t ≤ κ j ω → ∀ i,
      randomLower G E C.gaps j i ω t < randomUpper G E C.gaps j i ω t := by
    apply Eventually.of_forall
    intro ω hs i
    change randomWalls G E C.gaps j t ω i.castSucc < randomWalls G E C.gaps j t ω i.succ
    rw [randomWalls_eq_path G E C.gaps j ω t hs]
    exact random_strictMono_through G E C.gaps j ω t hs i.castSucc_lt_succ
  have hCut := ae_strictRightOneWall_movingContacts (B := B) U Y R D Rd Dd hInd
    (E.wall_gap j) (E.chart_subset j) hX hY hMatchU ht hSep
  filter_upwards [hCut,hPath] with ω hCut hp hs i
  have h := hCut hs i
  rw [show (Y i.castSucc).path t ω = G.path t ω i.castSucc from hp j i.castSucc t hs,
    show (Y i.succ).path t ω = G.path t ω i.succ from hp j i.succ t hs] at h
  exact h

include F hMatch R D Rd Dd hLeft hSide hInd in
/-- The surviving random-start readout is strictly ordered on the actual
open terminal chamber at every positive deterministic time. -/
theorem RandomStageConstruction.ae_live_rankedInterior_of_scalarFamilies
    (hTop : ∀ i, ∀ᵐ ω ∂P, (F i).lifetime ω = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < G.collisionTime ω → C.state t ω ∈ O := by
  have hLower := ae_lower_interior_at_positive F G hMatch Rd Dd hTop ht
  have hStage := ae_all_iff.mpr (fun j => C.ae_strictMovingContacts_at_positive F hMatch
    R D Rd Dd hLeft hSide hInd j ht)
  filter_upwards [hLower,hStage,C.eventually_observe_live] with ω hLow hStrict hObs hs
  obtain ⟨j,hj,hPatch,_⟩ := (hObs t hs).exists
  let U := randomPath G E C.gaps x C.prefixes t ω
  have hMove (i : Fin n) : G.path t ω i.castSucc < U i ∧ U i < G.path t ω i.succ := by
    simpa only [U,(hPatch i).1] using hStrict j hj.le i
  change StrictMono (Sum.elim U (G.path t ω) ∘ greaterYFlowRankEquiv n) ∧
    ∀ k, Sum.elim U (G.path t ω) (greaterYFlowRankEquiv n k) ∈ I
  refine ⟨strictMono_greaterYFlowRankEquiv _ _ hMove,fun k => ?_⟩
  rcases he : greaterYFlowRankEquiv n k with i | i
  · simpa only [he,Sum.elim_inl] using R.ordConnected.out
      (hLow i.castSucc) (hLow i.succ) ⟨(hMove i).1.le,(hMove i).2.le⟩
  · simpa only [he,Sum.elim_inr] using hLow i

include F hMatch R D Rd Dd hLeft hSide hInd in
/-- Every earlier-event restriction of the actual killed observation
charges no moving contact or physical wall face at a positive time. -/
theorem RandomStageConstruction.killedLawOn_rankedInterior_compl_zero
    (hTop : ∀ i, ∀ᵐ ω ∂P, (F i).lifetime ω = ⊤) (A : Set Ω) {t : ℝ≥0} (ht : 0 < t) :
    C.killedLawOn A t (Oᶜ) = 0 := by
  have hStrict := C.ae_live_rankedInterior_of_scalarFamilies F hMatch R D Rd Dd hLeft hSide hInd hTop ht
  have hMeas := ((C.state_adapted t).mono (ℱ.le t)).measurable
  have hO := (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen).measurableSet.compl
  rw [RandomStageConstruction.killedLawOn,Measure.map_apply hMeas hO,
    Measure.restrict_apply (hMeas hO)]
  apply measure_mono_null_ae (t := (∅ : Set Ω)) _ measure_empty
  filter_upwards [ae_restrict_of_ae hStrict] with ω h hω
  exact (hω.1 (h hω.2)).elim

end Stages

section Source
variable (C : RandomSourceConstruction B hB ℱ hBa hind a b d I wall x y)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
  (hSide : ∀ r ∈ I, r < wall)
  (hInd : ∀ (i : Fin n) (k : Fin (n+1)), IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)

include R D Rd Dd hSide hInd in
/-- The constructed compact random-start source has strict positive-time
terminal support with no extra regularity or uniform initial separation. -/
theorem RandomSourceConstruction.ae_live_rankedInterior {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < C.lowerRow.collisionTime ω →
      C.upper.state t ω ∈ rankedInteriorTerminal (greaterYFlowRankEquiv n) I :=
  C.upper.ae_live_rankedInterior_of_scalarFamilies C.lowerFamily C.lower_eq R D Rd Dd
    (fun j ω i => ((C.lowerFamily i).initial_mem j ω).1) hSide hInd C.lower_lifetime ht

include R D Rd Dd hSide hInd in
/-- Uniformly over the earlier event, the source's compact random-start
killed law is carried by the strict open ranked terminal state. -/
theorem RandomSourceConstruction.killedLawOn_rankedInterior_compl_zero
    (A : Set Ω) {t : ℝ≥0} (ht : 0 < t) :
    C.upper.killedLawOn A t ((rankedInteriorTerminal (greaterYFlowRankEquiv n) I)ᶜ) = 0 :=
  C.upper.killedLawOn_rankedInterior_compl_zero C.lowerFamily C.lower_eq R D Rd Dd
    (fun j ω i => ((C.lowerFamily i).initial_mem j ω).1) hSide hInd C.lower_lifetime A ht

end Source

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
