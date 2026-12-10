module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageLowerContact
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageSource
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightLowerContact
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes

/-! Strict deterministic-time terminal support of the constructed actual
right-regular greater-Y stages. The proof uses scalar atomlessness and
moving-contact locality before any determinant law is identified. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

section Stages
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall (fun _ => y)}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ}
  {a b d : ℝ → ℝ}
  {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G E x)
  (F : ∀ i, ScalarOneWallFamily P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    (fun r => Real.sqrt (2*a r)) d E (fun _ => y i))
  (hMatch : ∀ᵐ ω ∂P, ∀ t i, G.path t ω i = (F i).path t ω)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
  (hTop : ∀ i, ∀ᵐ ω ∂P, (F i).lifetime ω = ⊤)
  (hLeft : ∀ j i, E.cutoff j ≤ y i) (hSide : ∀ r ∈ I, r < wall)
  (hInd : ∀ (i : Fin n) (k : Fin (n+1)),
    IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)

include F hMatch R D Rd Dd hTop hLeft hSide hInd in
/-- Every positive deterministic live observation is in the strict open
terminal carrier. The physical reflecting face and both moving faces
are null independently of the candidate determinant transition density. -/
theorem StageConstruction.ae_live_rankedInterior_of_scalarFamilies
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < G.collisionTime ω →
      C.state t ω ∈ rankedInteriorTerminal (greaterYFlowRankEquiv n) I := by
  exact C.ae_live_strictRankInterior F hMatch R D Rd Dd hLeft hSide hInd ht
    (ae_lower_interior_at_positive F G hMatch Rd Dd hTop ht)

include F hMatch R D Rd Dd hTop hLeft hSide hInd in
/-- Every event-restricted actual killed law has zero mass on all physical
wall and moving contact faces at a positive deterministic observation. -/
theorem StageConstruction.killedLawOn_rankedInterior_compl_zero
    (A : Set Ω) {t : ℝ≥0} (ht : 0 < t) :
    C.killedLawOn A t ((rankedInteriorTerminal (greaterYFlowRankEquiv n) I)ᶜ) = 0 := by
  have hStrict := C.ae_live_rankedInterior_of_scalarFamilies F hMatch R D Rd Dd hTop hLeft hSide hInd ht
  have hMeas := ((C.state_adapted t).mono (ℱ.le t)).measurable
  have hO := (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen).measurableSet.compl
  rw [StageConstruction.killedLawOn,Measure.map_apply hMeas hO,
    Measure.restrict_apply (hMeas hO)]
  apply measure_mono_null_ae (t := (∅ : Set Ω)) _ measure_empty
  filter_upwards [ae_restrict_of_ae hStrict] with ω h hω
  exact (hω.1 (h hω.2)).elim

end Stages

section Source
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {a b d : ℝ → ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  (C : SourceConstruction B hB ℱ hBa hind a b d I wall x y)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
  (hSide : ∀ r ∈ I, r < wall)
  (hInd : ∀ (i : Fin n) (k : Fin (n+1)),
    IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)

/-- Every common compact chart contains all actual deterministic initial
lower coordinates; no relation to the analytic scalar exhaustion is needed. -/
theorem SourceConstruction.initial_left (j : ℕ) (i : Fin (n+1)) : C.exhaustion.cutoff j ≤ y i := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
  exact ((C.lowerFamily i).initial_mem j ω).1

include R D Rd Dd hSide hInd in
/-- Strict terminal support for the entirely constructed original-driver
source system. Every lower lifetime and all contact premises are discharged
by its actual scalar families and their retained physical reflection. -/
theorem SourceConstruction.ae_live_rankedInterior {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < C.lowerRow.collisionTime ω →
      C.upper.state t ω ∈ rankedInteriorTerminal (greaterYFlowRankEquiv n) I :=
  C.upper.ae_live_rankedInterior_of_scalarFamilies C.lowerFamily C.lower_eq R D Rd Dd
    C.lower_lifetime C.initial_left hSide hInd ht

include R D Rd Dd hSide hInd in
/-- The actual positive-time killed terminal law, including restriction to
any earlier event, charges no non-strict physical terminal face. -/
theorem SourceConstruction.killedLawOn_rankedInterior_compl_zero
    (A : Set Ω) {t : ℝ≥0} (ht : 0 < t) :
    C.upper.killedLawOn A t ((rankedInteriorTerminal (greaterYFlowRankEquiv n) I)ᶜ) = 0 :=
  C.upper.killedLawOn_rankedInterior_compl_zero C.lowerFamily C.lower_eq R D Rd Dd
    C.lower_lifetime C.initial_left hSide hInd A ht

end Source
end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
