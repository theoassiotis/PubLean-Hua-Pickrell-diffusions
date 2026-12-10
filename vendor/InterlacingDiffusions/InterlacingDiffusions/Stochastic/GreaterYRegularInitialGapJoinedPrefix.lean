module

public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapLivePrefix
public import InterlacingDiffusions.Stochastic.GreaterYRegularJoinedPrefix

/-! Common-clock reflected equations for a random initial greater-Y
compact stage. The lower physical regulators and both upper moving
regulators are kept on the original coordinate drivers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapJoined
open GreaterYRegularCompactStage (joinedTraceBox joinedTraceBox_isCompact)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
  (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a primal dual : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : EqualFiniteMixedRandomStage.LowerFamily P (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u y)
  (J : EqualRegularLeftStage.RandomStageGaps ℱ y) (j : ℕ) {ξ : Fin n → Ω → ℝ}
  (S : CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    (fun z => Real.sqrt (2*a z)) primal l u (scalarInteriorHorizon j)
    (fun i => GreaterYRegularInitialGapStage.stoppedWall G J j i.castSucc) (fun i => GreaterYRegularInitialGapStage.stoppedWall G J j i.succ) ξ)

/-- The selected initial measurable gap clock of the actual lower stage. -/
def clock : Ω → ℝ≥0 := GreaterYRegularInitialGapStage.clock G J j

theorem clock_le_horizon (ω : Ω) : clock B hB ℱ hBa hind G J j ω ≤ scalarInteriorHorizon j :=
  GreaterYRegularInitialGapStage.clock_le_horizon G J j ω

theorem clock_isStoppingTime :
    IsStoppingTime ℱ (fun ω => (clock B hB ℱ hBa hind G J j ω : WithTop ℝ≥0)) :=
  GreaterYRegularInitialGapStage.clock_isStoppingTime G J j

local notation "κ" => clock B hB ℱ hBa hind G J j

def rawState (r : ℝ≥0) (ω : Ω) : (Fin n ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (fun i => (S.equation i).path r ω) (G.raw j r ω)

theorem rawState_initial (ω : Ω) :
    rawState B hB ℱ hBa hind G J j S 0 ω = Sum.elim (fun i => ξ i ω) (y ω) := by
  funext i
  cases i with
  | inl i => exact S.initial i ω
  | inr i => exact congrFun (G.raw_initial j ω) i

theorem rawState_adapted : StronglyAdapted ℱ (rawState B hB ℱ hBa hind G J j S) := by
  intro r
  let : MeasurableSpace Ω := ℱ r
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  cases i with
  | inl i => exact (S.equation i).adapted r |>.measurable
  | inr i => exact ((G j i).equation.adapted r).measurable

def joinedLower : (Fin n ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (fun i => GreaterYRegularInitialGapStage.stoppedWall G J j i.castSucc) (fun _ => scalarConstantWall l)

def joinedUpper : (Fin n ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (fun i => GreaterYRegularInitialGapStage.stoppedWall G J j i.succ) (fun _ => scalarConstantWall u)

/-- Both rows use the same actual gap cutoff, capped at the final
observation, without replacing any original path, driver or regulator. -/
def joinedEquation (U : ℝ≥0) : ∀ i : Fin n ⊕ Fin (n+1),
    ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z))
      (Sum.elim (fun _ : Fin n => primal) (fun _ : Fin (n+1) => dual) i)
      (joinedLower B hB ℱ hBa hind G J j i) (joinedUpper B hB ℱ hBa hind G J j i)
      (fun ω => min U (κ ω)) :=
  fun i => match i with
  | .inl i => (S.equation i).restrictPrefix (fun ω => min U (κ ω))
      (Eventually.of_forall fun ω => (min_le_right _ _).trans (clock_le_horizon B hB ℱ hBa hind G J j ω))
      (GreaterYRegularInitialGapStage.stoppedWall G J j i.castSucc) (GreaterYRegularInitialGapStage.stoppedWall G J j i.succ)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  | .inr i => (G j i).equation.restrictPrefix (fun ω => min U (κ ω))
      (Eventually.of_forall fun ω => (min_le_right _ _).trans (clock_le_horizon B hB ℱ hBa hind G J j ω))
      (scalarConstantWall l) (scalarConstantWall u)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

theorem joinedEquation_state (U r : ℝ≥0) (ω : Ω) :
    (fun i => (joinedEquation B hB ℱ hBa hind G J j S U i).path r ω) =
      rawState B hB ℱ hBa hind G J j S r ω := by
  funext i
  cases i <;> rfl

theorem joinedEquation_trace (U : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ r ≤ min U (κ ω),
      ((r : ℝ),fun i => (joinedEquation B hB ℱ hBa hind G J j S U i).path r ω) ∈ joinedTraceBox (n := n) l u U := by
  apply Eventually.of_forall
  intro ω r hr
  rw [joinedEquation_state]
  refine ⟨⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (hr.trans (min_le_left _ _))⟩,mem_univ_pi.mpr ?_⟩
  intro i
  cases i with
  | inl i => exact S.domain i ω r
  | inr i => exact (G j i).domain ω r

theorem joinedEquation_upper_contact (U : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ r ≤ min U (κ ω), ∀ i : Fin n,
      (joinedEquation B hB ℱ hBa hind G J j S U (.inl i)).path r ω = joinedLower B hB ℱ hBa hind G J j (.inl i) ω r ∨
      (joinedEquation B hB ℱ hBa hind G J j S U (.inl i)).path r ω = joinedUpper B hB ℱ hBa hind G J j (.inl i) ω r →
      ∃ k : Fin (n+1), (joinedEquation B hB ℱ hBa hind G J j S U (.inl i)).path r ω =
        (joinedEquation B hB ℱ hBa hind G J j S U (.inr k)).path r ω := by
  apply Eventually.of_forall
  intro ω r hr i hi
  have he : min r (κ ω) = r := min_eq_left (hr.trans (min_le_right _ _))
  rcases hi with hi | hi
  · refine ⟨i.castSucc,?_⟩
    change (S.equation i).path r ω = G.raw j r ω i.castSucc
    change (S.equation i).path r ω = G.raw j (min r (κ ω)) ω i.castSucc at hi
    rwa [he] at hi
  · refine ⟨i.succ,?_⟩
    change (S.equation i).path r ω = G.raw j r ω i.succ
    change (S.equation i).path r ω = G.raw j (min r (κ ω)) ω i.succ at hi
    rwa [he] at hi

theorem joinedEquation_lower_contact (U : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ r ≤ min U (κ ω), ∀ i : Fin (n+1),
      (joinedEquation B hB ℱ hBa hind G J j S U (.inr i)).path r ω = joinedLower B hB ℱ hBa hind G J j (.inr i) ω r ∨
      (joinedEquation B hB ℱ hBa hind G J j S U (.inr i)).path r ω = joinedUpper B hB ℱ hBa hind G J j (.inr i) ω r →
      (joinedEquation B hB ℱ hBa hind G J j S U (.inr i)).path r ω = l ∨
      (joinedEquation B hB ℱ hBa hind G J j S U (.inr i)).path r ω = u :=
  Eventually.of_forall fun _ _ _ _ h => h

end InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapJoined
