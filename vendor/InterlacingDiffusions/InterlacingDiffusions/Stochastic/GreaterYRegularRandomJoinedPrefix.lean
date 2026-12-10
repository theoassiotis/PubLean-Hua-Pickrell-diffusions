module

public import InterlacingDiffusions.Stochastic.GreaterYRegularRandomCompactStage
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

namespace InterlacingDiffusions.Stochastic.GreaterYRegularRandomCompactStage
open GreaterYRegularCompactStage (joinedTraceBox joinedTraceBox_isCompact)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
  (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a primal dual : ℝ → ℝ} {l u : ℝ} {T : ℝ≥0} {y : Ω → Fin (n+1) → ℝ}
  (Y : LowerPrefixes P (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u T y)
  {δ : ℝ} {ξ : Fin n → Ω → ℝ}
  (S : CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    (fun z => Real.sqrt (2*a z)) primal l u T
    (fun i => stoppedWall Y δ i.castSucc) (fun i => stoppedWall Y δ i.succ) ξ)

/-- The lower positive-gap clock, without any physical endpoint exit. -/
def clock : Ω → ℝ≥0 := interlacingGapExit δ (lowerPath Y) T

theorem clock_le_horizon (ω : Ω) : clock B hB ℱ hBa hind Y (δ := δ) ω ≤ T :=
  boundedClosedExitTime_le _ _ _

theorem clock_isStoppingTime :
    IsStoppingTime ℱ (fun ω => (clock B hB ℱ hBa hind Y (δ := δ) ω : WithTop ℝ≥0)) :=
  interlacingGapExit_isStoppingTime ℱ δ (lowerPath Y) (lowerPath_adapted Y) (lowerPath_continuous Y) T

local notation "κ" => clock B hB ℱ hBa hind Y (δ := δ)

def rawState (r : ℝ≥0) (ω : Ω) : (Fin n ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (fun i => (S.equation i).path r ω) (lowerPath Y r ω)

theorem rawState_initial (ω : Ω) :
    rawState B hB ℱ hBa hind Y S 0 ω = Sum.elim (fun i => ξ i ω) (y ω) := by
  funext i
  cases i with
  | inl i => exact S.initial i ω
  | inr i => exact congrFun (lowerPath_initial Y ω) i

theorem rawState_adapted : StronglyAdapted ℱ (rawState B hB ℱ hBa hind Y S) := by
  intro r
  let : MeasurableSpace Ω := ℱ r
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  cases i with
  | inl i => exact (S.equation i).adapted r |>.measurable
  | inr i => exact ((Y i).equation.adapted r).measurable

def joinedLower : (Fin n ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (fun i => stoppedWall Y δ i.castSucc) (fun _ => scalarConstantWall l)

def joinedUpper : (Fin n ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (fun i => stoppedWall Y δ i.succ) (fun _ => scalarConstantWall u)

/-- Both rows use the same actual gap cutoff, capped at the final
observation, without replacing any original path, driver or regulator. -/
def joinedEquation (U : ℝ≥0) : ∀ i : Fin n ⊕ Fin (n+1),
    ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z))
      (Sum.elim (fun _ : Fin n => primal) (fun _ : Fin (n+1) => dual) i)
      (joinedLower B hB ℱ hBa hind Y (δ := δ) i) (joinedUpper B hB ℱ hBa hind Y (δ := δ) i)
      (fun ω => min U (κ ω)) :=
  fun i => match i with
  | .inl i => (S.equation i).restrictPrefix (fun ω => min U (κ ω))
      (Eventually.of_forall fun ω => (min_le_right _ _).trans (clock_le_horizon B hB ℱ hBa hind Y ω))
      (stoppedWall Y δ i.castSucc) (stoppedWall Y δ i.succ)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  | .inr i => (Y i).equation.restrictPrefix (fun ω => min U (κ ω))
      (Eventually.of_forall fun ω => (min_le_right _ _).trans (clock_le_horizon B hB ℱ hBa hind Y ω))
      (scalarConstantWall l) (scalarConstantWall u)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

theorem joinedEquation_state (U r : ℝ≥0) (ω : Ω) :
    (fun i => (joinedEquation B hB ℱ hBa hind Y S U i).path r ω) =
      rawState B hB ℱ hBa hind Y S r ω := by
  funext i
  cases i <;> rfl

theorem joinedEquation_trace (U : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ r ≤ min U (κ ω),
      ((r : ℝ),fun i => (joinedEquation B hB ℱ hBa hind Y S U i).path r ω) ∈ joinedTraceBox (n := n) l u U := by
  apply Eventually.of_forall
  intro ω r hr
  rw [joinedEquation_state]
  refine ⟨⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (hr.trans (min_le_left _ _))⟩,mem_univ_pi.mpr ?_⟩
  intro i
  cases i with
  | inl i => exact S.domain i ω r
  | inr i => exact (Y i).domain ω r

theorem joinedEquation_upper_contact (U : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ r ≤ min U (κ ω), ∀ i : Fin n,
      (joinedEquation B hB ℱ hBa hind Y S U (.inl i)).path r ω = joinedLower B hB ℱ hBa hind Y (δ := δ) (.inl i) ω r ∨
      (joinedEquation B hB ℱ hBa hind Y S U (.inl i)).path r ω = joinedUpper B hB ℱ hBa hind Y (δ := δ) (.inl i) ω r →
      ∃ k : Fin (n+1), (joinedEquation B hB ℱ hBa hind Y S U (.inl i)).path r ω =
        (joinedEquation B hB ℱ hBa hind Y S U (.inr k)).path r ω := by
  apply Eventually.of_forall
  intro ω r hr i hi
  have he : min r (κ ω) = r := min_eq_left (hr.trans (min_le_right _ _))
  rcases hi with hi | hi
  · refine ⟨i.castSucc,?_⟩
    change (S.equation i).path r ω = lowerPath Y r ω i.castSucc
    change (S.equation i).path r ω = lowerPath Y (min r (κ ω)) ω i.castSucc at hi
    rwa [he] at hi
  · refine ⟨i.succ,?_⟩
    change (S.equation i).path r ω = lowerPath Y r ω i.succ
    change (S.equation i).path r ω = lowerPath Y (min r (κ ω)) ω i.succ at hi
    rwa [he] at hi

theorem joinedEquation_lower_contact (U : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ r ≤ min U (κ ω), ∀ i : Fin (n+1),
      (joinedEquation B hB ℱ hBa hind Y S U (.inr i)).path r ω = joinedLower B hB ℱ hBa hind Y (δ := δ) (.inr i) ω r ∨
      (joinedEquation B hB ℱ hBa hind Y S U (.inr i)).path r ω = joinedUpper B hB ℱ hBa hind Y (δ := δ) (.inr i) ω r →
      (joinedEquation B hB ℱ hBa hind Y S U (.inr i)).path r ω = l ∨
      (joinedEquation B hB ℱ hBa hind Y S U (.inr i)).path r ω = u :=
  Eventually.of_forall fun _ _ _ _ h => h

end InterlacingDiffusions.Stochastic.GreaterYRegularRandomCompactStage
