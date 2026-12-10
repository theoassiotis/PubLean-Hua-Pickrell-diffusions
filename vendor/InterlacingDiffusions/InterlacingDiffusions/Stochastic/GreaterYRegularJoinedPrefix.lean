module

public import InterlacingDiffusions.Stochastic.GreaterYRegularCutoffCollapse

/-! Joining both genuine reflected rows on the compact common clock,
additionally capped at the final observation. This supplies the physical
trace and both types of contact for the actual determinant Itô formula. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
  (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a primal dual : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u y)
  {x : Fin n → ℝ}
  (C : StageConstruction (b := primal) (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G x)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "κ" => (fun j => clock G (C.delta j) (scalarInteriorHorizon j))

def joinedLower (j : ℕ) : Idx → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (lower G (C.delta j) (scalarInteriorHorizon j)) (fun _ => scalarConstantWall l)

def joinedUpper (j : ℕ) : Idx → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (upper G (C.delta j) (scalarInteriorHorizon j)) (fun _ => scalarConstantWall u)

/-- Original-driver reflected equations for both rows on the common
gap clock capped at the last observation time. -/
def joinedEquation (T : ℝ≥0) (j : ℕ) : ∀ i : Idx,
    ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z))
      (Sum.elim (fun _ : Fin n => primal) (fun _ : Fin (n+1) => dual) i)
      (joinedLower B hB ℱ hBa hind G C j i) (joinedUpper B hB ℱ hBa hind G C j i)
      (fun ω => min T (κ j ω)) :=
  fun i => match i with
  | .inl i => ((C.prefixes j).equation i).restrictPrefix (fun ω => min T (κ j ω))
      (Eventually.of_forall fun ω => (min_le_right _ _).trans (clock_le_horizon G _ _ ω))
      (lower G (C.delta j) (scalarInteriorHorizon j) i) (upper G (C.delta j) (scalarInteriorHorizon j) i)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  | .inr i => (G.equation (scalarInteriorHorizon j) i).restrictPrefix (fun ω => min T (κ j ω))
      (Eventually.of_forall fun ω => (min_le_right _ _).trans (clock_le_horizon G _ _ ω))
      (scalarConstantWall l) (scalarConstantWall u)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

theorem joinedEquation_state (T : ℝ≥0) (j : ℕ) (r : ℝ≥0) (ω : Ω) :
    (fun i => (joinedEquation B hB ℱ hBa hind G C T j i).path r ω) = rawState C j r ω := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact congrFun (congrFun (G.equation_path (scalarInteriorHorizon j) i) r) ω

/-- The real-coordinate compact trace used in the backward Itô formula. -/
def joinedTraceBox (l u : ℝ) (T : ℝ≥0) : Set (ℝ × (Idx → ℝ)) :=
  Icc 0 (T : ℝ) ×ˢ univ.pi (fun _ => Icc l u)

omit B hB ℱ hBa hind G C in
theorem joinedTraceBox_isCompact (l u : ℝ) (T : ℝ≥0) :
    IsCompact (joinedTraceBox (n := n) l u T) :=
  isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)

theorem joinedEquation_trace (T : ℝ≥0) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ r ≤ min T (κ j ω),
      ((r : ℝ),fun i => (joinedEquation B hB ℱ hBa hind G C T j i).path r ω) ∈ joinedTraceBox l u T := by
  apply Eventually.of_forall
  intro ω r hr
  rw [joinedEquation_state]
  refine ⟨⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (hr.trans (min_le_left _ _))⟩,mem_univ_pi.mpr ?_⟩
  intro i
  cases i with
  | inl i => exact (C.prefixes j).domain i ω r
  | inr i => exact G.domain ω r i

theorem joinedEquation_upper_contact (T : ℝ≥0) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ r ≤ min T (κ j ω), ∀ i : Fin n,
      (joinedEquation B hB ℱ hBa hind G C T j (.inl i)).path r ω = joinedLower B hB ℱ hBa hind G C j (.inl i) ω r ∨
      (joinedEquation B hB ℱ hBa hind G C T j (.inl i)).path r ω = joinedUpper B hB ℱ hBa hind G C j (.inl i) ω r →
      ∃ k : Fin (n+1), (joinedEquation B hB ℱ hBa hind G C T j (.inl i)).path r ω =
        (joinedEquation B hB ℱ hBa hind G C T j (.inr k)).path r ω := by
  apply Eventually.of_forall
  intro ω r hr i hi
  have he := walls_eq_path G (C.delta j) (scalarInteriorHorizon j) ω (hr.trans (min_le_right _ _))
  rcases hi with hi | hi
  · refine ⟨i.castSucc,?_⟩
    change ((C.prefixes j).equation i).path r ω = (G.equation (scalarInteriorHorizon j) i.castSucc).path r ω
    rw [G.equation_path]
    change ((C.prefixes j).equation i).path r ω = walls G (C.delta j) (scalarInteriorHorizon j) r ω i.castSucc at hi
    exact hi.trans (congrFun he i.castSucc)
  · refine ⟨i.succ,?_⟩
    change ((C.prefixes j).equation i).path r ω = (G.equation (scalarInteriorHorizon j) i.succ).path r ω
    rw [G.equation_path]
    change ((C.prefixes j).equation i).path r ω = walls G (C.delta j) (scalarInteriorHorizon j) r ω i.succ at hi
    exact hi.trans (congrFun he i.succ)

theorem joinedEquation_lower_contact (T : ℝ≥0) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ r ≤ min T (κ j ω), ∀ i : Fin (n+1),
      (joinedEquation B hB ℱ hBa hind G C T j (.inr i)).path r ω = joinedLower B hB ℱ hBa hind G C j (.inr i) ω r ∨
      (joinedEquation B hB ℱ hBa hind G C T j (.inr i)).path r ω = joinedUpper B hB ℱ hBa hind G C j (.inr i) ω r →
      (joinedEquation B hB ℱ hBa hind G C T j (.inr i)).path r ω = l ∨
      (joinedEquation B hB ℱ hBa hind G C T j (.inr i)).path r ω = u :=
  Eventually.of_forall fun _ _ _ _ h => h

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
