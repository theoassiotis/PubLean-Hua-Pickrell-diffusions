module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomConstruction

/-! Actual original-driver joined equations for the right-regular greater-Y
stages. The absent lower regulator of every autonomous coordinate is zero;
a strictly lower auxiliary wall cannot create an artificial contact. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ}
  {E : ScalarOneWallExhaustion I false wall} {y : Ω → Fin (n+1) → ℝ}
  (F : ∀ i, ScalarOneWallFamily P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    (fun z => Real.sqrt (2*a z)) d E (fun ω => y ω i))
  (G : LowerRow ℱ n I wall y)
  (hmatch : ∀ᵐ ω ∂P, ∀ t i, G.path t ω i = (F i).path t ω)
  (J : EqualRegularLeftStage.RandomStageGaps ℱ y)

local notation "κ" => randomClock G E J

include hmatch in
/-- The common geometric clock precedes each genuine scalar clock. This
uses its actual artificial-end hit and makes no post-cutoff SDE claim. -/
theorem randomClock_le_scalarClock : ∀ᵐ ω ∂P, ∀ j i, κ j ω ≤ (F i).clock j ω := by
  have hh := ae_all_iff.mpr fun i => (F i).spatial_exit_of_lt_horizon
  filter_upwards [hmatch,hh] with ω hm hhit j i
  by_contra! hbad
  have hT := hbad.trans_le (randomClock_le_horizon G E J j ω)
  have hx := regularWallCompactClock_strict_before hbad i
  have he := (hm ((F i).clock j ω) i).trans (hhit i j hT)
  have hp : E.cutoff j < G.path ((F i).clock j ω) ω i := hx.1 rfl
  rw [he] at hp
  exact (lt_irrefl _) hp

/-- The actual right-reflected lower equation on the common clock. -/
def randomLowerOneWallEquation (j : ℕ) (i : Fin (n+1)) :
    OneWallPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
      (fun z => Real.sqrt (2*a z)) d false (scalarConstantWall wall) (κ j) :=
  ((F i).prefixEquation j).restrictPrefix (κ j)
    ((randomClock_le_scalarClock F G hmatch J).mono fun _ h => h j i)

/-- Actual lower compact equations agree with the autonomous representative
through the closed common prefix. -/
theorem randomLowerOneWallEquation_path : ∀ᵐ ω ∂P, ∀ j i t, t ≤ κ j ω →
    (randomLowerOneWallEquation F G hmatch J j i).path t ω = G.path t ω i := by
  have hp := ae_all_iff.mpr fun i => (F i).path_push_prefix
  filter_upwards [hmatch,hp,randomClock_le_scalarClock F G hmatch J] with ω hm hp hc j i t ht
  change ((F i).prefixEquation j).path t ω = _
  rw [(F i).prefixEquation_path]
  exact ((hp i j t (ht.trans (hc j i))).1).symm.trans (hm t i).symm

variable (hleft : ∀ j ω i, E.cutoff j ≤ y ω i) (hside : ∀ z ∈ I, z < wall)

/-- Turn the genuine one-wall equation into a two-wall equation with the
literal zero lower push. The dummy wall lies one unit below the trace. -/
def randomLowerEquation (j : ℕ) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
      (fun z => Real.sqrt (2*a z)) d (scalarConstantWall (E.cutoff j-1))
      (scalarConstantWall wall) (κ j) :=
  (randomLowerOneWallEquation F G hmatch J j i).toTwoWall
    (scalarConstantWall (E.cutoff j-1)) (scalarConstantWall wall)
    (by
      filter_upwards [randomLowerOneWallEquation_path F G hmatch J] with ω hp t ht
      rw [hp j i t ht]
      have h := random_domain_through G E J hleft hside j ω t ht i
      change E.cutoff j-1 ≤ G.path t ω i
      linarith [h.1])
    (by
      filter_upwards [randomLowerOneWallEquation_path F G hmatch J] with ω hp t ht
      rw [hp j i t ht]
      exact (random_domain_through G E J hleft hside j ω t ht i).2)

@[simp] theorem randomLowerEquation_lowerPush (j : ℕ) (i : Fin (n+1)) :
    (randomLowerEquation F G hmatch J hleft hside j i).lowerPush = fun _ => 0 := rfl

theorem randomLowerEquation_no_lower_contact : ∀ᵐ ω ∂P, ∀ j i t, t ≤ κ j ω →
    (randomLowerEquation F G hmatch J hleft hside j i).path t ω ≠ E.cutoff j-1 := by
  filter_upwards [randomLowerOneWallEquation_path F G hmatch J] with ω hp j i t ht he
  change (randomLowerOneWallEquation F G hmatch J j i).path t ω = _ at he
  rw [hp j i t ht] at he
  have h := random_domain_through G E J hleft hside j ω t ht i
  linarith [h.1]

variable {x : Fin n → ℝ}
  (S : ∀ j, CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    (fun z => Real.sqrt (2*a z)) b (E.cutoff j) wall (scalarInteriorHorizon j)
    (randomLower G E J j)
    (randomUpper G E J j) (fun i _ => x i))

local notation "Idx" => (Fin n ⊕ Fin (n+1))

def randomJoinedLower (j : ℕ) : Idx → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (randomLower G E J j)
    (fun _ => scalarConstantWall (E.cutoff j-1))

def randomJoinedUpper (j : ℕ) : Idx → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (randomUpper G E J j)
    (fun _ => scalarConstantWall wall)

/-- Joined equations on one common Brownian basis and common actual clock. -/
def randomJoinedEquation (T : ℝ≥0) (j : ℕ) : ∀ i : Idx,
    ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z))
      (Sum.elim (fun _ : Fin n => b) (fun _ : Fin (n+1) => d) i)
      (randomJoinedLower (E := E) G J j i) (randomJoinedUpper (E := E) G J j i) (fun ω => min T (κ j ω)) :=
  fun i => match i with
  | .inl i => ((S j).equation i).restrictPrefix (fun ω => min T (κ j ω))
      (Eventually.of_forall fun ω => (min_le_right _ _).trans (randomClock_le_horizon G E J j ω))
      _ _ (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  | .inr i => (randomLowerEquation F G hmatch J hleft hside j i).restrictPrefix
      (fun ω => min T (κ j ω)) (Eventually.of_forall fun _ => min_le_right _ _)
      _ _ (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- Lower-coordinate dummy contacts are impossible, while every genuine
upper contact is at the retained physical right wall. -/
theorem randomJoinedEquation_lower_contacts (T : ℝ≥0) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ min T (κ j ω), ∀ i : Fin (n+1),
      ((randomJoinedEquation F G hmatch J hleft hside S T j (.inr i)).path t ω ≠ E.cutoff j-1) ∧
      ((randomJoinedEquation F G hmatch J hleft hside S T j (.inr i)).path t ω =
        randomJoinedUpper (E := E) G J j (.inr i) ω t →
       (randomJoinedEquation F G hmatch J hleft hside S T j (.inr i)).path t ω = wall) := by
  filter_upwards [randomLowerEquation_no_lower_contact F G hmatch J hleft hside] with ω hp t ht i
  exact ⟨hp j i t (ht.trans (min_le_right _ _)),fun h => h⟩

/-- Every upper regulator acts at its actual adjacent autonomous lower
coordinate, on the same closed common prefix. -/
theorem randomJoinedEquation_upper_contacts (T : ℝ≥0) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ min T (κ j ω), ∀ i : Fin n,
      ((randomJoinedEquation F G hmatch J hleft hside S T j (.inl i)).path t ω =
        randomJoinedLower (E := E) G J j (.inl i) ω t →
        ∃ k : Fin (n+1),
          (randomJoinedEquation F G hmatch J hleft hside S T j (.inl i)).path t ω =
          (randomJoinedEquation F G hmatch J hleft hside S T j (.inr k)).path t ω) ∧
      ((randomJoinedEquation F G hmatch J hleft hside S T j (.inl i)).path t ω =
        randomJoinedUpper (E := E) G J j (.inl i) ω t →
        ∃ k : Fin (n+1),
          (randomJoinedEquation F G hmatch J hleft hside S T j (.inl i)).path t ω =
          (randomJoinedEquation F G hmatch J hleft hside S T j (.inr k)).path t ω) := by
  filter_upwards [randomLowerOneWallEquation_path F G hmatch J] with ω hp t ht i
  have htκ := ht.trans (min_le_right _ _)
  constructor
  · intro he
    refine ⟨i.castSucc,?_⟩
    change ((S j).equation i).path t ω =
      (randomLowerOneWallEquation F G hmatch J j i.castSucc).path t ω
    rw [hp j i.castSucc t htκ]
    exact he.trans (congrFun (randomWalls_eq_path G E J j ω t htκ) i.castSucc)
  · intro he
    refine ⟨i.succ,?_⟩
    change ((S j).equation i).path t ω =
      (randomLowerOneWallEquation F G hmatch J j i.succ).path t ω
    rw [hp j i.succ t htκ]
    exact he.trans (congrFun (randomWalls_eq_path G E J j ω t htκ) i.succ)

/-- The actual joined trace lies in one deterministic compact box, including
its right reflecting face and the closed terminal common cutoff. -/
theorem randomJoinedEquation_trace (T : ℝ≥0) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ min T (κ j ω), ∀ i : Idx,
      (randomJoinedEquation F G hmatch J hleft hside S T j i).path t ω ∈ Icc (E.cutoff j) wall := by
  filter_upwards [randomLowerOneWallEquation_path F G hmatch J] with ω hp t ht i
  cases i with
  | inl i => exact (S j).domain i ω t
  | inr i =>
    change (randomLowerOneWallEquation F G hmatch J j i).path t ω ∈ _
    rw [hp j i t (ht.trans (min_le_right _ _))]
    exact random_domain_through G E J hleft hside j ω t
      (ht.trans (min_le_right _ _)) i

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
