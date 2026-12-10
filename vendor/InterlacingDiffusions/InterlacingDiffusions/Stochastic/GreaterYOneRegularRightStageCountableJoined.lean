module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageCountableSource

/-! Arbitrary random physical lower starts are covered by bounded models on
the same original Brownian space. Their selection is measurable at time zero
in the autonomous lower filtration. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ ℱY : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (hYBa : ∀ i, StronglyAdapted ℱY (B (.inr i)))
  (hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B (.inr i) t ω-B (.inr i) s ω) inferInstance) (ℱY s) P)
  (hYJ : ℱY ≤ ℱ)
  (a b d : ℝ → ℝ) (I : Set ℝ) (wall : ℝ) (x : Fin n → ℝ) (y : Ω → Fin (n+1) → ℝ)

namespace CountableSourceConstruction

variable {B hB ℱ ℱY hBa hind hYBa hindY hYJ a b d I wall x y}
  (C : CountableSourceConstruction B hB ℱ ℱY hBa hind hYBa hindY hYJ a b d I wall x y)

def lowerWall (j : ℕ) (i : Fin n) (ω : Ω) : C(ℝ≥0,ℝ) :=
  randomLower ((C.source (C.localization.index ω)).lowerRow.enlargeFiltration hYJ)
    (C.source (C.localization.index ω)).exhaustion
    (C.source (C.localization.index ω)).upper.gaps j i ω

def upperWall (j : ℕ) (i : Fin n) (ω : Ω) : C(ℝ≥0,ℝ) :=
  randomUpper ((C.source (C.localization.index ω)).lowerRow.enlargeFiltration hYJ)
    (C.source (C.localization.index ω)).exhaustion
    (C.source (C.localization.index ω)).upper.gaps j i ω

/-- Actual original-driver equations pasted on the original initial events.
Both regulators and their closed-prefix contact supports are retained. -/
def upperPrefix (j : ℕ) (i : Fin n) :
    ReflectedPrefixEquation P (B (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
      (fun z => Real.sqrt (2*a z)) b (C.lowerWall j i) (C.upperWall j i) (C.clock j) :=
  ReflectedPrefixEquation.pasteInitialNat C.localization.index
    (C.localization.measurable_index.mono (hYJ 0) le_rfl)
    (fun k => (C.source k).upper.upperPrefix j i)

/-- Every pasted original equation reads the actual selected global path
and both actual selected moving regulators on its closed common prefix. -/
theorem upperPrefix_path_push : ∀ᵐ ω ∂P, ∀ j t, t ≤ C.clock j ω → ∀ i,
    (C.upperPrefix j i).path t ω = C.upperPath t ω i ∧
      (C.upperPrefix j i).lowerPush ω t = C.lowerPush t ω i ∧
      (C.upperPrefix j i).upperPush ω t = C.upperPush t ω i := by
  have hp := ae_all_iff.mpr fun k => (C.source k).upper.patch
  filter_upwards [hp] with ω hp j t ht i
  exact hp (C.localization.index ω) j t ht i

theorem lowerWall_eq_lowerPath (j : ℕ) (i : Fin n) (ω : Ω) (t : ℝ≥0)
    (ht : t ≤ C.clock j ω) : C.lowerWall j i ω t = C.lowerRow.path t ω i.castSucc := by
  change (C.source (C.localization.index ω)).lowerRow.path (min t (C.clock j ω)) ω i.castSucc = _
  rw [min_eq_left ht]
  rfl

theorem upperWall_eq_lowerPath (j : ℕ) (i : Fin n) (ω : Ω) (t : ℝ≥0)
    (ht : t ≤ C.clock j ω) : C.upperWall j i ω t = C.lowerRow.path t ω i.succ := by
  change (C.source (C.localization.index ω)).lowerRow.path (min t (C.clock j ω)) ω i.succ = _
  rw [min_eq_left ht]
  rfl

/-- The pasted lower clock is cofinal through the actual lower collision. -/
theorem eventually_observe_live (ω : Ω) (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < C.lowerRow.collisionTime ω) :
    ∀ᶠ j : ℕ in atTop, t < C.clock j ω := by
  rw [C.lifetime_eq_sup_clocks] at ht
  obtain ⟨j,hj⟩ := lt_iSup_iff.mp ht
  exact eventually_atTop.mpr ⟨j,fun k hjk => (WithTop.coe_lt_coe.mp hj).trans_le (C.clocks_monotone ω hjk)⟩

/-- Actual selected upper paths and pushes are continuous on every live prefix. -/
theorem continuousAt_before_collision : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < C.lowerRow.collisionTime ω →
      ContinuousAt (fun s => C.upperPath s ω) t ∧
      (∀ i, ContinuousAt (fun s => C.lowerPush s ω i) t ∧ ContinuousAt (fun s => C.upperPush s ω i) t) := by
  have hc := ae_all_iff.mpr fun k => (C.source k).upper.continuousAt_before_collision
  filter_upwards [hc] with ω hc t ht
  exact hc (C.localization.index ω) t ht

/-- Every pasted upper contact is at the corresponding genuine lower path;
there is no exterior or physical fixed upper regulator. -/
theorem upperPrefix_actual_contacts (j : ℕ) (i : Fin n) :
    ∀ᵐ ω ∂P,
      (∀ᵐ t ∂((C.upperPrefix j i).lowerPush ω).measure.restrict (Iic (C.clock j ω)),
        C.upperPath t ω i = C.lowerRow.path t ω i.castSucc) ∧
      (∀ᵐ t ∂((C.upperPrefix j i).upperPush ω).measure.restrict (Iic (C.clock j ω)),
        C.upperPath t ω i = C.lowerRow.path t ω i.succ) := by
  filter_upwards [(C.upperPrefix j i).lower_contact,(C.upperPrefix j i).upper_contact,C.upperPrefix_path_push]
    with ω hL hU hp
  constructor
  · filter_upwards [hL,ae_restrict_mem measurableSet_Iic] with t hc ht
    exact ((hp j t ht i).1).symm.trans (hc.trans (C.lowerWall_eq_lowerPath j i ω t ht))
  · filter_upwards [hU,ae_restrict_mem measurableSet_Iic] with t hc ht
    exact ((hp j t ht i).1).symm.trans (hc.trans (C.upperWall_eq_lowerPath j i ω t ht))

end CountableSourceConstruction
end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
