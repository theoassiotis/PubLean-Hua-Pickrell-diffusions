module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightSuppliedLowerClock

/-! The compact supplied equations exhaust the exact first lower
collision, with no coordinate killed at its physical right wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (C : SourceConstruction B hB ℱ hBa hind a b d I wall x y)
  (S : SuppliedRightReflectedGreaterY P B hB ℱ hBa hind a b d I wall x y)

local notation "E" => C.exhaustion
local notation "δ" => C.upper.delta
local notation "T" => scalarInteriorHorizon
local notation "κ" => fun j => clock C.lowerRow (δ j) ((E).cutoff j) (T j)

/-- Agreement through the genuine cutoffs entails the same lifetime and
whole surviving lower path, by compactness of a supplied live segment. -/
theorem suppliedRightLower_lifetime_and_path_of_stages
    (hStages : ∀ j, ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ κ j ω, S.lower t ω = C.lowerRow.path t ω) :
    ∀ᵐ ω ∂P, S.lifetime ω = C.lowerRow.collisionTime ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lowerRow.collisionTime ω →
        S.lower t ω = C.lowerRow.path t ω := by
  filter_upwards [S.lower_live,ae_all_iff.mpr hStages] with ω hLive hStage
  have hCover (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < S.lifetime ω) : ∃ j, t < κ j ω := by
    have hLive' (s : ℝ≥0) (hs : s ≤ t) := hLive s ((WithTop.coe_le_coe.mpr hs).trans_lt ht)
    have hCont : ContinuousOn (fun s => S.lower s ω) (Icc 0 t) := fun s hs =>
      (hLive' s hs.2).2.2.continuousWithinAt
    have hLeft : ∀ᶠ j : ℕ in atTop, ∀ i : Fin (n+1), ∀ s ≤ t, (E).cutoff j < S.lower s ω i := by
      apply eventually_all.mpr
      intro i
      let f (s : ℝ≥0) := S.lower s ω i
      obtain ⟨r,hr,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
        (nonempty_Icc.mpr zero_le) ((continuous_apply i).comp_continuousOn hCont)
      obtain ⟨m,hm⟩ : ∃ m : ℕ, (E).cutoff m < f r := by
        rcases mem_insert_iff.mp ((hLive' r hr.2).1 i) with hw | hw
        · exact ⟨0,by change (E).cutoff 0 < S.lower r ω i; rw [hw]; exact (E).wall_gap 0⟩
        · exact (E).covers _ hw
      filter_upwards [eventually_ge_atTop m] with j hj s hs
      exact (((E).ordered m j hj).trans_lt hm).trans_le (hmin ⟨zero_le,hs⟩)
    have hGap := eventually_gapParameter_le_liveGaps (S.lower · ω) hCont
      (fun s hs => (hLive' s hs).2.1) C.upper.delta_zero
    obtain ⟨m,hm⟩ := scalarInteriorHorizon_covers t
    have hTime : ∀ᶠ j : ℕ in atTop, t < T j :=
      (eventually_ge_atTop m).mono fun j hj => hm.trans_le (scalarInteriorHorizon_monotone hj)
    obtain ⟨j,hChart,hGaps,hHorizon⟩ := (hLeft.and (hGap.and hTime)).exists
    refine ⟨j,?_⟩
    by_contra! hbad
    let r := κ j ω
    have hTouch := boundedClosedExitTime_touch (sensor C.lowerRow (δ j) ((E).cutoff j)) (T j) ω
      (sensor_continuous C.lowerRow (δ j) ((E).cutoff j) ω) (hbad.trans_lt hHorizon)
    have heq := (hStage j).2 r le_rfl
    have hPos : 0 < sensor C.lowerRow (δ j) ((E).cutoff j) r ω := by
      change 0 < min (1-adjacentGapControl (δ j) (C.lowerRow.path r ω))
        (regularWallVectorSensor (fun _ : Fin (n+1) => false) (fun _ => true) ((E).cutoff j) wall
          (C.lowerRow.path r ω))
      rw [← heq,(adjacentGapControl_properties (δ j) (C.upper.delta_pos j) _).2.1
        (fun i => hGaps i r hbad),sub_zero]
      exact lt_min zero_lt_one (regularWallVectorSensor_pos_iff.mpr fun i =>
        ⟨fun _ => hChart i r hbad,fun h => Bool.noConfusion h⟩)
    exact (not_le_of_gt hPos) hTouch
  have hGe : lifetime C.lowerRow E δ ω ≤ S.lifetime ω := iSup_le fun j => (hStage j).1.le
  have hLife : S.lifetime ω = lifetime C.lowerRow E δ ω := by
    apply le_antisymm _ hGe
    by_contra! hbad
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hbad)
    obtain ⟨j,hj⟩ := hCover r (hr.trans_lt hbad)
    have hl := (lt_lifetime_iff C.lowerRow E δ ω r).mpr ⟨j,hj⟩
    exact (lt_irrefl _) (hl.trans_eq hr.symm)
  have hc : S.lifetime ω = C.lowerRow.collisionTime ω := hLife.trans (C.upper.lifetime_eq_collision ω)
  refine ⟨hc,fun t ht => ?_⟩
  obtain ⟨j,hj⟩ := hCover t (ht.trans_eq hc.symm)
  exact (hStage j).2 t hj.le

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
