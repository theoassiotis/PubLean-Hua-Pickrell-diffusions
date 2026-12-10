module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomCompactStage
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixRestriction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedRankedUpperComparison

/-! Common-cutoff source equations and the pointwise compact contact
geometry needed for the stopped determinant at the absorbing left wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ s) P}
  {σ b d : ℝ → ℝ} {wall yCut xCut outer : ℝ} {T : ℝ≥0} {x : Fin (n+1) → ℝ}
  {y : Ω → Fin (n+1) → ℝ} {G : RandomStageGaps ℱ y} {j : ℕ}
  (S : RandomCompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) σ b d wall yCut xCut outer T x y G j)

local notation "lo" => G.stoppedWall S.lower.raw j yCut T S.lower.raw_continuous
local notation "upWall" => randomUpperWall S.lower G j outer

theorem lower_strict (ω : Ω) {t : ℝ≥0} (ht : t ≤ S.cutoff ω) :
    StrictMono (S.lower.raw t ω) := by
  have h := G.stoppedWall_strictMono S.lower.raw j yCut T S.lower.raw_continuous S.lower.raw_initial ω t
  have he : (fun i => lo i ω t) = S.lower.raw t ω := funext (S.lowerWalls_eq_raw ω ht)
  exact he ▸ h

/-- The artificial X right wall, and all artificial lower-level walls,
have zero push through the common cutoff. Only Y₁ may push at the left wall. -/
theorem inactive_pushes :
    ∀ᵐ ω ∂P, ∀ t, t ≤ S.cutoff ω →
      (S.upper.equation (Fin.last n)).upperPush ω t = 0 ∧
      ∀ i, (S.lower i).equation.upperPush ω t = 0 ∧ (i ≠ 0 → (S.lower i).equation.lowerPush ω t = 0) := by
  let U := S.upper.equation (Fin.last n)
  have hUC := ae_all_iff.mpr fun i => (S.lower i).equation.upper_contact
  have hLC := ae_all_iff.mpr fun i => (S.lower i).equation.lower_contact
  have hCU := ae_all_iff.mpr fun i => (S.lower i).equation.continuous_upper
  have hCL := ae_all_iff.mpr fun i => (S.lower i).equation.continuous_lower
  have hZU := ae_all_iff.mpr fun i => (S.lower i).equation.upper_zero
  have hZL := ae_all_iff.mpr fun i => (S.lower i).equation.lower_zero
  filter_upwards [U.upper_contact,U.continuous_upper,U.upper_zero,hUC,hLC,hCU,hCL,hZU,hZL]
    with ω hX hXc hX0 hUC hLC hCU hCL hZU hZL t ht
  have htT := ht.trans (S.cutoff_le_horizon ω)
  constructor
  · apply regulator_zero_through_of_no_contact _ hXc hX0 htT hX
    intro s hs he
    have hp := boundedClosedExitTime_before (fun t ω => xCut-S.rawX t ω (Fin.last n)) T ω s
      (hs.trans_le (ht.trans (S.cutoff_le_upper ω)))
    change S.rawX s ω (Fin.last n) = upWall (Fin.last n) ω s at he
    rw [randomUpperWall_last,ContinuousMap.const_apply] at he
    rw [he] at hp
    exact (not_lt_of_ge S.xCut_lt_outer.le) (sub_pos.mp hp)
  intro i
  constructor
  · apply regulator_zero_through_of_no_contact _ (hCU i) (hZU i) htT (hUC i)
    intro s hs he
    have hCut := ht.trans ((S.cutoff_le_lower ω).trans
      (lowerClock_le_right S.lower.raw (G.scale j ω) yCut T ω i))
    have hp := boundedClosedExitTime_before (fun t ω => yCut-S.lower.raw t ω i) T ω s
      (hs.trans_le hCut)
    change S.lower.raw s ω i = yCut at he
    rw [he,sub_self] at hp
    exact (lt_irrefl 0) hp
  · intro hi'
    apply regulator_zero_through_of_no_contact _ (hCL i) (hZL i) htT (hLC i)
    intro s hs he
    have hrank := S.lower_strict ω (hs.le.trans ht)
    have hlt := ((S.lower 0).domain ω s).1.trans_lt (hrank (bot_lt_iff_ne_bot.mpr hi'))
    change S.lower.raw s ω i = wall at he
    exact (ne_of_gt hlt) he

theorem upper_mem_closedChart (ω : Ω) {t : ℝ≥0} (ht : t ≤ S.cutoff ω) (i : Fin (n+1)) :
    S.rawX t ω i ∈ Icc wall xCut := by
  have hXY := S.interlaces ω ht
  refine ⟨((S.lower i).domain ω t).1.trans (hXY.1 i),?_⟩
  by_cases hi : i = Fin.last n
  · subst i
    let q (t : ℝ≥0) (ω : Ω) := xCut-S.rawX t ω (Fin.last n)
    have hqC : Continuous (q · ω) :=
      continuous_const.sub ((continuous_apply (Fin.last n)).comp (S.upper.continuous ω))
    have hq₀ : 0 ≤ q 0 ω := by
      change 0 ≤ xCut-(S.upper.equation (Fin.last n)).path 0 ω
      rw [S.upper.initial]
      exact sub_nonneg.mpr (S.upper_init_inside _).le
    exact sub_nonneg.mp (closedExit_sensor_nonneg_through q T ω hqC hq₀ t
      (ht.trans (S.cutoff_le_upper ω)))
  · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
    have hle := (InterlacingWallIndices.equal_weak_incidence hXY).2 i j hj
    exact hle.trans (((S.lower j).domain ω t).2.trans S.yCut_lt_xCut.le)

/-- The actual lower equation through the common cutoff, with the
inactive right support moved beyond the lower chart. The old right
push vanishes even when its old bound is hit at the stop. -/
def lowerEquation (U : ℝ≥0) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (YB i) (hYB i) ℱ (hYBa i) (hindY i) σ d
      (fun _ => ContinuousMap.const _ wall) (fun _ => ContinuousMap.const _ xCut)
      (fun ω => min U (S.cutoff ω)) :=
  let A := (S.lower i).equation
  A.restrictPrefixWithSupport (fun ω => min U (S.cutoff ω))
    (Eventually.of_forall fun ω => (min_le_right _ _).trans (S.cutoff_le_horizon ω))
    (fun _ => ContinuousMap.const _ wall) (fun _ => ContinuousMap.const _ xCut)
    (Eventually.of_forall fun ω t _ => ((S.lower i).domain ω t).1)
    (Eventually.of_forall fun ω t _ => ((S.lower i).domain ω t).2.trans S.yCut_lt_xCut.le)
    (by
      filter_upwards [A.lower_contact] with ω hc
      exact ae_restrict_of_ae_restrict_of_subset
        (Iic_subset_Iic.mpr ((min_le_right _ _).trans (S.cutoff_le_horizon ω))) hc)
    (by
      filter_upwards [S.inactive_pushes,A.upper_zero] with ω hP h₀
      let κ := min U (S.cutoff ω)
      have h₁ : A.upperPush ω κ = 0 := (hP κ (min_le_right _ _)).2 i |>.1
      have hMeasure : (A.upperPush ω).measure.restrict (Iic κ) = 0 := by
        apply Measure.restrict_eq_zero.mpr
        rw [Reflection.stieltjes_measure_Iic_nnreal,h₁,h₀,sub_self,ENNReal.ofReal_zero]
      change ∀ᵐ t ∂(A.upperPush ω).measure.restrict (Iic κ), A.path t ω = _
      simp only [hMeasure,ae_zero,Filter.eventually_bot])

def upperEquation (U : ℝ≥0) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i) σ b
      (lo i) (upWall i) (fun ω => min U (S.cutoff ω)) :=
  (S.upper.equation i).restrictPrefix (fun ω => min U (S.cutoff ω))
    (Eventually.of_forall fun ω => (min_le_right _ _).trans (S.cutoff_le_horizon ω))
    (lo i) (upWall i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

open CompactStage (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

def lowerBarrier : (Fin (n+1) ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim lo (fun _ _ => ContinuousMap.const _ wall)

def upperBarrier : (Fin (n+1) ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim upWall (fun _ _ => ContinuousMap.const _ xCut)

/-- The common-cutoff equations in literal block-row order. U is the
deterministic observation cap, strictly below the backwards heat time. -/
def blockEquation (U : ℝ≥0) (i : Fin (n+1) ⊕ Fin (n+1)) :
    ReflectedPrefixEquation P (stageBrownian (XB := XB) (YB := YB) i)
      (stageBrownian_isBrownian (hXB := hXB) (hYB := hYB) i) ℱ
      (stageBrownian_adapted (hXBa := hXBa) (hYBa := hYBa) i)
      (stageBrownian_increment (hindX := hindX) (hindY := hindY) i)
      σ (Sum.elim (fun _ => b) (fun _ => d) i) (S.lowerBarrier i) (S.upperBarrier i)
      (fun ω => min U (S.cutoff ω)) :=
  match i with
  | .inl i => S.upperEquation U i
  | .inr i => S.lowerEquation U i

def blockPath (t : ℝ≥0) (ω : Ω) : (Fin (n+1) ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (S.rawX t ω) (S.lower.raw t ω)

theorem blockEquation_path (U : ℝ≥0) (i : Fin (n+1) ⊕ Fin (n+1)) :
    (S.blockEquation U i).path = fun t ω => S.blockPath t ω i := by
  cases i <;> rfl

open CompactStage (traceBox)

theorem trace_mem (U : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ min U (S.cutoff ω)) :
    ((t : ℝ),fun i => (S.blockEquation U i).path t ω) ∈ traceBox (n := n) wall xCut U := by
  refine ⟨⟨t.coe_nonneg,NNReal.coe_le_coe.mpr (ht.trans (min_le_left _ _))⟩,?_⟩
  apply mem_univ_pi.mpr
  intro i
  change (S.blockEquation U i).path t ω ∈ Icc wall xCut
  rw [S.blockEquation_path]
  cases i with
  | inl i => exact S.upper_mem_closedChart ω (ht.trans (min_le_right _ _)) i
  | inr i => exact ⟨((S.lower i).domain ω t).1,((S.lower i).domain ω t).2.trans S.yCut_lt_xCut.le⟩

/-- Each X contact is with the actual simultaneous Y coordinate.
Artificial upper contact is excluded by the padded chart. -/
theorem upper_contact_actual_rank (U : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ min U (S.cutoff ω))
    (i : Fin (n+1))
    (h : (S.blockEquation U (.inl i)).path t ω = S.lowerBarrier (.inl i) ω t ∨
      (S.blockEquation U (.inl i)).path t ω = S.upperBarrier (.inl i) ω t) :
    ∃ j : Fin (n+1), (S.blockEquation U (.inl i)).path t ω = (S.blockEquation U (.inr j)).path t ω := by
  have ht' := ht.trans (min_le_right _ _)
  rcases h with h | h
  · exact ⟨i,h.trans (S.lowerWalls_eq_raw ω ht' i)⟩
  · change S.rawX t ω i = upWall i ω t at h
    by_cases hi : i = Fin.last n
    · subst i
      rw [randomUpperWall_last,ContinuousMap.const_apply] at h
      have hb := (S.upper_mem_closedChart ω ht' (Fin.last n)).2
      rw [h] at hb
      exact (not_le_of_gt S.xCut_lt_outer hb).elim
    · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
      rw [randomUpperWall_of_rank _ _ _ _ hj] at h
      exact ⟨j,h.trans (S.lowerWalls_eq_raw ω ht' j)⟩

/-- Every possible lower contact is the actual physical left wall. -/
theorem lower_contact_physical (U : ℝ≥0) (ω : Ω) (t : ℝ≥0) (_ht : t ≤ min U (S.cutoff ω))
    (i : Fin (n+1))
    (h : (S.blockEquation U (.inr i)).path t ω = S.lowerBarrier (.inr i) ω t ∨
      (S.blockEquation U (.inr i)).path t ω = S.upperBarrier (.inr i) ω t) :
    (S.blockEquation U (.inr i)).path t ω = wall := by
  rcases h with h | h
  · exact h
  · change S.lower.raw t ω i = xCut at h
    have hb : S.lower.raw t ω i ≤ yCut := ((S.lower i).domain ω t).2
    rw [h] at hb
    exact (not_le_of_gt S.yCut_lt_xCut hb).elim

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomCompactStage
