module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftCompactStage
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

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage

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
  {σ b d : ℝ → ℝ} {wall yCut xCut outer δ : ℝ} {T : ℝ≥0} {x y : Fin (n+1) → ℝ}
  (S : CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) σ b d wall yCut xCut outer δ T x y)

theorem upper_mem_closedChart (ω : Ω) {t : ℝ≥0} (ht : t ≤ S.cutoff ω) (i : Fin (n+1)) :
    S.rawX t ω i ∈ Icc wall xCut := by
  have hXY := S.interlaces ω ht
  refine ⟨(S.lower.domain i ω t).1.trans (hXY.1 i),?_⟩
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
    exact hle.trans ((S.lower.domain j ω t).2.trans S.yCut_lt_xCut.le)

/-- The actual lower equation through the common cutoff, with the
inactive right support moved beyond the lower chart. The old right
push vanishes even when its old bound is hit at the stop. -/
def lowerEquation (U : ℝ≥0) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (YB i) (hYB i) ℱ (hYBa i) (hindY i) σ d
      (fun _ => ContinuousMap.const _ wall) (fun _ => ContinuousMap.const _ xCut)
      (fun ω => min U (S.cutoff ω)) :=
  let A := S.lower.equation i
  A.restrictPrefixWithSupport (fun ω => min U (S.cutoff ω))
    (Eventually.of_forall fun ω => (min_le_right _ _).trans (S.cutoff_le_horizon ω))
    (fun _ => ContinuousMap.const _ wall) (fun _ => ContinuousMap.const _ xCut)
    (Eventually.of_forall fun ω t _ => (S.lower.domain i ω t).1)
    (Eventually.of_forall fun ω t _ => (S.lower.domain i ω t).2.trans S.yCut_lt_xCut.le)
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
      (S.lower.stoppedWall δ i) (upperWall S.lower δ outer i) (fun ω => min U (S.cutoff ω)) :=
  (S.upper.equation i).restrictPrefix (fun ω => min U (S.cutoff ω))
    (Eventually.of_forall fun ω => (min_le_right _ _).trans (S.cutoff_le_horizon ω))
    (S.lower.stoppedWall δ i) (upperWall S.lower δ outer i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

abbrev stageBrownian := Sum.elim XB YB

omit [IsProbabilityMeasure P] in
include hXB hYB in
theorem stageBrownian_isBrownian (i : Fin (n+1) ⊕ Fin (n+1)) :
    IsBrownianReal (stageBrownian (XB := XB) (YB := YB) i) P := by
  cases i with
  | inl i => exact hXB i
  | inr i => exact hYB i

include hXBa hYBa in
theorem stageBrownian_adapted (i : Fin (n+1) ⊕ Fin (n+1)) :
    StronglyAdapted ℱ (stageBrownian (XB := XB) (YB := YB) i) := by
  cases i with
  | inl i => exact hXBa i
  | inr i => exact hYBa i

omit [IsProbabilityMeasure P] in
include hindX hindY in
theorem stageBrownian_increment (i : Fin (n+1) ⊕ Fin (n+1)) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun sample =>
      stageBrownian (XB := XB) (YB := YB) i t sample -
        stageBrownian (XB := XB) (YB := YB) i s sample) inferInstance) (ℱ s) P := by
  cases i with
  | inl i => exact hindX i s t hst
  | inr i => exact hindY i s t hst

def lowerBarrier : (Fin (n+1) ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (S.lower.stoppedWall δ) (fun _ _ => ContinuousMap.const _ wall)

def upperBarrier : (Fin (n+1) ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (upperWall S.lower δ outer) (fun _ _ => ContinuousMap.const _ xCut)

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

def traceBox (wall xCut : ℝ) (U : ℝ≥0) : Set (ℝ × ((Fin (n+1) ⊕ Fin (n+1)) → ℝ)) :=
  Icc 0 (U : ℝ) ×ˢ pi univ (fun _ => Icc wall xCut)

theorem traceBox_compact (U : ℝ≥0) : IsCompact (traceBox (n := n) wall xCut U) :=
  isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)

theorem trace_mem (U : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ min U (S.cutoff ω)) :
    ((t : ℝ),fun i => (S.blockEquation U i).path t ω) ∈ traceBox (n := n) wall xCut U := by
  refine ⟨⟨t.coe_nonneg,NNReal.coe_le_coe.mpr (ht.trans (min_le_left _ _))⟩,?_⟩
  apply mem_univ_pi.mpr
  intro i
  change (S.blockEquation U i).path t ω ∈ Icc wall xCut
  rw [S.blockEquation_path]
  cases i with
  | inl i => exact S.upper_mem_closedChart ω (ht.trans (min_le_right _ _)) i
  | inr i => exact ⟨(S.lower.domain i ω t).1,(S.lower.domain i ω t).2.trans S.yCut_lt_xCut.le⟩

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
  · change S.rawX t ω i = upperWall S.lower δ outer i ω t at h
    by_cases hi : i = Fin.last n
    · subst i
      rw [upperWall_last,ContinuousMap.const_apply] at h
      have hb := (S.upper_mem_closedChart ω ht' (Fin.last n)).2
      rw [h] at hb
      exact (not_le_of_gt S.xCut_lt_outer hb).elim
    · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
      rw [upperWall_of_rank _ _ _ hj] at h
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
    have hb : S.lower.raw t ω i ≤ yCut := (S.lower.domain i ω t).2
    rw [h] at hb
    exact (not_le_of_gt S.yCut_lt_xCut hb).elim

/-- The literal joint clock's adapted continuous sensor. -/
def sensor : ℝ≥0 → Ω → ℝ :=
  jointSensor S.lower.raw δ yCut S.rawX xCut

theorem cutoff_eq_closedExit : S.cutoff = boundedClosedExitTime S.sensor T := rfl

theorem sensor_continuous (ω : Ω) : Continuous (S.sensor · ω) := by
  have h := lowerSensor_continuous S.lower.raw δ yCut S.lower.raw_continuous ω
  exact h.min (continuous_const.sub ((continuous_apply (Fin.last n)).comp (S.upper.continuous ω)))

theorem sensor_adapted : StronglyAdapted ℱ S.sensor := fun t => by
  have hL := lowerSensor_adapted S.lower.raw δ yCut ℱ S.lower.raw_adapted t
  have hR : StronglyMeasurable[ℱ t] (fun ω => xCut-S.rawX t ω (Fin.last n)) :=
    (show StronglyMeasurable[ℱ t] (fun _ : Ω => xCut) from stronglyMeasurable_const).sub
      ((continuous_apply (Fin.last n)).comp_stronglyMeasurable (S.upper.adapted t))
  exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable (hL.prodMk hR)

/-- The deterministic observation cap is strictly earlier than the
backwards heat time. The scalar analytic chart may enclose the stage chart. -/
theorem traceBox_geometry (wall xCut chartCut : ℝ) (U : ℝ≥0) (θ : ℝ)
    (hTime : (U : ℝ) < θ) (hChart : xCut ≤ chartCut) :
    ∀ z ∈ traceBox (n := n) wall xCut U, 0 < θ-z.1 ∧ ∀ i, z.2 i ∈ Icc wall chartCut :=
  fun _ hz => ⟨sub_pos.mpr (hz.1.2.trans_lt hTime),
    fun i => Icc_subset_Icc le_rfl hChart (mem_univ_pi.mp hz.2 i)⟩

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
