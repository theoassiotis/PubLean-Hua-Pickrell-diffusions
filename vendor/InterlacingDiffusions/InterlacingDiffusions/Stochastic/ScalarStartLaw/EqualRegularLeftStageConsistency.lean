module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStageSequence
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStageReadout
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency

/-! The constructed upper paths and both original moving pushes agree
on shared compact prefixes, including the simultaneous left contact. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage.StageSequence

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
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)

set_option quotPrecheck false
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "σ" => (fun z => Real.sqrt (2*a z))
local notation "lo" => (fun j => (S j).lower.stoppedWall (C.delta j))
local notation "hi" => (fun j => upperWall (S j).lower (C.delta j) (C.charts.outer.cutoff j))

/-- The actual numeric lower clock carried by each upper construction. -/
def lowerStageClock (j : ℕ) : Ω → ℝ≥0 :=
  lowerClock (S j).lower.raw (C.delta j) (C.charts.lower.cutoff j) (scalarInteriorHorizon j)

theorem cutoff_le_lowerStage (j : ℕ) (ω : Ω) : κ j ω ≤ C.lowerStageClock j ω :=
  (S j).cutoff_le_lower ω

theorem lowerStageClock_ae_monotone :
    ∀ᵐ ω ∂P, Monotone (fun j => C.lowerStageClock j ω) := by
  filter_upwards [C.lower_comparison, LowerFamily.stageClock_ae_monotone C.lower C.delta
    C.delta_positive C.delta_antitone C.initial_gap] with ω hE hM j k hjk
  change lowerClock (S j).lower.raw (C.delta j) (C.charts.lower.cutoff j)
    (scalarInteriorHorizon j) ω ≤ lowerClock (S k).lower.raw (C.delta k)
      (C.charts.lower.cutoff k) (scalarInteriorHorizon k) ω
  rw [(hE j).1,(hE k).1]
  exact hM hjk

/-- The frozen genuine walls agree with the one common maximal lower
row throughout the actual compact joint prefix. -/
theorem lowerWalls_eq_path :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ C.lowerStageClock j ω →
      ∀ i, lo j i ω t = LowerFamily.path C.lower t ω i := by
  filter_upwards [C.lower_comparison] with ω h j t ht i
  have hκ : t ≤ LowerFamily.stageClock C.lower (C.delta j) j ω := ht.trans_eq (h j).1
  have hP := (h j).2 t (hκ.trans (LowerFamily.stageClock_le_physical C.lower _ j ω))
  exact congrFun ((walls_eq_raw (S j).lower.raw (C.delta j) (C.charts.lower.cutoff j)
    (scalarInteriorHorizon j) ω ht).trans hP.1) i

theorem walls_strictly_separated (j : ℕ) (i : Fin (n+1)) (ω : Ω) (s : ℝ≥0) :
    lo j i ω s < hi j i ω s := by
  change (S j).lower.stoppedWall (C.delta j) i ω s <
    upperWall (S j).lower (C.delta j) (C.charts.outer.cutoff j) i ω s
  by_cases h : i = Fin.last n
  · subst i
    rw [upperWall_last,ContinuousMap.const_apply]
    exact ((S j).lower.stoppedWall_domain (C.delta j) (Fin.last n) ω s).2.trans_lt
      ((C.charts.lower_lt_inner j).trans (C.charts.inner_lt_outer j))
  · obtain ⟨k,hk⟩ := all_ranked_except_last i h
    rw [upperWall_of_rank _ _ _ hk]
    exact (S j).lower.stoppedWall_strictMono (C.delta j) (C.delta_positive j) (C.initial_gap j) ω s
      ((InterlacingWallIndices.equal (n+1)).ordered i i k (InterlacingWallIndices.equal_lower _) hk)

private theorem stages_agree_ordered
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Lx : ℝ≥0) (hb : LipschitzOnWith Lx b I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    {j k : ℕ} (hjk : j ≤ k) :
    ∀ᵐ ω ∂P, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      (S j).rawX t ω i = (S k).rawX t ω i ∧
        ((S j).upper.equation i).lowerPush ω t = ((S k).upper.equation i).lowerPush ω t ∧
        ((S j).upper.equation i).upperPush ω t = ((S k).upper.equation i).upperPush ω t := by
  let q (t : ℝ≥0) (ω : Ω) := min ((S j).sensor t ω) ((S k).sensor t ω)
  let T := min (scalarInteriorHorizon j) (scalarInteriorHorizon k)
  let η := boundedClosedExitTime q T
  have hη (ω : Ω) : η ω = min (κ j ω) (κ k ω) := by
    simpa only [(S j).cutoff_eq_closedExit,(S k).cutoff_eq_closedExit] using
      boundedClosedExitTime_min_sensor_horizon (S j).sensor (S k).sensor _ _ ω
  have hqa : StronglyAdapted ℱ q := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((S j).sensor_adapted t).prodMk ((S k).sensor_adapted t))
  have hqc : ∀ᵐ ω ∂P, Continuous (q · ω) :=
    Eventually.of_forall fun ω => ((S j).sensor_continuous ω).min ((S k).sensor_continuous ω)
  have hCutJ (ω : Ω) : η ω ≤ κ j ω := (hη ω).trans_le (min_le_left _ _)
  have hCutK (ω : Ω) : η ω ≤ κ k ω := (hη ω).trans_le (min_le_right _ _)
  have hJ (ω : Ω) : η ω ≤ scalarInteriorHorizon j := (hCutJ ω).trans ((S j).cutoff_le_horizon ω)
  have hK (ω : Ω) : η ω ≤ scalarInteriorHorizon k := (hCutK ω).trans ((S k).cutoff_le_horizon ω)
  have hL : ∀ᵐ ω ∂P, ∀ t ≤ η ω, ∀ i, lo j i ω t = lo k i ω t := by
    filter_upwards [C.lowerWalls_eq_path] with ω h t ht i
    exact (h j t (ht.trans ((hCutJ ω).trans (C.cutoff_le_lowerStage j ω))) i).trans
      (h k t (ht.trans ((hCutK ω).trans (C.cutoff_le_lowerStage k ω))) i).symm
  have hU : ∀ᵐ ω ∂P, ∀ t ≤ η ω, ∀ i,
      hi j i ω t ≤ hi k i ω t ∧
        ((S j).rawX t ω i = hi j i ω t → (S j).rawX t ω i = hi k i ω t) := by
    filter_upwards [hL] with ω hl t ht i
    by_cases h : i = Fin.last n
    · subst i
      rw [upperWall_last,upperWall_last,ContinuousMap.const_apply,ContinuousMap.const_apply]
      refine ⟨C.charts.outer.ordered j k hjk,fun he => ?_⟩
      have hb := ((S j).upper_mem_closedChart ω (ht.trans (hCutJ ω)) (Fin.last n)).2
      rw [he] at hb
      exact (not_le_of_gt (C.charts.inner_lt_outer j) hb).elim
    · obtain ⟨i',hi'⟩ := all_ranked_except_last i h
      rw [upperWall_of_rank _ _ _ hi',upperWall_of_rank _ _ _ hi',hl t ht i']
      exact ⟨le_rfl,id⟩
  let E₀ := Icc wall (C.charts.outer.cutoff k)
  have hSubset : Icc wall (C.charts.outer.cutoff j) ⊆ E₀ := C.charts.outer.chart_mono hjk
  obtain ⟨hbC,_,hNC⟩ := D.compact_coefficients R true (C.charts.outer.wall_gap k)
    (C.charts.outer.chart_subset k) Lx hb hρ hNoise
  have hB (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      (S j).rawX t ω i = (S k).rawX t ω i ∧
        ((S j).upper.equation i).lowerPush ω t = ((S k).upper.equation i).lowerPush ω t ∧
        ((S j).upper.equation i).upperPush ω t = ((S k).upper.equation i).upperPush ω t := by
    let A := (S j).upper.equation i
    let B' := (S k).upper.equation i
    let A' := A.restrictPrefixOfContact η (Eventually.of_forall hJ) (lo k i) (hi k i)
      (by
        filter_upwards [hL,A.lower_bound] with ω he hb t ht
        rw [← he t ht i]
        exact hb t (ht.trans (hJ ω)))
      (by
        filter_upwards [hU,A.upper_bound] with ω he hb t ht
        exact (hb t (ht.trans (hJ ω))).trans (he t ht i).1)
      (hL.mono fun _ h t ht he => he.trans (h t ht i))
      (hU.mono fun _ h t ht he => (h t ht i).2 he)
    let B'' := B'.restrictPrefix η (Eventually.of_forall hK) (lo k i) (hi k i)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    have hInit : A'.path 0 =ᵐ[P] B''.path 0 :=
      Eventually.of_forall fun ω => ((S j).upper.initial i ω).trans ((S k).upper.initial i ω).symm
    exact A'.path_push_unique_of_contact B'' hqa hqc hρ 2
      (by simpa only [NNReal.coe_ofNat] using hNC)
      (Eventually.of_forall fun ω t _ => hSubset ((S j).upper.domain i ω t))
      (Eventually.of_forall fun ω t _ => (S k).upper.domain i ω t) Lx hbC hInit
      (Eventually.of_forall fun ω t _ => C.walls_strictly_separated k i ω t)
  filter_upwards [ae_all_iff.mpr hB] with ω h t ht i
  exact h i t (ht.trans_eq (hη ω).symm)

/-- Every pair of actual upper charts shares the literal reflected
process and its two original regulators up to their smaller stop. -/
theorem stages_agree
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Lx : ℝ≥0) (hb : LipschitzOnWith Lx b I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      (S j).rawX t ω i = (S k).rawX t ω i ∧
        ((S j).upper.equation i).lowerPush ω t = ((S k).upper.equation i).lowerPush ω t ∧
        ((S j).upper.equation i).upperPush ω t = ((S k).upper.equation i).upperPush ω t := by
  have hOrd (j k : ℕ) :
      ∀ᵐ ω ∂P, j ≤ k → ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
        (S j).rawX t ω i = (S k).rawX t ω i ∧
          ((S j).upper.equation i).lowerPush ω t = ((S k).upper.equation i).lowerPush ω t ∧
          ((S j).upper.equation i).upperPush ω t = ((S k).upper.equation i).upperPush ω t := by
    by_cases h : j ≤ k
    · exact (C.stages_agree_ordered R D Lx hb hρ hNoise h).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ a => (h a).elim
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hOrd j)] with ω h j k t ht i
  rcases le_total j k with hjk | hkj
  · exact h j k hjk t ht i
  · obtain ⟨hx,hl,hu⟩ := h k j hkj t (by simpa only [min_comm] using ht) i
    exact ⟨hx.symm,hl.symm,hu.symm⟩

/-- Before the lower stop, an early joint exit can only be the last X
reaching its interior right cutoff. -/
theorem upper_hit_at_early_cutoff (j : ℕ) (ω : Ω)
    (hEarly : κ j ω < C.lowerStageClock j ω) :
    (S j).rawX (κ j ω) ω (Fin.last n) = C.charts.inner.cutoff j := by
  have hH : κ j ω < scalarInteriorHorizon j :=
    hEarly.trans_le (boundedClosedExitTime_le _ _ _)
  let r (t : ℝ≥0) (ω : Ω) := C.charts.inner.cutoff j - (S j).rawX t ω (Fin.last n)
  have heq : κ j ω = boundedClosedExitTime r (scalarInteriorHorizon j) ω := by
    have he := jointClock_eq_min (S j).lower.raw (C.delta j) (C.charts.lower.cutoff j)
      (scalarInteriorHorizon j) (S j).rawX (C.charts.inner.cutoff j) ω
    change κ j ω = min (C.lowerStageClock j ω) _ at he
    rw [he]
    apply min_eq_right
    by_contra! h
    exact hEarly.ne (he.trans (min_eq_left h.le))
  have hc : Continuous (r · ω) :=
    continuous_const.sub ((continuous_apply (Fin.last n)).comp ((S j).upper.continuous ω))
  have ht : boundedClosedExitTime r (scalarInteriorHorizon j) ω < scalarInteriorHorizon j :=
    heq ▸ hH
  have h := boundedClosedExitTime_touch r _ ω hc ht
  change r (boundedClosedExitTime r (scalarInteriorHorizon j) ω) ω ≤ 0 at h
  rw [← heq] at h
  exact (((S j).upper_mem_closedChart ω le_rfl (Fin.last n)).2).antisymm (sub_nonpos.mp h)

/-- The common compact joint stopping times are genuinely nested,
even though the largest X coordinate can stop a finite stage first. -/
theorem cutoff_ae_monotone
    (hAgreement : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω),
      (S j).rawX t ω = (S k).rawX t ω) :
    ∀ᵐ ω ∂P, Monotone (fun j => κ j ω) := by
  filter_upwards [C.lowerStageClock_ae_monotone,hAgreement] with ω hl hm j k hjk
  by_contra! ht
  have hkl : κ k ω < C.lowerStageClock k ω :=
    ht.trans_le ((C.cutoff_le_lowerStage j ω).trans (hl hjk))
  have hAfter := (C.upper_hit_at_early_cutoff k ω hkl).ge
  have hBefore := boundedClosedExitTime_before
    (fun t ω => C.charts.inner.cutoff j-(S j).rawX t ω (Fin.last n)) (scalarInteriorHorizon j) ω
    (κ k ω) (ht.trans_le ((S j).cutoff_le_upper ω))
  have hSame := congrFun (hm j k (κ k ω) (le_min ht.le le_rfl)) (Fin.last n)
  rw [← hSame] at hAfter
  exact (not_lt_of_ge ((C.charts.inner.ordered j k hjk).trans hAfter)) (sub_pos.mp hBefore)

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.StageSequence
