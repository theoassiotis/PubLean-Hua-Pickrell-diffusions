module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomClock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomLowerBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCollision

/-! The cofinal lower-only clocks have the physical first right hit or
first lower collision as their joint lifetime. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n : ℕ}
  (raw : ℕ → ℝ≥0 → Ω → Fin (n+1) → ℝ) (y : Ω → Fin (n+1) → ℝ)
  (c u : ℝ)

local notation "κ" => clock raw y c u
local notation "q" => sensor raw y c u
local notation "T" => scalarInteriorHorizon

private theorem sensor_pos_mono_of_eq {j k : ℕ} (hjk : j ≤ k) (hCu : c ≤ u)
    {ω : Ω} {t : ℝ≥0} (hy : StrictMono (y ω)) (hraw : StrictMono (raw j t ω))
    (he : raw j t ω = raw k t ω) (hpos : 0 < q j t ω) : 0 < q k t ω := by
  have hr := (lt_min_iff.mp hpos).1
  have hg := (lt_min_iff.mp hpos).2
  apply lt_min
  · apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    intro i hi
    exact (hr.trans_le (Finset.inf'_le _ hi)).trans_le (by
      rw [← he]
      exact sub_le_sub_right (rightCap_monotone hCu hjk) _)
  · have hg' := RandomInitialWalls.adjacentGapControl_mono_at_ordered
      (RandomInitialWalls.gapParameter_pos hy k)
      (RandomInitialWalls.gapParameter_antitone hy hjk) hraw
    change 0 < 1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (raw j t ω) at hg
    change 0 < 1 - adjacentGapControl (RandomInitialWalls.gapParameter y k ω) (raw k t ω)
    rw [← he]
    exact hg.trans_le (sub_le_sub_left hg' 1)

theorem clock_ae_monotone (hCu : c ≤ u) (hI : ∀ j ω, raw j 0 ω = y ω)
    (hy : ∀ ω, StrictMono (y ω)) (hCut : ∀ ω i, y ω i < c)
    (hc : ∀ j ω, Continuous (raw j · ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (T j) (T k), raw j t ω = raw k t ω) :
    ∀ᵐ ω ∂P, Monotone (fun j => κ j ω) := by
  filter_upwards [hAgree] with ω hag j k hjk
  by_contra! hbad
  let r := κ k ω
  have hrj : r < κ j ω := hbad
  have hrT := hrj.trans_le (clock_le_horizon raw y c u j ω)
  have hrK := hrT.trans_le (scalarInteriorHorizon_monotone hjk)
  have hkeep := boundedClosedExitTime_before (q j) (T j) ω r hrj
  have hbreak := boundedClosedExitTime_touch (q k) (T k) ω
    (sensor_continuous raw y c u hc k ω) hrK
  have hraw := (raw_before_clock raw y c u hCu hI hy hCut hc j ω hrj.le).1
  have hp := sensor_pos_mono_of_eq raw y c u hjk hCu (hy ω) hraw
    (hag j k r (le_min hrT.le hrK.le)) hkeep
  exact (not_le_of_gt hp) hbreak

/-- The lifetime depends only on the autonomous lower coordinates. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ j, (κ j ω : WithTop ℝ≥0)

local notation "τ" => lifetime raw y c u

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) : (t : WithTop ℝ≥0) < τ ω ↔ ∃ j, t < κ j ω :=
  lt_iSup_iff.trans (exists_congr fun _ => WithTop.coe_lt_coe)

theorem lifetime_pos (hCu : c ≤ u) (hI : ∀ j ω, raw j 0 ω = y ω)
    (hy : ∀ ω, StrictMono (y ω)) (hCut : ∀ ω i, y ω i < c)
    (hc : ∀ j ω, Continuous (raw j · ω)) (ω : Ω) :
    (0 : WithTop ℝ≥0) < τ ω :=
  (lt_lifetime_iff raw y c u ω 0).mpr ⟨0,clock_pos raw y c u hCu hI hy hCut hc 0 ω⟩

theorem lifetime_isStoppingTime (𝒢 : Filtration ℝ≥0 mΩ)
    (hA : ∀ j, StronglyAdapted 𝒢 (raw j)) (hyM : Measurable[𝒢 0] y)
    (hc : ∀ j ω, Continuous (raw j · ω)) : IsStoppingTime 𝒢 τ := by
  intro t
  have heq : {ω | τ ω ≤ (t : WithTop ℝ≥0)} = ⋂ j, {ω | (κ j ω : WithTop ℝ≥0) ≤ t} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iInter fun j => clock_isStoppingTime raw y c u 𝒢 hA hyM hc j t

variable (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)

/-- A single continuous lower path gives the exact first killing event.
Its reflecting left wall never causes killing. -/
theorem lt_lifetime_iff_physical_lower (hCu : c < u) (hI : ∀ j ω, raw j 0 ω = y ω)
    (hy : ∀ ω, StrictMono (y ω)) (hCut : ∀ ω i, y ω i < c)
    (hc : ∀ j ω, Continuous (raw j · ω)) (hY0 : ∀ ω, Y 0 ω = y ω)
    (hYc : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (hEq : ∀ᵐ ω ∂P, ∀ j t, t ≤ T j → Y t ω = raw j t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω ↔
      ω ∉ collisionEvent Y t ∧ ∀ s ≤ t, ∀ i, Y s ω i < u := by
  filter_upwards [hYc,hEq] with ω hY hE t
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := (lt_lifetime_iff raw y c u ω t).mp ht
    have hS (s : ℝ≥0) (hs : s ≤ t) :
        StrictMono (Y s ω) ∧ ∀ i, Y s ω i < u := by
      rw [hE j s (hs.trans (hj.le.trans (clock_le_horizon raw y c u j ω)))]
      have hr := raw_before_clock raw y c u hCu.le hI hy hCut hc j ω (hs.trans hj.le)
      exact ⟨hr.1,fun i => (hr.2 i).trans_lt (rightCap_lt hCu j)⟩
    exact ⟨fun ⟨s,hs,hn⟩ => hn (hS s hs).1.injective,fun s hs => (hS s hs).2⟩
  · rintro ⟨hN,hRight⟩
    have hStrict (s : ℝ≥0) (hs : s ≤ t) : StrictMono (Y s ω) := by
      apply strictMono_of_no_collision (Y · ω) hY
      · rw [hY0]
        exact hy ω
      · intro r hr
        by_contra hn
        exact hN ⟨r,hr.trans hs,hn⟩
    have hG : ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ t,
        2 * RandomInitialWalls.gapParameter y j ω ≤ Y s ω i.succ-Y s ω i.castSucc := by
      apply Filter.eventually_all.mpr
      intro i
      let g (s : ℝ≥0) := Y s ω i.succ-Y s ω i.castSucc
      have hg : Continuous g :=
        ((continuous_apply i.succ).comp hY).sub ((continuous_apply i.castSucc).comp hY)
      obtain ⟨r,hr,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
        (nonempty_Icc.mpr zero_le) hg.continuousOn
      have hp : 0 < g r := sub_pos.mpr (hStrict r hr.2 i.castSucc_lt_succ)
      filter_upwards [(RandomInitialWalls.gapParameter_tendsto y ω).eventually
        (Iio_mem_nhds (by linarith : (0:ℝ) < g r/2))] with j hj s hs
      exact (show 2 * RandomInitialWalls.gapParameter y j ω ≤ g r by
        have h : RandomInitialWalls.gapParameter y j ω < g r/2 := hj
        linarith).trans (hmin ⟨zero_le,hs⟩)
    have hR : ∀ᶠ j : ℕ in atTop, ∀ i : Fin (n+1), ∀ s ≤ t, Y s ω i < rightCap c u j := by
      apply Filter.eventually_all.mpr
      intro i
      obtain ⟨r,hr,hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMaxOn
        (nonempty_Icc.mpr zero_le) ((continuous_apply i).comp hY).continuousOn
      filter_upwards [(rightCap_tendsto c u).eventually (Ioi_mem_nhds (hRight r hr.2 i))]
        with j hj s hs
      exact (hmax ⟨zero_le,hs⟩).trans_lt hj
    obtain ⟨j₀,hj₀⟩ := LowerFamily.horizon_exists t
    have hT : ∀ᶠ j : ℕ in atTop, t < T j :=
      (eventually_ge_atTop j₀).mono fun j hj => hj₀.trans_le (scalarInteriorHorizon_monotone hj)
    obtain ⟨j,hG',hR',hT'⟩ := (hG.and (hR.and hT)).exists
    apply (lt_lifetime_iff raw y c u ω t).mpr
    refine ⟨j,?_⟩
    by_contra! h
    let s := κ j ω
    have hs : s ≤ t := h
    have hEqS := hE j s (hs.trans hT'.le)
    have htouch := boundedClosedExitTime_touch (q j) (T j) ω
      (sensor_continuous raw y c u hc j ω) (hs.trans_lt hT')
    have hQ : 0 < q j s ω := by
      apply lt_min
      · apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
        intro i _
        rw [← hEqS]
        exact sub_pos.mpr (hR' i s hs)
      · unfold RandomInitialWalls.gapSensor
        rw [← hEqS,(adjacentGapControl_properties _ (RandomInitialWalls.gapParameter_pos (hy ω) j)
          (Y s ω)).2.1 (fun i => hG' i s hs),sub_zero]
        exact zero_lt_one
    exact (not_le_of_gt hQ) htouch

/-- A finite lifetime lands on a lower collision or the physical
absorbing wall. -/
theorem killing_face
    (hL : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω ↔
      ω ∉ collisionEvent Y t ∧ ∀ s ≤ t, ∀ i, Y s ω i < u)
    (hY : ∀ᵐ ω ∂P, ∀ t i, Y t ω i ≤ u) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, τ ω = (L : WithTop ℝ≥0) →
      (¬ Function.Injective (Y L ω)) ∨ ∃ i, Y L ω i = u := by
  filter_upwards [hL,hY] with ω hLive hZ L hLω
  have hDead : ¬ (ω ∉ collisionEvent Y L ∧ ∀ s ≤ L, ∀ i, Y s ω i < u) :=
    fun h => (lt_irrefl (L : WithTop ℝ≥0)) (((hLive L).mpr h).trans_eq hLω)
  by_cases hCol : ω ∈ collisionEvent Y L
  · obtain ⟨s,hs,hc⟩ := hCol
    have he : s = L := by
      by_contra! hn
      exact ((hLive s).mp ((WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hs hn)).trans_eq hLω.symm)).1
        ⟨s,le_rfl,hc⟩
    exact Or.inl (he ▸ hc)
  · have hAbs : ¬ ∀ s ≤ L, ∀ i, Y s ω i < u := fun h => hDead ⟨hCol,h⟩
    push Not at hAbs
    obtain ⟨s,hs,i,hi⟩ := hAbs
    have he : s = L := by
      by_contra! hn
      have hLive' := (hLive s).mp ((WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hs hn)).trans_eq hLω.symm)
      exact (not_le_of_gt (hLive'.2 s le_rfl i)) hi
    exact Or.inr ⟨i,he ▸ (hZ s i).antisymm hi⟩

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage
