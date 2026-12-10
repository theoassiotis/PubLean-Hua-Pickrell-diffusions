module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageCompact

/-! Artificial left cutoffs and positive-gap stops exhaust precisely the
lower first collision. Right physical reflection never contributes a death. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {n : ℕ} {I : Set ℝ} {wall : ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : LowerRow ℱ n I wall y)

theorem clock_strict_lt_collisionTime {δ l : ℝ} (hδ : 0 < δ)
    (hgap : ∀ ω (i : Fin n), 2*δ ≤ y ω i.succ-y ω i.castSucc)
    (T : ℝ≥0) (ω : Ω) :
    (clock G δ l T ω : WithTop ℝ≥0) < G.collisionTime ω := by
  apply (G.lt_collisionTime_iff ω _).mpr
  rintro ⟨s,hs,hcoll⟩
  exact hcoll (strictMono_through G hδ hgap T ω s hs).injective

variable (E : ScalarOneWallExhaustion I false wall) (δ : ℕ → ℝ)

def lifetime (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ j, (clock G (δ j) (E.cutoff j) (scalarInteriorHorizon j) ω : WithTop ℝ≥0)

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime G E δ ω ↔
      ∃ j, t < clock G (δ j) (E.cutoff j) (scalarInteriorHorizon j) ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

theorem lifetime_isStoppingTime : IsStoppingTime ℱ (lifetime G E δ) := by
  intro t
  have he : {ω | lifetime G E δ ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (clock G (δ j) (E.cutoff j) (scalarInteriorHorizon j) ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => clock_isStoppingTime G (δ j) (E.cutoff j) (scalarInteriorHorizon j) t

private theorem eventually_uniform_gaps (ω : Ω) (t : ℝ≥0)
    (hstrict : ∀ s ≤ t, StrictMono (G.path s ω)) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ s ≤ t, ∀ i : Fin n,
      2*δ j ≤ G.path s ω i.succ-G.path s ω i.castSucc := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ t,
      2*δ j ≤ G.path s ω i.succ-G.path s ω i.castSucc := by
    apply Filter.eventually_all.mpr
    intro i
    let g (s : ℝ≥0) := G.path s ω i.succ-G.path s ω i.castSucc
    have hg : Continuous g :=
      ((continuous_apply i.succ).comp (G.continuous ω)).sub
        ((continuous_apply i.castSucc).comp (G.continuous ω))
    obtain ⟨s,hs,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
      (nonempty_Icc.mpr zero_le) hg.continuousOn
    have hspos : 0 < g s := sub_pos.mpr (hstrict s hs.2 i.castSucc_lt_succ)
    have hh : ∀ᶠ j : ℕ in atTop, δ j < g s/2 := hδ0.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hh] with j hj q hq
    exact (show 2*δ j ≤ g s by linarith).trans (hmin ⟨zero_le,hq⟩)
  exact h.mono fun _ hj s hs i => hj i s hs

/-- Compact continuous paths stay strictly above sufficiently distant
artificial left cutoffs, even when they touch the right physical wall. -/
theorem eventually_uniform_left (ω : Ω) (t : ℝ≥0) :
    ∀ᶠ j : ℕ in atTop, ∀ s ≤ t, ∀ i : Fin (n+1), E.cutoff j < G.path s ω i := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ i : Fin (n+1), ∀ s ≤ t, E.cutoff j < G.path s ω i := by
    apply Filter.eventually_all.mpr
    intro i
    let g (s : ℝ≥0) := G.path s ω i
    have hg : Continuous g := (continuous_apply i).comp (G.continuous ω)
    obtain ⟨s,hs,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
      (nonempty_Icc.mpr zero_le) hg.continuousOn
    obtain ⟨N,hN⟩ : ∃ N, E.cutoff N < g s := by
      rcases G.domain ω s i with he | hi
      · refine ⟨0, ?_⟩
        change E.cutoff 0 < G.path s ω i
        rw [he]
        exact E.wall_gap 0
      · exact E.covers _ hi
    filter_upwards [eventually_ge_atTop N] with j hj q hq
    exact ((E.ordered N j hj).trans_lt hN).trans_le (hmin ⟨zero_le,hq⟩)
  exact h.mono fun _ hj s hs i => hj i s hs

/-- Strict stage survival means no lower collision through the closed
observation interval; no condition excludes right-wall contact. -/
theorem lt_lifetime_iff_no_collision (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc)
    (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime G E δ ω ↔ ω ∉ collisionEvent G.path t := by
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := (lt_lifetime_iff G E δ ω t).mp ht
    exact (G.lt_collisionTime_iff ω t).mp
      ((WithTop.coe_lt_coe.mpr hj).trans (clock_strict_lt_collisionTime G (hδ j) (hgap j) _ ω))
  · intro hnc
    have hy : StrictMono (y ω) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ)<2) (hδ 0)).trans_le (hgap 0 ω i))
    have hstrict (s : ℝ≥0) (hs : s ≤ t) : StrictMono (G.path s ω) :=
      strictMono_of_no_collision (fun r => G.path r ω) (G.continuous ω)
        ((G.initial ω).symm ▸ hy) s (fun r hr => by
          by_contra hbad
          exact hnc ⟨r,hr.trans hs,hbad⟩)
    have hev := (eventually_uniform_gaps G δ ω t hstrict hδ0).and (eventually_uniform_left G E ω t)
    obtain ⟨k,hk⟩ := eventually_atTop.mp hev
    obtain ⟨j,hj⟩ := exists_nat_ge t
    let m := max j k
    have hmT : t < scalarInteriorHorizon m :=
      hj.trans_lt ((lt_add_one _).trans_le (scalarInteriorHorizon_monotone (le_max_left j k)))
    apply (lt_lifetime_iff G E δ ω t).mpr
    refine ⟨m,?_⟩
    by_contra! hbad
    have htouch := boundedClosedExitTime_touch (sensor G (δ m) (E.cutoff m))
      (scalarInteriorHorizon m) ω (sensor_continuous G _ _ ω) (hbad.trans_lt hmT)
    have he := hk m (le_max_right j k)
    have hzero := (adjacentGapControl_properties (δ m) (hδ m)
      (G.path (clock G (δ m) (E.cutoff m) (scalarInteriorHorizon m) ω) ω)).2.1 (he.1 _ hbad)
    have hsp : 0 < regularWallVectorSensor (fun _ : Fin (n+1) => false) (fun _ => true)
        (E.cutoff m) wall (G.path (clock G (δ m) (E.cutoff m) (scalarInteriorHorizon m) ω) ω) := by
      apply regularWallVectorSensor_pos_iff.mpr
      intro i
      exact ⟨fun _ => he.2 _ hbad i, fun h => Bool.noConfusion h⟩
    have hpos : 0 < sensor G (δ m) (E.cutoff m)
        (clock G (δ m) (E.cutoff m) (scalarInteriorHorizon m) ω) ω := by
      simpa only [sensor,interlacingGapSensor,hzero,sub_zero] using lt_min zero_lt_one hsp
    exact (not_le_of_gt hpos) htouch

/-- Exact cofinal physical lifetime: only the first lower collision kills. -/
theorem lifetime_eq_collisionTime (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc) (ω : Ω) :
    lifetime G E δ ω = G.collisionTime ω := by
  apply le_antisymm
  · exact iSup_le fun j => (clock_strict_lt_collisionTime G (hδ j) (hgap j) _ ω).le
  · by_contra! h
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
    have hLive := (G.lt_collisionTime_iff ω t).mp (ht ▸ h)
    have hlt := (lt_lifetime_iff_no_collision G E δ hδ hδ0 hgap ω t).mpr hLive
    exact (lt_irrefl (t : WithTop ℝ≥0)) (hlt.trans_eq ht.symm)

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
