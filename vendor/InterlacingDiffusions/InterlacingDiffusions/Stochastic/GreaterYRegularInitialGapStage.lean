module

public import InterlacingDiffusions.Stochastic.GreaterYRegularRandomJoinedPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomGeometry
public import InterlacingDiffusions.Stochastic.GreaterYRegularRandomStageLifetime

/-! Cofinal physical lower stages for a random initial row. The two
physical endpoints remain reflecting; the exhaustion dies only at a
collision of lower ranks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : EqualFiniteMixedRandomStage.LowerFamily P B hB ℱ hBa hind a d l u y)
  (J : EqualRegularLeftStage.RandomStageGaps ℱ y)

/-- The gap sensor selected by the initial measurable index. -/
def sensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  interlacingGapSensor (J.scale j ω) (G.raw j) t ω

theorem sensor_adapted (j : ℕ) : StronglyAdapted ℱ (sensor G J j) := by
  intro t
  exact (adapted_initial_nat_select J.index J.measurable_index
    (fun q => interlacingGapSensor (EqualRegularLeftStage.initialGapScale (q+j)) (G.raw j))
    (fun q => ((interlacingGapControl_process ℱ _ (G.raw j)
      (G.raw_adapted j) (G.raw_continuous j)).2.2.1).adapted) t).stronglyMeasurable

theorem sensor_continuous (j : ℕ) (ω : Ω) : Continuous (sensor G J j · ω) :=
  (interlacingGapControl_process ℱ (J.scale j ω) (G.raw j)
    (G.raw_adapted j) (G.raw_continuous j)).2.2.2 ω

/-- The selected positive-gap clock, with no physical endpoint exit. -/
def clock (j : ℕ) (ω : Ω) : ℝ≥0 :=
  interlacingGapExit (J.scale j ω) (G.raw j) (scalarInteriorHorizon j) ω

theorem clock_le_horizon (j : ℕ) (ω : Ω) :
    clock G J j ω ≤ scalarInteriorHorizon j := boundedClosedExitTime_le _ _ _

theorem clock_isStoppingTime (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (clock G J j ω : WithTop ℝ≥0)) :=
  isStoppingTime_initial_nat_select J.index J.measurable_index
    (fun q ω => (interlacingGapExit (EqualRegularLeftStage.initialGapScale (q+j))
      (G.raw j) (scalarInteriorHorizon j) ω : WithTop ℝ≥0))
    (fun q => interlacingGapExit_isStoppingTime ℱ _ (G.raw j) (G.raw_adapted j)
      (G.raw_continuous j) (scalarInteriorHorizon j))

theorem raw_strictMono (j : ℕ) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ clock G J j ω) : StrictMono (G.raw j t ω) := by
  let V (s : ℝ≥0) (_ : Unit) := G.raw j s ω
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hg := interlacingGapExit_gaps (J.scale j ω) (J.positive j ω) V
    (fun _ => G.raw_continuous j ω)
    (fun _ i => by simpa only [V,G.raw_initial] using J.initial_gap j ω i)
    (scalarInteriorHorizon j) () t ht i
  exact sub_pos.mp ((J.positive j ω).trans_le hg)

/-- Only the gap parameter is selected on the time-zero partition. -/
def stoppedWall (j : ℕ) (i : Fin (n+1)) (ω : Ω) : C(ℝ≥0,ℝ) :=
  GreaterYRegularRandomCompactStage.stoppedWall (G j) (J.scale j ω) i ω

theorem stoppedWall_adapted (j : ℕ) (i : Fin (n+1)) :
    Adapted ℱ (fun t ω => stoppedWall G J j i ω t) :=
  adapted_initial_nat_select J.index J.measurable_index
    (fun q t ω => GreaterYRegularRandomCompactStage.stoppedWall (G j)
      (EqualRegularLeftStage.initialGapScale (q+j)) i ω t)
    (fun q => GreaterYRegularRandomCompactStage.stoppedWall_adapted (G j) _ i)

theorem stoppedWall_initial (j : ℕ) (i : Fin (n+1)) (ω : Ω) :
    stoppedWall G J j i ω 0 = y ω i :=
  GreaterYRegularRandomCompactStage.stoppedWall_initial (G j) _ i ω

theorem stoppedWall_domain (j : ℕ) (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) :
    stoppedWall G J j i ω t ∈ Icc l u := (G j i).domain ω _

theorem stoppedWalls_separated (j : ℕ) (i : Fin n) (ω : Ω) (t : ℝ≥0) :
    stoppedWall G J j i.castSucc ω t < stoppedWall G J j i.succ ω t :=
  raw_strictMono G J j ω (min_le_right t _) i.castSucc_lt_succ

/-- The frozen selected wall is the actual patched physical lower row. -/
theorem stoppedWall_eq_path (ω : Ω)
    (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω)
    (j : ℕ) (i : Fin (n+1)) (t : ℝ≥0) :
    stoppedWall G J j i ω t = G.path (min t (clock G J j ω)) ω i := by
  change G.raw j (min t (clock G J j ω)) ω i = _
  rw [hp j _ ((min_le_right _ _).trans (clock_le_horizon G J j ω))]

private theorem gapControl_mono {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    {z : Fin (n+1) → ℝ} (hz : StrictMono z) :
    adjacentGapControl δ z ≤ adjacentGapControl ε z := by
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max le_rfl
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hz i.castSucc_lt_succ).le) hδ hδε

/-- The physical lower gap-stage exhaustion clock. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ j, (clock G J j ω : WithTop ℝ≥0)

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime G J ω ↔ ∃ j, t < clock G J j ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

theorem lifetime_isStoppingTime : IsStoppingTime ℱ (lifetime G J) := by
  intro t
  have he : {ω | lifetime G J ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (clock G J j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => clock_isStoppingTime G J j t

theorem clocks_monotone (ω : Ω) (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω) :
    Monotone (fun j => clock G J j ω) := by
  intro j k hjk
  by_contra! hbad
  let s := clock G J k ω
  have hsJ : s < scalarInteriorHorizon j := hbad.trans_le (clock_le_horizon G J j ω)
  have hsK : s < scalarInteriorHorizon k := hsJ.trans_le (scalarInteriorHorizon_monotone hjk)
  have hRaw : G.raw j s ω = G.raw k s ω :=
    (hp j s hsJ.le).symm.trans (hp k s hsK.le)
  have hmono := raw_strictMono G J j ω hbad.le
  have hbefore := boundedClosedExitTime_before
    (interlacingGapSensor (J.scale j ω) (G.raw j)) (scalarInteriorHorizon j) ω s hbad
  have htouch := boundedClosedExitTime_touch
    (interlacingGapSensor (J.scale k ω) (G.raw k)) (scalarInteriorHorizon k) ω
    ((interlacingGapControl_process ℱ (J.scale k ω) _ (G.raw_adapted k)
      (G.raw_continuous k)).2.2.2 ω) hsK
  change 0 < 1-adjacentGapControl (J.scale j ω) (G.raw j s ω) at hbefore
  change 1-adjacentGapControl (J.scale k ω) (G.raw k s ω) ≤ 0 at htouch
  rw [← hRaw] at htouch
  have hle := gapControl_mono (J.positive k ω) (J.antitone ω hjk) hmono
  linarith

private theorem eventually_uniform_gaps (δ : ℕ → ℝ) (g : ℝ≥0 → Fin (n+1) → ℝ)
    (hg : Continuous g) (t : ℝ≥0) (hstrict : ∀ s ≤ t, StrictMono (g s))
    (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ s ≤ t, ∀ i : Fin n, 2*δ j ≤ g s i.succ-g s i.castSucc := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ t,
      2*δ j ≤ g s i.succ-g s i.castSucc := by
    apply Filter.eventually_all.mpr
    intro i
    let q (s : ℝ≥0) := g s i.succ-g s i.castSucc
    have hq : Continuous q :=
      ((continuous_apply i.succ).comp hg).sub ((continuous_apply i.castSucc).comp hg)
    obtain ⟨s,hs,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
      (nonempty_Icc.mpr zero_le) hq.continuousOn
    have hspos : 0 < q s := sub_pos.mpr (hstrict s hs.2 i.castSucc_lt_succ)
    have hh : ∀ᶠ j : ℕ in atTop, δ j < q s/2 :=
      hδ0.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hh] with j hj r hr
    exact (show 2*δ j ≤ q s by linarith).trans (hmin ⟨zero_le,hr⟩)
  exact h.mono fun _ hj s hs i => hj i s hs

/-- Strict survival is exactly absence of lower collision through the
closed observation prefix. Physical wall contacts impose no killing. -/
theorem lt_lifetime_iff_no_collision (ω : Ω) (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω)
    (hc : Continuous (G.path · ω)) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime G J ω ↔ ω ∉ collisionEvent G.path t := by
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := (lt_lifetime_iff G J ω t).mp ht
    rintro ⟨s,hs,hcoll⟩
    rw [hp j s ((hs.trans hj.le).trans (clock_le_horizon G J j ω))] at hcoll
    exact hcoll (raw_strictMono G J j ω (hs.trans hj.le)).injective
  · intro hnc
    have hy : StrictMono (y ω) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ)<2) (J.positive 0 ω)).trans_le (J.initial_gap 0 ω i))
    have hstrict (s : ℝ≥0) (hs : s ≤ t) : StrictMono (G.path s ω) :=
      strictMono_of_no_collision (fun r => G.path r ω) hc
        ((G.path_initial ω).symm ▸ hy) s (fun r hr => by
          by_contra hbad
          exact hnc ⟨r,hr.trans hs,hbad⟩)
    obtain ⟨k,hk⟩ := eventually_atTop.mp
      (eventually_uniform_gaps (fun j => J.scale j ω) (fun r => G.path r ω) hc t hstrict (J.tends_zero ω))
    obtain ⟨j,hj⟩ := EqualFiniteMixedRandomStage.LowerFamily.horizon_exists t
    let m := max j k
    have hmT : t < scalarInteriorHorizon m := hj.trans_le (scalarInteriorHorizon_monotone (le_max_left j k))
    apply (lt_lifetime_iff G J ω t).mpr
    refine ⟨m,?_⟩
    by_contra! hbad
    have htouch := boundedClosedExitTime_touch (interlacingGapSensor (J.scale m ω) (G.raw m))
      (scalarInteriorHorizon m) ω
      ((interlacingGapControl_process ℱ (J.scale m ω) _ (G.raw_adapted m)
        (G.raw_continuous m)).2.2.2 ω) (hbad.trans_lt hmT)
    have he := hp m (clock G J m ω) (clock_le_horizon G J m ω)
    have hzero := (adjacentGapControl_properties (J.scale m ω) (J.positive m ω)
      (G.path (clock G J m ω) ω)).2.1 (hk m (le_max_right j k) _ hbad)
    change 1-adjacentGapControl (J.scale m ω) (G.raw m (clock G J m ω) ω) ≤ 0 at htouch
    rw [← he,hzero,sub_zero] at htouch
    exact (not_le_of_gt zero_lt_one) htouch

/-- The supremum of actual random physical stage clocks is exactly the
first collision clock of the continuous patched lower row. -/
theorem lifetime_eq_collisionTime (ω : Ω) (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω)
    (hc : Continuous (G.path · ω)) :
    lifetime G J ω = ScalarStartLaw.reflectedFirstCollisionTime G.path ω := by
  apply le_antisymm
  · apply iSup_le
    intro j
    apply le_of_lt
    apply (ScalarStartLaw.lt_reflectedFirstCollisionTime_iff_of_continuous G.path _ ω hc).mpr
    rintro ⟨s,hs,hcoll⟩
    rw [hp j s (hs.trans (clock_le_horizon G J j ω))] at hcoll
    exact hcoll (raw_strictMono G J j ω hs).injective
  · by_contra! h
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
    have hLive := (ScalarStartLaw.lt_reflectedFirstCollisionTime_iff_of_continuous G.path t ω hc).mp (ht ▸ h)
    have hlt := (lt_lifetime_iff_no_collision G J ω hp hc t).mpr hLive
    exact (lt_irrefl (t : WithTop ℝ≥0)) (hlt.trans_eq ht.symm)



section ActualConsistency
variable (hlu : l < u) (Lσ Ld : ℝ≥0)
  (hσ : LipschitzOnWith Lσ (fun z => Real.sqrt (2*a z)) (Icc l u))
  (hd : LipschitzOnWith Ld d (Icc l u))
include hlu Lσ Ld hσ hd

theorem lifetime_ae_eq_collisionTime :
    lifetime G J =ᵐ[P] ScalarStartLaw.reflectedFirstCollisionTime G.path := by
  filter_upwards [GreaterYRegularRandomStage.path_ae_eq_raw G hlu Lσ Ld hσ hd,
    GreaterYRegularRandomStage.path_ae_regular G hlu Lσ Ld hσ hd] with ω hp hc
  exact lifetime_eq_collisionTime G J ω hp hc.1

theorem clocks_ae_monotone : ∀ᵐ ω ∂P, Monotone (fun j => clock G J j ω) := by
  filter_upwards [GreaterYRegularRandomStage.path_ae_eq_raw G hlu Lσ Ld hσ hd] with ω hp
  exact clocks_monotone G J ω hp

theorem stoppedWall_ae_eq_path :
    ∀ᵐ ω ∂P, ∀ j i t, stoppedWall G J j i ω t =
      G.path (min t (clock G J j ω)) ω i := by
  filter_upwards [GreaterYRegularRandomStage.path_ae_eq_raw G hlu Lσ Ld hσ hd] with ω hp j i t
  exact stoppedWall_eq_path G J ω hp j i t
end ActualConsistency

end InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage
