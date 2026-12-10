module

public import InterlacingDiffusions.Stochastic.GreaterYRegularRandomJoinedPrefix
public import InterlacingDiffusions.Stochastic.GreaterYRegularStageLifetime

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

namespace InterlacingDiffusions.Stochastic.GreaterYRegularRandomStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : EqualFiniteMixedRandomStage.LowerFamily P B hB ℱ hBa hind a d l u y)

/-- The actual common gap clock of the physical equations at horizon j. -/
def clock (δ : ℝ) (j : ℕ) : Ω → ℝ≥0 :=
  interlacingGapExit δ (G.raw j) (scalarInteriorHorizon j)

theorem clock_le_horizon (δ : ℝ) (j : ℕ) (ω : Ω) :
    clock G δ j ω ≤ scalarInteriorHorizon j := boundedClosedExitTime_le _ _ _

theorem clock_isStoppingTime (δ : ℝ) (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (clock G δ j ω : WithTop ℝ≥0)) :=
  interlacingGapExit_isStoppingTime ℱ δ (G.raw j) (G.raw_adapted j)
    (G.raw_continuous j) (scalarInteriorHorizon j)

theorem raw_strictMono {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ ω (i : Fin n), 2*δ ≤ y ω i.succ-y ω i.castSucc)
    (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ clock G δ j ω) :
    StrictMono (G.raw j t ω) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hg := interlacingGapExit_gaps δ hδ (G.raw j) (G.raw_continuous j)
    (fun ω i => by rw [G.raw_initial]; exact hgap ω i)
    (scalarInteriorHorizon j) ω t ht i
  exact sub_pos.mp (hδ.trans_le hg)

/-- The compact constructor and lower family read literally the same paths. -/
theorem lowerPath_eq_raw (j : ℕ) :
    GreaterYRegularRandomCompactStage.lowerPath (G j) = G.raw j := rfl

theorem joined_clock_eq (δ : ℝ) (j : ℕ) :
    interlacingGapExit δ (GreaterYRegularRandomCompactStage.lowerPath (G j))
      (scalarInteriorHorizon j) = clock G δ j := rfl

/-- Frozen moving walls are actual observations of the patched lower row,
including at the common stopping time. -/
theorem stoppedWall_eq_path (δ : ℝ) (ω : Ω)
    (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω)
    (j : ℕ) (i : Fin (n+1)) (t : ℝ≥0) :
    GreaterYRegularRandomCompactStage.stoppedWall (G j) δ i ω t =
      G.path (min t (clock G δ j ω)) ω i := by
  change G.raw j (min t (clock G δ j ω)) ω i = _
  rw [hp j _ ((min_le_right _ _).trans (clock_le_horizon G δ j ω))]

private theorem gapControl_mono {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    {z : Fin (n+1) → ℝ} (hz : StrictMono z) :
    adjacentGapControl δ z ≤ adjacentGapControl ε z := by
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max le_rfl
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hz i.castSucc_lt_succ).le) hδ hδε

variable (δ : ℕ → ℝ)

/-- The physical lower gap-stage exhaustion clock. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ j, (clock G (δ j) j ω : WithTop ℝ≥0)

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime G δ ω ↔ ∃ j, t < clock G (δ j) j ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

theorem lifetime_isStoppingTime : IsStoppingTime ℱ (lifetime G δ) := by
  intro t
  have he : {ω | lifetime G δ ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (clock G (δ j) j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => clock_isStoppingTime G (δ j) j t

theorem clocks_monotone (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ)
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc)
    (ω : Ω) (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω) :
    Monotone (fun j => clock G (δ j) j ω) := by
  intro j k hjk
  by_contra! hbad
  let s := clock G (δ k) k ω
  have hsJ : s < scalarInteriorHorizon j := hbad.trans_le (clock_le_horizon G (δ j) j ω)
  have hsK : s < scalarInteriorHorizon k := hsJ.trans_le (scalarInteriorHorizon_monotone hjk)
  have hRaw : G.raw j s ω = G.raw k s ω :=
    (hp j s hsJ.le).symm.trans (hp k s hsK.le)
  have hmono := raw_strictMono G (hδ j) (hgap j) j ω hbad.le
  have hbefore := boundedClosedExitTime_before
    (interlacingGapSensor (δ j) (G.raw j)) (scalarInteriorHorizon j) ω s hbad
  have htouch := boundedClosedExitTime_touch
    (interlacingGapSensor (δ k) (G.raw k)) (scalarInteriorHorizon k) ω
    ((interlacingGapControl_process ℱ (δ k) _ (G.raw_adapted k)
      (G.raw_continuous k)).2.2.2 ω) hsK
  change 0 < 1-adjacentGapControl (δ j) (G.raw j s ω) at hbefore
  change 1-adjacentGapControl (δ k) (G.raw k s ω) ≤ 0 at htouch
  rw [← hRaw] at htouch
  have hle := gapControl_mono (hδ k) (hδm hjk) hmono
  linarith

private theorem eventually_uniform_gaps (g : ℝ≥0 → Fin (n+1) → ℝ)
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
theorem lt_lifetime_iff_no_collision (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc)
    (ω : Ω) (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω)
    (hc : Continuous (G.path · ω)) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime G δ ω ↔ ω ∉ collisionEvent G.path t := by
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := (lt_lifetime_iff G δ ω t).mp ht
    rintro ⟨s,hs,hcoll⟩
    rw [hp j s ((hs.trans hj.le).trans (clock_le_horizon G (δ j) j ω))] at hcoll
    exact hcoll (raw_strictMono G (hδ j) (hgap j) j ω (hs.trans hj.le)).injective
  · intro hnc
    have hy : StrictMono (y ω) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ)<2) (hδ 0)).trans_le (hgap 0 ω i))
    have hstrict (s : ℝ≥0) (hs : s ≤ t) : StrictMono (G.path s ω) :=
      strictMono_of_no_collision (fun r => G.path r ω) hc
        ((G.path_initial ω).symm ▸ hy) s (fun r hr => by
          by_contra hbad
          exact hnc ⟨r,hr.trans hs,hbad⟩)
    obtain ⟨k,hk⟩ := eventually_atTop.mp
      (eventually_uniform_gaps δ (fun r => G.path r ω) hc t hstrict hδ0)
    obtain ⟨j,hj⟩ := EqualFiniteMixedRandomStage.LowerFamily.horizon_exists t
    let m := max j k
    have hmT : t < scalarInteriorHorizon m := hj.trans_le (scalarInteriorHorizon_monotone (le_max_left j k))
    apply (lt_lifetime_iff G δ ω t).mpr
    refine ⟨m,?_⟩
    by_contra! hbad
    have htouch := boundedClosedExitTime_touch (interlacingGapSensor (δ m) (G.raw m))
      (scalarInteriorHorizon m) ω
      ((interlacingGapControl_process ℱ (δ m) _ (G.raw_adapted m)
        (G.raw_continuous m)).2.2.2 ω) (hbad.trans_lt hmT)
    have he := hp m (clock G (δ m) m ω) (clock_le_horizon G (δ m) m ω)
    have hzero := (adjacentGapControl_properties (δ m) (hδ m)
      (G.path (clock G (δ m) m ω) ω)).2.1 (hk m (le_max_right j k) _ hbad)
    change 1-adjacentGapControl (δ m) (G.raw m (clock G (δ m) m ω) ω) ≤ 0 at htouch
    rw [← he,hzero,sub_zero] at htouch
    exact (not_le_of_gt zero_lt_one) htouch

/-- The supremum of actual random physical stage clocks is exactly the
first collision clock of the continuous patched lower row. -/
theorem lifetime_eq_collisionTime (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc)
    (ω : Ω) (hp : ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω)
    (hc : Continuous (G.path · ω)) :
    lifetime G δ ω = ScalarStartLaw.reflectedFirstCollisionTime G.path ω := by
  apply le_antisymm
  · apply iSup_le
    intro j
    apply le_of_lt
    apply (ScalarStartLaw.lt_reflectedFirstCollisionTime_iff_of_continuous G.path _ ω hc).mpr
    rintro ⟨s,hs,hcoll⟩
    rw [hp j s (hs.trans (clock_le_horizon G (δ j) j ω))] at hcoll
    exact hcoll (raw_strictMono G (hδ j) (hgap j) j ω hs).injective
  · by_contra! h
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
    have hLive := (ScalarStartLaw.lt_reflectedFirstCollisionTime_iff_of_continuous G.path t ω hc).mp (ht ▸ h)
    have hlt := (lt_lifetime_iff_no_collision G δ hδ hδ0 hgap ω hp hc t).mpr hLive
    exact (lt_irrefl (t : WithTop ℝ≥0)) (hlt.trans_eq ht.symm)


section ActualConsistency

variable (hlu : l < u) (Lσ Ld : ℝ≥0)
  (hσ : LipschitzOnWith Lσ (fun z => Real.sqrt (2*a z)) (Icc l u))
  (hd : LipschitzOnWith Ld d (Icc l u))

include hlu Lσ Ld hσ hd

/-- Same-driver uniqueness supplies the simultaneous physical prefix
agreement; it is not an additional hypothesis on the construction. -/
theorem path_ae_eq_raw :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω :=
  G.path_eq_raw ((G.prefixes_agree hlu Lσ Ld hσ hd).mono fun _ h j k t ht => (h j k t ht).1)

theorem path_ae_regular :
    ∀ᵐ ω ∂P, Continuous (G.path · ω) ∧ ∀ t i, G.path t ω i ∈ Icc l u :=
  G.path_regular (path_ae_eq_raw G hlu Lσ Ld hσ hd)

/-- The actual frozen physical observations agree with the continuous
patched row simultaneously at every stage, time and rank. -/
theorem stoppedWall_ae_eq_path :
    ∀ᵐ ω ∂P, ∀ j i t,
      GreaterYRegularRandomCompactStage.stoppedWall (G j) (δ j) i ω t =
        G.path (min t (clock G (δ j) j ω)) ω i := by
  filter_upwards [path_ae_eq_raw G hlu Lσ Ld hσ hd] with ω hp j i t
  exact stoppedWall_eq_path G (δ j) ω hp j i t

theorem clocks_ae_monotone (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ)
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc) :
    ∀ᵐ ω ∂P, Monotone (fun j => clock G (δ j) j ω) := by
  filter_upwards [path_ae_eq_raw G hlu Lσ Ld hσ hd] with ω hp
  exact clocks_monotone G δ hδ hδm hgap ω hp

/-- No artificial endpoint lifetime survives in the cofinal random
physical construction. -/
theorem lifetime_ae_eq_collisionTime (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc) :
    lifetime G δ =ᵐ[P] ScalarStartLaw.reflectedFirstCollisionTime G.path := by
  filter_upwards [path_ae_eq_raw G hlu Lσ Ld hσ hd,
    path_ae_regular G hlu Lσ Ld hσ hd] with ω hp hc
  exact lifetime_eq_collisionTime G δ hδ hδ0 hgap ω hp hc.1

theorem collisionTime_isStoppingTime
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    IsStoppingTime ℱ (ScalarStartLaw.reflectedFirstCollisionTime G.path) :=
  ScalarStartLaw.reflectedFirstCollisionTime_isStoppingTime G.path G.path_adapted
    ((path_ae_regular G hlu Lσ Ld hσ hd).mono fun _ h => h.1) hNull

/-- Every live observation is eventually an exact observation of every
later actual compact lower prefix and its frozen walls. -/
theorem eventually_observe_live (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < ScalarStartLaw.reflectedFirstCollisionTime G.path ω →
      ∀ᶠ j : ℕ in atTop, t < clock G (δ j) j ω ∧
        G.raw j t ω = G.path t ω ∧
        ∀ i, GreaterYRegularRandomCompactStage.stoppedWall (G j) (δ j) i ω t = G.path t ω i := by
  filter_upwards [path_ae_eq_raw G hlu Lσ Ld hσ hd,
    path_ae_regular G hlu Lσ Ld hσ hd] with ω hp hc t ht
  have hLife := lifetime_eq_collisionTime G δ hδ hδ0 hgap ω hp hc.1
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G δ ω t).mp (hLife ▸ ht)
  have hm := clocks_monotone G δ hδ hδm hgap ω hp
  filter_upwards [eventually_ge_atTop j] with k hk
  have htk := hj.trans_le (hm hk)
  refine ⟨htk,(hp k t (htk.le.trans (clock_le_horizon G (δ k) k ω))).symm,?_⟩
  intro i
  rw [stoppedWall_eq_path G (δ k) ω hp k i t,min_eq_left htk.le]

end ActualConsistency

end InterlacingDiffusions.Stochastic.GreaterYRegularRandomStage
