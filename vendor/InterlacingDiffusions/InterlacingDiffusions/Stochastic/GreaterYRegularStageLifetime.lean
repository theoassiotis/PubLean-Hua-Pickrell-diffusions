module

public import InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
public import InterlacingDiffusions.Stochastic.DualInterlacingStageGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCollision

/-! The positive-gap compact stages exhaust exactly the physical reflected
lower row up to its first collision. Touching either fixed reflecting
endpoint is allowed throughout every live stage. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a d l u y)

theorem clock_strict_lt_collisionTime {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (T : ℝ≥0) (ω : Ω) :
    (clock G δ T ω : WithTop ℝ≥0) < G.collisionTime ω := by
  apply (G.lt_collisionTime_iff ω _).mpr
  rintro ⟨s,hs,hcoll⟩
  rw [← walls_eq_path G δ T ω hs] at hcoll
  exact hcoll (walls_strictMono G hδ hgap T ω s).injective

private theorem gapControl_le_of_parameter_le {δ ε : ℝ}
    (hδ : 0 < δ) (hδε : δ ≤ ε) {z : Fin (n+1) → ℝ} (hz : StrictMono z) :
    adjacentGapControl δ z ≤ adjacentGapControl ε z := by
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max le_rfl
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hz i.castSucc_lt_succ).le) hδ hδε

/-- Smaller positive gap parameters and larger time caps increase the
common compact clock, on every continuous physical lower path. -/
theorem clock_mono {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hδε : δ ≤ ε)
    (hgap : ∀ i : Fin n, 2*ε ≤ y i.succ-y i.castSucc)
    {T U : ℝ≥0} (hTU : T ≤ U) (ω : Ω) : clock G ε T ω ≤ clock G δ U ω := by
  by_contra! hbad
  let s := clock G δ U ω
  have hsT : s < T := hbad.trans_le (clock_le_horizon G ε T ω)
  have hmono : StrictMono (G.path s ω) := by
    rw [← walls_eq_path G ε T ω hbad.le]
    exact walls_strictMono G hε hgap T ω s
  have hbefore := boundedClosedExitTime_before (interlacingGapSensor ε G.path) T ω s hbad
  have htouch := boundedClosedExitTime_touch (interlacingGapSensor δ G.path) U ω
    ((interlacingGapControl_process ℱ δ G.path G.adapted G.continuous).2.2.2 ω)
    (hsT.trans_le hTU)
  have hle := gapControl_le_of_parameter_le hδ hδε hmono
  change 0 < 1-adjacentGapControl ε (G.path s ω) at hbefore
  change 1-adjacentGapControl δ (G.path s ω) ≤ 0 at htouch
  linarith

variable (δ : ℕ → ℝ)

/-- The actual exhaustion lifetime of the common physical lower stages. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ j, (clock G (δ j) (scalarInteriorHorizon j) ω : WithTop ℝ≥0)

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime G δ ω ↔
      ∃ j, t < clock G (δ j) (scalarInteriorHorizon j) ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

theorem lifetime_isStoppingTime : IsStoppingTime ℱ (lifetime G δ) := by
  intro t
  have he : {ω | lifetime G δ ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (clock G (δ j) (scalarInteriorHorizon j) ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => clock_isStoppingTime G (δ j) (scalarInteriorHorizon j) t

theorem clocks_monotone (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ)
    (hgap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc) (ω : Ω) :
    Monotone (fun j => clock G (δ j) (scalarInteriorHorizon j) ω) := by
  intro j k hjk
  exact clock_mono G (hδ k) (hδ j) (hδm hjk) (hgap j) (scalarInteriorHorizon_monotone hjk) ω

private theorem eventually_uniform_gaps (ω : Ω) (t : ℝ≥0)
    (hstrict : ∀ s ≤ t, StrictMono (G.path s ω)) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ s ≤ t, ∀ i : Fin n, 2*δ j ≤ G.path s ω i.succ-G.path s ω i.castSucc := by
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
    have hh : ∀ᶠ j : ℕ in atTop, δ j < g s/2 :=
      hδ0.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hh] with j hj q hq
    exact (show 2*δ j ≤ g s by linarith).trans (hmin ⟨zero_le,hq⟩)
  exact h.mono fun _ hj s hs i => hj i s hs

/-- Strict survival of the lower compact stages is exactly absence of a
lower collision through the closed observation prefix. -/
theorem lt_lifetime_iff_no_collision (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime G δ ω ↔ ω ∉ collisionEvent G.path t := by
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := (lt_lifetime_iff G δ ω t).mp ht
    exact (G.lt_collisionTime_iff ω t).mp
      ((WithTop.coe_lt_coe.mpr hj).trans (clock_strict_lt_collisionTime G (hδ j) (hgap j) _ ω))
  · intro hnc
    have hy : StrictMono y := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ)<2) (hδ 0)).trans_le (hgap 0 i))
    have hstrict (s : ℝ≥0) (hs : s ≤ t) : StrictMono (G.path s ω) :=
      strictMono_of_no_collision (fun r => G.path r ω) (G.continuous ω)
        ((G.initial ω).symm ▸ hy) s (fun r hr => by
          by_contra hbad
          exact hnc ⟨r,hr.trans hs,hbad⟩)
    obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_uniform_gaps G δ ω t hstrict hδ0)
    obtain ⟨j,hj⟩ := exists_nat_ge t
    let m := max j k
    have hmT : t < scalarInteriorHorizon m :=
      hj.trans_lt ((lt_add_one _).trans_le (scalarInteriorHorizon_monotone (le_max_left j k)))
    apply (lt_lifetime_iff G δ ω t).mpr
    refine ⟨m,?_⟩
    by_contra! hbad
    have htouch := boundedClosedExitTime_touch (interlacingGapSensor (δ m) G.path)
      (scalarInteriorHorizon m) ω
      ((interlacingGapControl_process ℱ (δ m) G.path G.adapted G.continuous).2.2.2 ω)
      (hbad.trans_lt hmT)
    have hzero := (adjacentGapControl_properties (δ m) (hδ m) (G.path (clock G (δ m) (scalarInteriorHorizon m) ω) ω)).2.1
      (hk m (le_max_right j k) _ hbad)
    change 1-adjacentGapControl (δ m) (G.path (clock G (δ m) (scalarInteriorHorizon m) ω) ω) ≤ 0 at htouch
    rw [hzero,sub_zero] at htouch
    exact (not_le_of_gt zero_lt_one) htouch

/-- The common gap-stage lifetime is literally the lower first-collision
clock, with no additional physical endpoint death. -/
theorem lifetime_eq_collisionTime (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc) (ω : Ω) :
    lifetime G δ ω = G.collisionTime ω := by
  apply le_antisymm
  · exact iSup_le fun j => (clock_strict_lt_collisionTime G (hδ j) (hgap j) _ ω).le
  · by_contra! h
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
    have hLive := (G.lt_collisionTime_iff ω t).mp (ht ▸ h)
    have hlt := (lt_lifetime_iff_no_collision G δ hδ hδ0 hgap ω t).mpr hLive
    exact (lt_irrefl (t : WithTop ℝ≥0)) (hlt.trans_eq ht.symm)

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
