module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomJointLifetime

/-! Initial-state lower rows at the actual stopped joint stage converge
to a lower collision or to the exact absorbing right endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ ℱY : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ s) P}
  {hYL : ∀ i, StronglyAdapted ℱY (YB i)}
  {hindL : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱY s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)

set_option quotPrecheck false
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "τ" => C.jointLifetime
local notation "Y" => RandomLowerFamily.path C.lower

/-- The scalar lower path witness in a joint stage is the actual
maximal lower row at every closed stopped observation. -/
theorem rawY_eq_path :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → (S j).lower.raw t ω = Y t ω := by
  filter_upwards [C.lower_comparison] with ω h j t ht
  have hκ : t ≤ RandomLowerFamily.stageClock C.lower (C.gaps.scale j ω) j ω :=
    (ht.trans (C.cutoff_le_lowerStage j ω)).trans_eq (h j).1
  exact ((h j).2 t (hκ.trans (RandomLowerFamily.stageClock_le_physical C.lower _ j ω))).1

/-- Each compact joint cutoff is strictly before every scalar lower
lifetime, even when its closed cap is a spatial exit. -/
theorem cutoff_lt_lower_coordinate_lifetime :
    ∀ᵐ ω ∂P, ∀ j i, (κ j ω : WithTop ℝ≥0) < (C.lower i).lifetime ω := by
  filter_upwards [C.lower_comparison,
    ae_all_iff.mpr fun i => (C.lower i).clock_strict_lt_lifetime] with ω h hlt j i
  have hκ : κ j ω ≤ RandomLowerFamily.stageClock C.lower (C.gaps.scale j ω) j ω :=
    (C.cutoff_le_lowerStage j ω).trans_eq (h j).1
  have hP := hκ.trans (RandomLowerFamily.stageClock_le_physical C.lower _ j ω)
  exact (WithTop.coe_le_coe.mpr ((RandomLowerFamily.le_physicalClock_iff C.lower j ω _).mp hP i)).trans_lt
    (hlt i j)

theorem cutoff_tendsto_of_finite_jointLifetime (ω : Ω)
    (hMono : Monotone fun j => κ j ω) {u : ℝ≥0} (hu : τ ω = (u : WithTop ℝ≥0)) :
    Tendsto (fun j => κ j ω) atTop (𝓝 u) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hr' : (r : WithTop ℝ≥0) < τ ω := (WithTop.coe_lt_coe.mpr hr).trans_eq hu.symm
    obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω r).mp hr'
    exact eventually_atTop.mpr ⟨j,fun m hm => hj.trans_le (hMono hm)⟩
  · intro r hr
    exact Eventually.of_forall fun j => (WithTop.coe_le_coe.mp
      ((le_iSup (fun m => (κ m ω : WithTop ℝ≥0)) j).trans_eq hu)).trans_lt hr

/-- A finite dead observation has either a coincident pair of genuine
lower rows in the half-closed state space, or an actual right absorption,
including death exactly at the observation. -/
theorem capped_cutoff_death_chart (Rd : ScalarDiffusionRegularOn a d I)
    (Dd : ScalarRegularEndpointLimits a d I wall)
    (hMono : ∀ᵐ ω ∂P, Monotone fun j => κ j ω)
    (hLife : τ =ᵐ[P] RandomLowerFamily.lifetime C.lower C.gaps) (T : ℝ≥0) :
    let Z (j : ℕ) (ω : Ω) := (S j).lower.raw (min T (κ j ω)) ω
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      (∃ m : ℕ, (∀ᶠ j in atTop, ∀ i, Z j ω i ∈ Icc wall (C.charts.lower.cutoff m)) ∧
        ∃ i k : Fin (n+1), i ≠ k ∧
          Tendsto (fun j => dist (Z j ω i) (Z j ω k)) atTop (𝓝 0)) ∨
      (∃ i : Fin (n+1), Tendsto (fun j => (Z j ω i : EReal))
        atTop (𝓝 (scalarAbsorbingUpper I)) ∧ ∀ᶠ j in atTop, Z j ω i ∈ I) := by
  intro Z
  filter_upwards [hMono,C.lt_jointLifetime_iff_no_collision hLife,C.rawY_eq_path,
    C.cutoff_lt_lower_coordinate_lifetime,
    RandomLowerFamily.physicalClock_covers_before_lifetimes C.lower,C.lower_comparison,
    ae_all_iff.mpr fun i => (C.lower i).finite_lifetime_tendsto_oppositeEndpoint Rd Dd]
    with ω hm hLive hRaw hLt hCover hCompare hEnd hDead
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp
    (ne_of_lt ((le_of_not_gt hDead).trans_lt (WithTop.coe_lt_top T)))
  have huT : u ≤ T := WithTop.coe_le_coe.mp (hu ▸ le_of_not_gt hDead)
  let r (j : ℕ) := min T (κ j ω)
  have hr (j : ℕ) : r j ≤ κ j ω := min_le_right _ _
  have hTr : Tendsto r atTop (𝓝 u) := by
    have ht := C.cutoff_tendsto_of_finite_jointLifetime ω hm hu.symm
    simpa only [r,min_eq_right huT] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min ht
  have hRawZ (j : ℕ) : Z j ω = Y (r j) ω := hRaw j (r j) (hr j)
  by_cases hphys : ∀ i, (u : WithTop ℝ≥0) < (C.lower i).lifetime ω
  · have hColl : ω ∈ collisionEvent Y u := by
      by_contra h
      exact (lt_irrefl (u : WithTop ℝ≥0)) (hu ▸ (hLive u).mpr ⟨h,hphys⟩)
    obtain ⟨s,hs,hNI⟩ := hColl
    have hsu : s = u := by
      by_contra hne
      have hlt := WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hs hne)
      exact ((hLive s).mp (hu ▸ hlt)).1 ⟨s,le_rfl,hNI⟩
    subst s
    obtain ⟨i,k,he,hne⟩ := Function.not_injective_iff.mp hNI
    obtain ⟨m,hm⟩ := (hCover u).mp hphys
    have hEq (t : ℝ≥0) (ht : t ≤ RandomLowerFamily.physicalClock C.lower m ω) :
        Y t ω = (S m).lower.raw t ω := ((hCompare m).2 t ht).1.symm
    have hC : ContinuousAt (Y · ω) u := by
      apply ((S m).lower.raw_continuous ω).continuousAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hm] with t ht
      exact hEq t ht.le
    refine Or.inl ⟨m,?_,i,k,hne,?_⟩
    · filter_upwards [hTr.eventually (Iio_mem_nhds hm)] with j hj i
      rw [hRawZ j,hEq (r j) hj.le]
      exact ((S m).lower i).domain ω (r j)
    · have hD : Continuous (fun z : Fin (n+1) → ℝ => dist (z i) (z k)) :=
        (continuous_apply i).dist (continuous_apply k)
      have h := (hD.tendsto (Y u ω)).comp (hC.tendsto.comp hTr)
      simpa only [Function.comp_def,he,dist_self,hRawZ] using h
  · push Not at hphys
    obtain ⟨i,hi⟩ := hphys
    have hLower : τ ω ≤ (C.lower i).lifetime ω := iSup_le fun j => (hLt j i).le
    have hAt : (C.lower i).lifetime ω = (u : WithTop ℝ≥0) :=
      hi.antisymm (hu ▸ hLower)
    have hTr' : Tendsto r atTop (𝓝[<] u) := tendsto_nhdsWithin_iff.mpr
      ⟨hTr,Eventually.of_forall fun j => by
        change r j < u
        have h := ((WithTop.coe_le_coe.mpr (hr j)).trans_lt (hLt j i)).trans_eq hAt
        exact WithTop.coe_lt_coe.mp h⟩
    have ht := (hEnd i u hAt).comp hTr'
    change Tendsto (fun j => (Y (r j) ω i : EReal)) atTop (𝓝 (scalarAbsorbingUpper I)) at ht
    have htZ : Tendsto (fun j => (Z j ω i : EReal)) atTop (𝓝 (scalarAbsorbingUpper I)) := by
      simpa only [hRawZ] using ht
    refine Or.inr ⟨i,htZ,?_⟩
    have he : (wall : EReal) ≠ scalarAbsorbingUpper I :=
      C.charts.lower.coe_ne_oppositeEndpoint_of_mem (mem_insert wall I)
    have hN : {((wall : ℝ) : EReal)}ᶜ ∈ 𝓝 (scalarAbsorbingUpper I) :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa only [mem_compl_iff,mem_singleton_iff] using he.symm)
    filter_upwards [htZ.eventually hN] with j hj
    have hMem : Z j ω i ∈ insert wall I := C.charts.lower.chart_subset_state j (((S j).lower i).domain ω (r j))
    rcases hMem with hEq | hMem
    · exact (hj (congrArg Real.toEReal hEq)).elim
    · exact hMem

/-- Topological version of the death readout. -/
theorem capped_cutoff_death_faces (Rd : ScalarDiffusionRegularOn a d I)
    (Dd : ScalarRegularEndpointLimits a d I wall)
    (hMono : ∀ᵐ ω ∂P, Monotone fun j => κ j ω)
    (hLife : τ =ᵐ[P] RandomLowerFamily.lifetime C.lower C.gaps) (T : ℝ≥0) :
    let Z (j : ℕ) (ω : Ω) := (S j).lower.raw (min T (κ j ω)) ω
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ insert wall I ∧
        (∀ᶠ j in atTop, ∀ i, Z j ω i ∈ J) ∧
        ∃ i k : Fin (n+1), i ≠ k ∧
          Tendsto (fun j => dist (Z j ω i) (Z j ω k)) atTop (𝓝 0)) ∨
      (∃ i : Fin (n+1), Tendsto (fun j => (Z j ω i : EReal))
        atTop (𝓝 (scalarAbsorbingUpper I)) ∧ ∀ᶠ j in atTop, Z j ω i ∈ I) := by
  intro Z
  filter_upwards [C.capped_cutoff_death_chart Rd Dd hMono hLife T] with ω h hDead
  rcases h hDead with ⟨m,hJ,hIJ⟩ | hEnd
  · exact Or.inl ⟨Icc wall (C.charts.lower.cutoff m),isCompact_Icc,
      C.charts.lower.chart_subset_state m,hJ,hIJ⟩
  · exact Or.inr hEnd

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence
