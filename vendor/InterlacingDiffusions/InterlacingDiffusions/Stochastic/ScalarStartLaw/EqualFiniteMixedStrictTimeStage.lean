module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedStageGluing
public import InterlacingDiffusions.Stochastic.MovingWallContactAtomlessness

/-! At a positive fixed time neither genuine moving contact carries mass.
The independently driven lower wall may itself reflect at the physical left endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedStage.StageSequence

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
  {a b d : ℝ → ℝ} {l u c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d l u c x y)

set_option quotPrecheck false
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "τ" => C.jointLifetime
local notation "Y" => LowerFamily.path C.lower
local notation "J" => (Fin (n+1) ⊕ Fin (n+1))
local notation "H" => scalarInteriorHorizon
local notation "I" => Ioo l u

/-- Every genuine moving-wall contact is null at a positive fixed time
through the closed compact stop. Both endpoint alternatives of each
reflected lower Picard prefix are covered by scalar atomlessness. -/
theorem fixedTime_raw_strict_movingWalls
    (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b I l) (Dᵤ : ScalarRegularEndpointLimits a b I u)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I l)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω →
      (∀ i, (S j).lower.raw t ω i < (S j).rawX t ω i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k →
        (S j).rawX t ω i < (S j).lower.raw t ω k) := by
  let A (i : Fin (n+1)) := (S j).upperEquation (H j) i
  let B (k : Fin (n+1)) := (S j).lower.equation k
  let yl := C.chart.cutoff j
  let xh := u
  let lo := (S j).lower.stoppedWall (C.delta j)
  let hi := upperWall (S j).lower (C.delta j) xh
  let η (ω : Ω) := min (H j) (κ j ω)
  have hCut (ω : Ω) : η ω = κ j ω :=
    min_eq_right ((S j).cutoff_le_horizon ω)
  have hyDom : Icc l yl \ {l} ⊆ I := C.chart.chart_subset j
  have hSub : Icc l yl ⊆ Icc l u :=
    Icc_subset_Icc le_rfl (S j).cutoff_lt_upperWall.le
  have hRange (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ s ≤ η ω, (A i).path s ω ∈ Icc l u :=
    Eventually.of_forall fun ω s _ => (S j).upper.domain i ω s
  obtain ⟨E⟩ := exists_scalarTwoRegularExtension_of_bcPlus R hlu Dₗ Dᵤ
  obtain ⟨hB,hσ,hσpos,f,hf,hN⟩ := scalarTwoRegularUnitNoise_data E
  have hAo (i k : Fin (n+1)) :=
    (A i).fixedTime_reflectedWallContact_null_of_C2 (B k) (hInd i k) (C.chart.wall_gap j)
      hSub f hf hB (Dd.continuousOn_compact Rd hyDom).2 hσ hσpos hN (hRange i) ht
  have hLo (i : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      (S j).lower.raw t ω i < (S j).rawX t ω i := by
    have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ η ω → s ≤ H j → lo i ω s = (B i).path s ω :=
      Eventually.of_forall fun ω s hs _ => (S j).lowerWalls_eq_raw ω (hs.trans_eq (hCut ω)) i
    have hNull := (hAo i i).1 hWall
    have hAE : ∀ᵐ ω ∂P, ¬ (t ≤ η ω ∧ t ≤ H j ∧ lo i ω t < hi i ω t ∧
        (A i).path t ω = (B i).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
    filter_upwards [hAE] with ω hω hκ
    have hη : t ≤ η ω := hκ.trans_eq (hCut ω).symm
    exact lt_of_le_of_ne (((S j).interlaces ω hκ).1 i) (fun he =>
      hω ⟨hη,hκ.trans ((S j).cutoff_le_horizon ω),C.walls_strictly_separated j i ω t,he.symm⟩)
  have hHi (i k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      (InterlacingWallIndices.equal (n+1)).upper i = some k →
      (S j).rawX t ω i < (S j).lower.raw t ω k := by
    by_cases hik : (InterlacingWallIndices.equal (n+1)).upper i = some k
    · have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ η ω → s ≤ H j → hi i ω s = (B k).path s ω := by
        apply Eventually.of_forall
        intro ω s hs _
        change upperWall (S j).lower (C.delta j) xh i ω s = _
        rw [upperWall_of_rank _ _ _ hik]
        exact (S j).lowerWalls_eq_raw ω (hs.trans_eq (hCut ω)) k
      have hNull := (hAo i k).2 hWall
      have hAE : ∀ᵐ ω ∂P, ¬ (t ≤ η ω ∧ t ≤ H j ∧ lo i ω t < hi i ω t ∧
          (A i).path t ω = (B k).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
      filter_upwards [hAE] with ω hω hκ _
      have hη : t ≤ η ω := hκ.trans_eq (hCut ω).symm
      exact lt_of_le_of_ne ((InterlacingWallIndices.equal_weak_incidence ((S j).interlaces ω hκ)).2 i k hik)
        (fun he => hω ⟨hη,hκ.trans ((S j).cutoff_le_horizon ω),C.walls_strictly_separated j i ω t,he⟩)
    · exact Eventually.of_forall fun _ _ he => (hik he).elim
  filter_upwards [ae_all_iff.mpr hLo,ae_all_iff.mpr fun i => ae_all_iff.mpr (hHi i)]
    with ω hl hu hκ
  exact ⟨fun i => hl i hκ,fun i k => hu i k hκ⟩

/-- On every positive deterministic observation through the closed
cutoff, the genuine right reflecting wall of the last upper coordinate
has no atom. All other upper coordinates are already below the cutoff
of their moving walls. -/
theorem fixedTime_rawX_lt_upper
    (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b I l) (Dᵤ : ScalarRegularEndpointLimits a b I u)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω → ∀ i, (S j).rawX t ω i < u := by
  let i₀ := Fin.last n
  let S' := (S j).upperEquation (H j) i₀
  let hi := upperWall (S j).lower (C.delta j) u
  have hRange : ∀ᵐ ω ∂P, ∀ s ≤ min (H j) (κ j ω), S'.path s ω ∈ Icc l u :=
    Eventually.of_forall fun ω s _ => (S j).upper.domain i₀ ω s
  have hNull := (S'.fixedTime_bothPhysicalWalls_null_of_bcPlus R hlu Dₗ Dᵤ hRange ht).2
  have hNoU : ∀ᵐ ω ∂P, ¬ (t ≤ min (H j) (κ j ω) ∧ hi i₀ ω t = u ∧
      (S j).lower.stoppedWall (C.delta j) i₀ ω t < hi i₀ ω t ∧ S'.path t ω = u) :=
    ae_iff.mpr (by simpa only [not_not] using hNull)
  filter_upwards [hNoU] with ω hu hκ i
  by_cases he : i = i₀
  · subst i
    have hWall : hi i₀ ω t = u := by
      change upperWall (S j).lower (C.delta j) u (Fin.last n) ω t = u
      rw [upperWall_last,ContinuousMap.const_apply]
    apply lt_of_le_of_ne ((S j).upper.domain i₀ ω t).2
    exact fun h => hu ⟨le_min (hκ.trans ((S j).cutoff_le_horizon ω)) hκ,
      hWall,C.walls_strictly_separated j i₀ ω t,h⟩
  · obtain ⟨k,hk⟩ := all_ranked_except_last i he
    have hle := (InterlacingWallIndices.equal_weak_incidence ((S j).interlaces ω hκ)).2 i k hk
    exact (hle.trans ((S j).lower.domain k ω t).2).trans_lt (S j).cutoff_lt_upperWall

/-- The physical left reflection of the lower row has zero fixed-time
atom before death. Interlacing carries this lower interior condition to
X, and the real right reflecting wall has zero atom on the stage. -/
theorem Glued.fixedTime_blockPath_mem_interior (G : Glued C)
    (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b I l) (Dᵤ : ScalarRegularEndpointLimits a b I u)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I l)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → ∀ i, C.blockPath t ω i ∈ I := by
  have hA (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ¬ ((t : WithTop ℝ≥0) < (C.lower i).lifetime ω ∧ Y t ω i = l) := by
    apply ae_iff.mpr
    have h := (C.lower i).fixedTime_singleton_zero_before_lifetime_of_bcPlus Rd Dd ht l
    have hm : Measurable ((C.lower i).path t) :=
      (((C.lower i).path_adapted t).mono (ℱ.le t)).measurable
    rw [Measure.map_apply hm (measurableSet_singleton _),Measure.restrict_apply
      (hm (measurableSet_singleton _))] at h
    have he : {ω | ¬ ¬ ((t : WithTop ℝ≥0) < (C.lower i).lifetime ω ∧ Y t ω i = l)} =
        (C.lower i).path t ⁻¹' {l} ∩ {ω | (t : WithTop ℝ≥0) < (C.lower i).lifetime ω} := by
      ext ω
      simp only [mem_ofPred_eq,not_not,mem_inter_iff,mem_preimage,mem_singleton_iff,LowerFamily.path]
      exact and_comm
    rw [he]
    exact h
  filter_upwards [G.block_paths,C.lt_jointLifetime_iff_no_collision,ae_all_iff.mpr hA,
    ae_all_iff.mpr fun j => C.fixedTime_rawX_lt_upper R hlu Dₗ Dᵤ j ht]
    with ω hp hl ha hu hLive i
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp hLive
  have hL (k : Fin (n+1)) : (S j).lower.raw t ω k ∈ I := by
    have h₁ := (S j).lower.domain k ω t
    have he : ((S j).lower.raw t ω k) = Y t ω k := congrFun (hp j t hj.le) (.inr k)
    exact ⟨lt_of_le_of_ne h₁.1 (fun hn => ha k ⟨((hl t).mp hLive).2 k,he.symm.trans hn.symm⟩),
      h₁.2.trans_lt (S j).cutoff_lt_upperWall⟩
  rw [← hp j t hj.le]
  cases i with
  | inr k => exact hL k
  | inl k => exact ⟨(hL k).1.trans_le (((S j).interlaces ω hj.le).1 k),hu j hj.le k⟩

/-- At every positive deterministic time, the actual surviving block
lies in the strict interior in the exact equal-size merged order. -/
theorem Glued.fixedTime_blockPath_rank_interior (G : Glued C)
    (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b I l) (Dᵤ : ScalarRegularEndpointLimits a b I u)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I l)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      C.blockPath t ω ∘ equalFlowRankEquiv (n+1) ∈ interiorStrictChamber I (2*(n+1)) := by
  filter_upwards [G.block_paths,G.fixedTime_blockPath_mem_interior (C := C) R hlu Dₗ Dᵤ Rd Dd ht,
    ae_all_iff.mpr fun j => C.fixedTime_raw_strict_movingWalls R hlu Dₗ Dᵤ Rd Dd hInd j ht] with ω hp hi hS hτ
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp hτ
  obtain ⟨hL,hU⟩ := hS j hj.le
  refine ⟨?_,fun i => hi hτ (equalFlowRankEquiv (n+1) i)⟩
  rw [← hp j t hj.le]
  change StrictMono (Sum.elim ((S j).rawX t ω) ((S j).lower.raw t ω) ∘ equalFlowRankEquiv (n+1))
  apply InterlacingWallIndices.strictMono_equal_rank_of_incidence ((S j).rawX t ω) ((S j).lower.raw t ω)
  · intro i k he
    have hEq : i = k := Option.some.inj he
    subst k
    exact hL i
  · exact hU

end InterlacingDiffusions.Stochastic.EqualFiniteMixedStage.StageSequence
