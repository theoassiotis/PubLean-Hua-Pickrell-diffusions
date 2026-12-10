module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedCompactStage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStageSequence
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency

/-! Cofinal original finite mixed stages. The common cutoff is solely
a lower stop, so the largest upper coordinate can reflect at the
physical right wall on every stage. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedStage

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

/-- A deterministic cofinal chart and the compact mixed stages. The
scalar lower solutions retain their original pushes on every prefix. -/
structure StageSequence (σ b d : ℝ → ℝ) (l u c : ℝ)
    (x y : Fin (n+1) → ℝ) where
  chart : ScalarOneWallExhaustion (Ioo l u) true l
  delta : ℕ → ℝ
  lower : ∀ i, ScalarOneWallFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i) σ d chart
    (fun _ => y i)
  stages : ∀ j, EqualFiniteMixedStage.CompactStage (P := P) (YB := YB) (hYB := hYB)
    (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB)
    (hXBa := hXBa) (hindX := hindX) σ b d l u (chart.cutoff j) (delta j)
    (scalarInteriorHorizon j) x y
  delta_positive : ∀ j, 0 < delta j
  delta_antitone : Antitone delta
  delta_tends_zero : Tendsto delta atTop (𝓝 0)
  initial_gap : ∀ j (i : Fin n), 2*delta j ≤ y i.succ-y i.castSucc
  lower_comparison : ∀ᵐ ω ∂P, ∀ j,
    (stages j).cutoff ω = LowerFamily.stageClock lower (delta j) j ω ∧
    ∀ t ≤ LowerFamily.physicalClock lower j ω,
      (stages j).lower.raw t ω = LowerFamily.path lower t ω ∧
      ∀ i, ((stages j).lower.equation i).lowerPush ω t = (lower i).push t ω

/-- Cofinal stages exist on the same Brownian basis with these exact
closed-chart and one-wall equations. -/
theorem exists_stageSequence_of_bcPlus [P.IsComplete]
    {a b d : ℝ → ℝ} {l u c : ℝ} {x y : Fin (n+1) → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (Rd : ScalarDiffusionRegularOn a d (Ioo l u))
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Dd : ScalarRegularEndpointLimits a d (Ioo l u) l)
    (hlu : l < u) (hc : c ∈ Ioo l u)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b (Ioo l u)) (hd : LipschitzOnWith Ly d (Ioo l u))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ Ioo l u, ∀ q ∈ Ioo l u, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hx : ∀ i, x i ∈ Icc l u) (hy : ∀ i, y i ∈ Ico l u)
    (hyRank : StrictMono y) (hxy : equalInterlaces x y) :
    Nonempty (StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun p => Real.sqrt (2*a p)) b d l u c x y) := by
  have hl : l ∈ closure (Ioo l u) := by rw [closure_Ioo hlu.ne]; exact ⟨le_rfl,hlu.le⟩
  have hyI (i : Fin (n+1)) : y i ∈ insert l (Ioo l u) := by
    rcases (hy i).1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h,(hy i).2⟩
  obtain ⟨C,_,hY⟩ := EqualRegularLeftStage.exists_charts R.isOpen R.ordConnected hc hl
    (fun _ hz => hz.1) y y hyI hyI
  obtain ⟨δ,hδ,hmono,hzero,hG⟩ := DualInterlacingClock.exists_gapSequence hyRank
  have hFamily (i : Fin (n+1)) : Nonempty
      (ScalarOneWallFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
        (fun p => Real.sqrt (2*a p)) d C.lower (fun _ => y i)) :=
    exists_scalarOneWallFamily_of_bcPlus (hYB i) ℱ (hYBa i) (hindY i) hNull Rd Dd C.lower Ly hd
      hρ hNoise (fun _ => y i) stronglyMeasurable_const
      (fun j _ => ⟨(hy i).1,(hY j i).le⟩) (fun j _ => hY j i)
  let F (i : Fin (n+1)) := (hFamily i).some
  have hStage (j : ℕ) : Nonempty
      (EqualFiniteMixedStage.CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ)
        (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa)
        (hindX := hindX) (fun p => Real.sqrt (2*a p)) b d l u (C.lower.cutoff j) (δ j)
        (scalarInteriorHorizon j) x y) :=
    EqualFiniteMixedStage.exists_compactStage_of_bcPlus R Rd Dₗ Dᵤ Dd
      (C.lower.wall_gap j) (C.lower.cutoff_mem j).2 Lx Ly hb hd hρ hNoise hNull hPaths (hδ j)
      (scalarInteriorHorizon_pos j) (fun i => ⟨(hy i).1,hY j i⟩) (hG j) hx hxy
  let S (j : ℕ) := (hStage j).some
  refine ⟨⟨C.lower,δ,F,S,hδ,hmono,hzero,hG,?_⟩⟩
  exact lowerFamily_compactComparisons C.lower F (fun j => (S j).lower) δ Rd Dd Ly hd hρ hNoise

namespace StageSequence

variable {a b d : ℝ → ℝ} {l u c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d l u c x y)

local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "σ" => (fun z => Real.sqrt (2*a z))
local notation "lo" => (fun j => (S j).lower.stoppedWall (C.delta j))
local notation "hi" => (fun j => upperWall (S j).lower (C.delta j) u)

theorem cutoff_ae_monotone :
    ∀ᵐ ω ∂P, Monotone (fun j => κ j ω) := by
  filter_upwards [C.lower_comparison, LowerFamily.stageClock_ae_monotone C.lower C.delta
    C.delta_positive C.delta_antitone C.initial_gap] with ω hE hM j k hjk
  exact (hE j).1.trans_le ((hM hjk).trans_eq (hE k).1.symm)

/-- There is no further upper cutoff in the mixed case. -/
def jointLifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ j, (κ j ω : WithTop ℝ≥0)

theorem lt_jointLifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < C.jointLifetime ω ↔ ∃ j, t < κ j ω :=
  lt_iSup_iff.trans (exists_congr fun _ => WithTop.coe_lt_coe)

theorem jointLifetime_isStoppingTime : IsStoppingTime ℱ C.jointLifetime := by
  intro t
  have hset : {ω | C.jointLifetime ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (κ j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [jointLifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [hset]
  exact MeasurableSet.iInter fun j => (S j).cutoff_isStoppingTime t

theorem jointLifetime_pos (ω : Ω) : 0 < C.jointLifetime ω := by
  change ((0 : ℝ≥0) : WithTop ℝ≥0) < C.jointLifetime ω
  exact (C.lt_jointLifetime_iff ω 0).2 ⟨0,(S 0).cutoff_pos ω⟩

theorem jointLifetime_eq_lower :
    ∀ᵐ ω ∂P, C.jointLifetime ω = LowerFamily.lifetime C.lower C.delta ω := by
  filter_upwards [C.lower_comparison] with ω he
  exact congrArg iSup (funext fun j => congrArg ((↑) : ℝ≥0 → WithTop ℝ≥0) (he j).1)

theorem lt_jointLifetime_iff_no_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.jointLifetime ω ↔
      ω ∉ collisionEvent (LowerFamily.path C.lower) t ∧
        ∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω := by
  filter_upwards [C.jointLifetime_eq_lower,LowerFamily.lt_lifetime_iff_no_collision
    C.lower C.delta C.delta_positive C.delta_tends_zero C.initial_gap] with ω h hL t
  rw [h]
  exact hL t

theorem lower_eq_path :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
      (S j).lower.raw t ω = LowerFamily.path C.lower t ω ∧
        ∀ i, ((S j).lower.equation i).lowerPush ω t = (C.lower i).push t ω := by
  filter_upwards [C.lower_comparison] with ω h j t ht
  exact (h j).2 t ((ht.trans_eq (h j).1).trans
    (LowerFamily.stageClock_le_physical C.lower _ j ω))

theorem lowerWalls_eq_path :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i, lo j i ω t = LowerFamily.path C.lower t ω i := by
  filter_upwards [C.lower_eq_path] with ω h j t ht i
  exact ((S j).lowerWalls_eq_raw ω ht i).trans (congrFun (h j t ht).1 i)

theorem walls_strictly_separated (j : ℕ) (i : Fin (n+1)) (ω : Ω) (s : ℝ≥0) :
    lo j i ω s < hi j i ω s := by
  change (S j).lower.stoppedWall (C.delta j) i ω s <
    upperWall (S j).lower (C.delta j) u i ω s
  by_cases h : i = Fin.last n
  · subst i
    rw [upperWall_last,ContinuousMap.const_apply]
    exact ((S j).lower.stoppedWall_domain (C.delta j) (Fin.last n) ω s).2.trans_lt
      (S j).cutoff_lt_upperWall
  · obtain ⟨k,hk⟩ := all_ranked_except_last i h
    rw [upperWall_of_rank _ _ _ hk]
    exact (S j).lower.stoppedWall_strictMono (C.delta j) (C.delta_positive j) (C.initial_gap j) ω s
      ((InterlacingWallIndices.equal (n+1)).ordered i i k (InterlacingWallIndices.equal_lower _) hk)

/-- The upper process and both its regulators agree on each shared
cutoff, including genuine reflection at the right endpoint. -/
theorem stages_agree
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lx : ℝ≥0) (hb : LipschitzOnWith Lx b (Ioo l u)) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      (S j).rawX t ω i = (S k).rawX t ω i ∧
        ((S j).upper.equation i).lowerPush ω t = ((S k).upper.equation i).lowerPush ω t ∧
        ((S j).upper.equation i).upperPush ω t = ((S k).upper.equation i).upperPush ω t := by
  obtain ⟨N,hbC,_,hNoise⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dₗ Dᵤ Lx hb
  have hBoth (j k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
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
      exact (h j t (ht.trans (hCutJ ω)) i).trans (h k t (ht.trans (hCutK ω)) i).symm
    have hU : ∀ᵐ ω ∂P, ∀ t ≤ η ω, ∀ i, hi j i ω t = hi k i ω t := by
      filter_upwards [hL] with ω hl t ht i
      by_cases h : i = Fin.last n
      · subst i
        rw [upperWall_last,upperWall_last]
      · obtain ⟨i',hi'⟩ := all_ranked_except_last i h
        rw [upperWall_of_rank _ _ _ hi',upperWall_of_rank _ _ _ hi',hl t ht i']
    have hB (i : Fin (n+1)) :
        ∀ᵐ ω ∂P, ∀ t ≤ η ω,
        (S j).rawX t ω i = (S k).rawX t ω i ∧
          ((S j).upper.equation i).lowerPush ω t = ((S k).upper.equation i).lowerPush ω t ∧
          ((S j).upper.equation i).upperPush ω t = ((S k).upper.equation i).upperPush ω t := by
      let A := (S j).upper.equation i
      let B := (S k).upper.equation i
      let A' := A.restrictPrefix η (Eventually.of_forall hJ) (lo k i) (hi k i)
        (hL.mono fun _ h t ht => h t ht i) (hU.mono fun _ h t ht => h t ht i)
      let B' := B.restrictPrefix η (Eventually.of_forall hK) (lo k i) (hi k i)
        (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
      have hInit : A'.path 0 =ᵐ[P] B'.path 0 :=
        Eventually.of_forall fun ω => ((S j).upper.initial i ω).trans ((S k).upper.initial i ω).symm
      exact A'.path_push_unique_of_contact B' hqa hqc scalarLinearYWModulus N
        (fun x hx y hy _ => hNoise x hx y hy)
        (Eventually.of_forall fun ω t _ => (S j).upper.domain i ω t)
        (Eventually.of_forall fun ω t _ => (S k).upper.domain i ω t) Lx hbC hInit
        (Eventually.of_forall fun ω t _ => C.walls_strictly_separated k i ω t)
    filter_upwards [ae_all_iff.mpr hB] with ω h t ht i
    exact h i t (ht.trans_eq (hη ω).symm)
  exact ae_all_iff.mpr fun j => ae_all_iff.mpr (hBoth j)

end StageSequence
end InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
