module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStageGluing

/-! The source coefficients and genuine regulator contacts on the glued
equal-size process, on each surviving prefix. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage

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
local notation "τ" => C.jointLifetime
local notation "Y" => LowerFamily.path C.lower
local notation "J" => (Fin (n+1) ⊕ Fin (n+1))
local notation "H" => scalarInteriorHorizon

/-- The original upward regulators, including precisely the lower
coordinate's reflecting physical regulator at Y₁. -/
def blockLowerPush (t : ℝ≥0) (ω : Ω) : J → ℝ :=
  Sum.elim (C.upperLowerPush t ω) (fun i => (C.lower i).push t ω)

/-- No autonomous lower coordinate has a right reflecting regulator. -/
def blockUpperPush (t : ℝ≥0) (ω : Ω) : J → ℝ :=
  Sum.elim (C.upperUpperPush t ω) (fun _ => 0)

theorem block_pushes_adapted :
    StronglyAdapted ℱ C.blockLowerPush ∧ StronglyAdapted ℱ C.blockUpperPush := by
  obtain ⟨hl,hu⟩ := C.upper_pushes_adapted
  constructor
  · intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i => exact (measurable_pi_apply i).comp (hl t).measurable
    | inr i => exact ((C.lower i).push_adapted t).measurable
  · intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i => exact (measurable_pi_apply i).comp (hu t).measurable
    | inr _ => exact measurable_const

/-- The physical lower contacts permitted in the source SDER. -/
def lowerContact (t : ℝ≥0) (ω : Ω) : J → Prop :=
  Sum.elim (fun i => C.upperPath t ω i = Y t ω i)
    (fun i => i = 0 ∧ Y t ω i = wall)

/-- The genuine downward contact is only at the next Y rank. -/
def upperContact (t : ℝ≥0) (ω : Ω) : J → Prop :=
  Sum.elim (fun i => ∃ j, (InterlacingWallIndices.equal (n+1)).upper i = some j ∧
    C.upperPath t ω i = Y t ω j) (fun _ => False)

theorem Glued.block_push_paths (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i : J,
      ((S j).blockEquation (H j) i).lowerPush ω t = C.blockLowerPush t ω i ∧
        ((S j).blockEquation (H j) i).upperPush ω t = C.blockUpperPush t ω i := by
  have hInactive := ae_all_iff.mpr fun j => (S j).inactive_pushes
  filter_upwards [G.patches,C.lower_comparison,hInactive] with ω hp hc hI j t ht i
  cases i with
  | inl i => exact (hp j t ht i).2
  | inr i =>
    have hLower : t ≤ LowerFamily.stageClock C.lower (C.delta j) j ω :=
      (ht.trans (C.cutoff_le_lowerStage j ω)).trans_eq (hc j).1
    exact ⟨((hc j).2 t (hLower.trans (LowerFamily.stageClock_le_physical C.lower _ j ω))).2 i,
      ((hI j t ht).2 i).1⟩

/-- Of the autonomous lower pushes, only the first coordinate can
reflect. The final upper coordinate has no genuine upper push. -/
theorem Glued.inactive_pushes (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      C.upperUpperPush t ω (Fin.last n) = 0 ∧ ∀ i ≠ 0, (C.lower i).push t ω = 0 := by
  filter_upwards [G.block_push_paths,ae_all_iff.mpr fun j => (S j).inactive_pushes] with ω hp hI t ht
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp ht
  exact ⟨(hp j t hj.le (.inl (Fin.last n))).2.symm.trans (hI j t hj.le).1,
    fun i hi => (hp j t hj.le (.inr i)).1.symm.trans (((hI j t hj.le).2 i).2 hi)⟩

/-- Before each joint stop, the canonical integrands and equations of
both rows are literally the source SDE with the patched regulators. -/
theorem Glued.original_equation_prefix (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i : J,
      let Q := (S j).blockEquation (H j) i
      Q.noise t ω = Real.sqrt (2*a (C.blockPath t ω i)) ∧
      C.blockPath t ω i - Sum.elim x y i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), Sum.elim (fun _ => b) (fun _ => d) i (C.blockPath r.toNNReal ω i)) -
        (C.blockLowerPush t ω i - C.blockUpperPush t ω i) =
          continuousLocalIto (stageBrownian_isBrownian (hXB := hXB) (hYB := hYB) i) ℱ
            (stageBrownian_adapted (hXBa := hXBa) (hYBa := hYBa) i)
            (stageBrownian_increment (hindX := hindX) (hindY := hindY) i)
            Q.noise Q.noise_adapted Q.noise_continuous t ω := by
  have hE := ae_all_iff.mpr (fun j => ae_all_iff.mpr fun i =>
    ((S j).blockEquation (H j) i).integral_equation)
  have hN := ae_all_iff.mpr (fun j => ae_all_iff.mpr fun i =>
    ((S j).blockEquation (H j) i).noise_prefix)
  have hD := ae_all_iff.mpr (fun j => ae_all_iff.mpr fun i =>
    ((S j).blockEquation (H j) i).drift_prefix)
  filter_upwards [G.block_paths,G.block_push_paths,hE,hN,hD] with ω hp hReg he hn hd j t ht i
  let Q := (S j).blockEquation (H j) i
  have hCut (s : ℝ≥0) (hs : s ≤ κ j ω) : s ≤ min (H j) (κ j ω) :=
    le_min (hs.trans ((S j).cutoff_le_horizon ω)) hs
  have hPath (s : ℝ≥0) (hs : s ≤ κ j ω) : Q.path s ω = C.blockPath s ω i := by
    exact (congrFun (congrFun ((S j).blockEquation_path (H j) i) s) ω).trans (congrFun (hp j s hs) i)
  have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ), Q.drift r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), Sum.elim (fun _ => b) (fun _ => d) i (C.blockPath r.toNNReal ω i) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ κ j ω :=
      (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    exact (hd j i r.toNNReal (hCut _ hrt)).trans (congrArg (Sum.elim (fun _ => b) (fun _ => d) i) (hPath _ hrt))
  have hEq := he j i t (hCut _ ht)
  change Q.path t ω - Q.path 0 ω - (∫ r in Ioc (0 : ℝ) (t : ℝ), Q.drift r.toNNReal ω) -
    (Q.lowerPush ω t - Q.upperPush ω t) = _ at hEq
  rw [hPath t ht,hPath 0 bot_le,C.blockPath_initial,hDrift,(hReg j t ht i).1,(hReg j t ht i).2] at hEq
  exact ⟨(hn j i t (hCut _ ht)).trans (congrArg (fun x => Real.sqrt (2*a x)) (hPath t ht)),hEq⟩

/-- Continuous normalized Stieltjes representatives of the actual
regulators have the exact source support on every surviving finite prefix. -/
theorem Glued.local_regulators (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < τ ω → ∀ i : J,
      ∃ l u : StieltjesFunction ℝ≥0, Continuous l ∧ Continuous u ∧ l 0 = 0 ∧ u 0 = 0 ∧
        (∀ s ≤ T, l s = C.blockLowerPush s ω i ∧ u s = C.blockUpperPush s ω i) ∧
        (∀ᵐ s ∂l.measure.restrict (Iic T), C.lowerContact s ω i) ∧
        (∀ᵐ s ∂u.measure.restrict (Iic T), C.upperContact s ω i) := by
  have hQ (j : ℕ) (i : J) :=
    let Q := (S j).blockEquation (H j) i
    Q.continuous_lower.and (Q.continuous_upper.and (Q.lower_zero.and (Q.upper_zero.and
      (Q.lower_contact.and Q.upper_contact))))
  filter_upwards [G.block_paths,G.block_push_paths,ae_all_iff.mpr fun j => ae_all_iff.mpr (hQ j)]
    with ω hP hReg hEt T hT i
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω T).mp hT
  let Q := (S j).blockEquation (H j) i
  obtain ⟨hl,hu,hl0,hu0,hL,hU⟩ := hEt j i
  have hT' : T ≤ min (H j) (κ j ω) := le_min (hj.le.trans ((S j).cutoff_le_horizon ω)) hj.le
  have hrestrict (k : StieltjesFunction ℝ≥0) :
      k.measure.restrict (Iic T) ≤ k.measure.restrict (Iic (min (H j) (κ j ω))) :=
    Measure.restrict_mono (Iic_subset_Iic.mpr hT') le_rfl
  refine ⟨Q.lowerPush ω,Q.upperPush ω,hl,hu,hl0,hu0,fun s hs => hReg j s (hs.trans hj.le) i,?_,?_⟩
  · filter_upwards [(hrestrict (Q.lowerPush ω)).absolutelyContinuous.ae_le hL,
      ae_restrict_mem measurableSet_Iic] with s he hs
    have hs' : s ≤ min (H j) (κ j ω) := hs.trans hT'
    have hEq := hP j s (hs.trans hj.le)
    cases i with
    | inl i =>
      change (S j).rawX s ω i = (S j).lower.stoppedWall (C.delta j) i ω s at he
      rw [(S j).lowerWalls_eq_raw ω (hs.trans hj.le) i] at he
      exact (congrFun hEq (.inl i)).symm.trans (he.trans (congrFun hEq (.inr i)))
    | inr i =>
      have hc := (S j).lower_contact_physical (H j) ω s hs' i (Or.inl he)
      change (S j).lower.raw s ω i = wall at hc
      refine ⟨?_,(congrFun hEq (.inr i)).symm.trans hc⟩
      by_contra hne
      have h0 : (0 : Fin (n+1)) < i := lt_of_le_of_ne (Fin.zero_le i) (fun h => hne h.symm)
      have hM := (S j).lower.raw_strictMono (C.delta j) (C.delta_positive j) (C.initial_gap j) ω
        ((hs.trans hj.le).trans ((S j).cutoff_le_lower ω)) h0
      rw [hc] at hM
      exact (not_lt_of_ge ((S j).lower.domain 0 ω s).1) hM
  · filter_upwards [(hrestrict (Q.upperPush ω)).absolutelyContinuous.ae_le hU,
      ae_restrict_mem measurableSet_Iic] with s he hs
    have hEq := hP j s (hs.trans hj.le)
    cases i with
    | inl i =>
      change (S j).rawX s ω i = upperWall (S j).lower (C.delta j) (C.charts.outer.cutoff j) i ω s at he
      by_cases hLast : i = Fin.last n
      · subst i
        rw [upperWall_last,ContinuousMap.const_apply] at he
        have hb := ((S j).upper_mem_closedChart ω (hs.trans hj.le) (Fin.last n)).2
        rw [he] at hb
        exact (not_le_of_gt (C.charts.inner_lt_outer j) hb).elim
      · obtain ⟨k,hk⟩ := all_ranked_except_last i hLast
        rw [upperWall_of_rank _ _ _ hk,(S j).lowerWalls_eq_raw ω (hs.trans hj.le) k] at he
        exact ⟨k,hk,(congrFun hEq (.inl i)).symm.trans (he.trans (congrFun hEq (.inr k)))⟩
    | inr i =>
      change (S j).lower.raw s ω i = C.charts.inner.cutoff j at he
      have hb : (S j).lower.raw s ω i ≤ C.charts.lower.cutoff j := ((S j).lower.domain i ω s).2
      rw [he] at hb
      exact (not_le_of_gt (C.charts.lower_lt_inner j) hb).elim

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.StageSequence

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage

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

/-- Source coefficients, actual equations, cofinality and patching for
the entire equal-size regular absorbing primal left SDER. -/
theorem exists_source_gluedStage [P.IsComplete]
    {a b : ℝ → ℝ} {I : Set ℝ} {wall c k v : ℝ} {x y : Fin (n+1) → ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k v = ⊤)
    (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, wall < z)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b I)
    (hd : LipschitzOnWith Ly (fun z => deriv a z-b z) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ i, y i ∈ insert wall I)
    (hyRank : StrictMono y) (hxy : equalInterlaces x y) :
    ∃ d, EqOn d (fun z => deriv a z-b z) I ∧ ScalarDiffusionRegularOn a d I ∧
      ScalarRegularEndpointLimits a d I wall ∧
      ∃ C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
        (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
        (fun p => Real.sqrt (2*a p)) b d I wall c x y,
        C.Glued := by
  obtain ⟨d,hde,Rd,Dd⟩ := D.exists_dual_extension R
  have hLd : LipschitzOnWith Ly d I := lipschitzOnWith_iff_dist_le_mul.mpr (fun p hp q hq => by
    rw [hde hp,hde hq]
    exact hd.dist_le_mul p hp q hq)
  obtain ⟨C⟩ := exists_stageSequence_of_bcPlus
    (P := P) (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    R Rd D Dd hc hWall hSide Lx Ly hb hLd hρ hNoise hNull hPaths hx hy hyRank hxy
  exact ⟨d,hde,Rd,Dd,C,C.glued_of_bcPlus R D hc hk hv hSigma Lx hb hρ hNoise⟩

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
