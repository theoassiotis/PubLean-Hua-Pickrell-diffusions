module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftLowerStage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointStages
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStageReadout

/-! An equal-size finite mixed source stage. Only the lower gaps and a
lower right cutoff enter its clock. The last X coordinate reflects at
the genuine right endpoint throughout the stage. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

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

/-- The compact original-coefficient equations with physical lower left
reflection and physical upper right reflection. The moving upper walls
are frozen only at the common lower clock. -/
structure CompactStage (σ b d : ℝ → ℝ) (l u yCut δ : ℝ) (T : ℝ≥0)
    (x y : Fin (n+1) → ℝ) where
  lower : LowerPrefix (P := P) (B := YB) (hB := hYB) (ℱ := ℱ) (hBa := hYBa) (hind := hindY)
    σ d l yCut T y
  upper : CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b l u T
    (lower.stoppedWall δ) (upperWall lower δ u) (fun i _ => x i)
  lowerWall_lt_cutoff : l < yCut
  cutoff_lt_upperWall : yCut < u
  positive_gap : 0 < δ
  positive_horizon : 0 < T
  lower_init_gap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc
  lower_init_inside : ∀ i, y i < yCut

/-- Construct the literal compact mixed stage from the checked original
coefficients. No artificial upper-coordinate cutoff is used. -/
theorem exists_compactStage_of_bcPlus [P.IsComplete]
    {a b d : ℝ → ℝ} {l u yCut δ : ℝ} {T : ℝ≥0} {x y : Fin (n+1) → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (Rd : ScalarDiffusionRegularOn a d (Ioo l u))
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Dd : ScalarRegularEndpointLimits a d (Ioo l u) l)
    (hyCut : l < yCut) (hCutU : yCut < u)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b (Ioo l u)) (hd : LipschitzOnWith Ly d (Ioo l u))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ Ioo l u, ∀ q ∈ Ioo l u, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hδ : 0 < δ) (hT : 0 < T) (hy : ∀ i, y i ∈ Ico l yCut)
    (hGap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (hx : ∀ i, x i ∈ Icc l u) (hxy : equalInterlaces x y) :
    Nonempty (CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun p => Real.sqrt (2*a p)) b d l u yCut δ T x y) := by
  let σ (z : ℝ) := Real.sqrt (2*a z)
  have hyChart : Icc l yCut \ {l} ⊆ Ioo l u := fun _ hz =>
    ⟨lt_of_le_of_ne hz.1.1 (Ne.symm (by simpa only [mem_singleton_iff] using hz.2)),
      hz.1.2.trans_lt hCutU⟩
  obtain ⟨F⟩ : Nonempty (LowerPrefix (P := P) (B := YB) (hB := hYB) (ℱ := ℱ)
      (hBa := hYBa) (hind := hindY) σ d l yCut T y) :=
    exists_lowerPrefix_of_bcPlus Rd Dd hyChart hyCut Ly hd hρ hNoise hNull hPaths
      (fun i => ⟨(hy i).1,(hy i).2.le⟩)
  have hlu := hyCut.trans hCutU
  obtain ⟨N,hbC,hσ,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dₗ Dᵤ Lx hb
  have hUpAd (i : Fin (n+1)) : Adapted ℱ (fun t ω => upperWall F δ u i ω t) :=
    InterlacingWallIndices.wall_adapted ℱ _ _ _ i (F.stoppedWall_adapted δ)
  have hSep (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) (_ : t ≤ T) :
      F.stoppedWall δ i ω t < upperWall F δ u i ω t := by
    by_cases hi : i = Fin.last n
    · subst i
      rw [upperWall_last,ContinuousMap.const_apply]
      exact ((F.stoppedWall_domain δ _ ω t).2).trans_lt hCutU
    · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
      rw [upperWall_of_rank _ _ _ hj]
      exact F.stoppedWall_strictMono δ hδ hGap ω t
        ((InterlacingWallIndices.equal (n+1)).ordered i i j (InterlacingWallIndices.equal_lower i) hj)
  have hDom (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) (_ : t ≤ T) :
      l ≤ F.stoppedWall δ i ω t ∧ upperWall F δ u i ω t ≤ u := by
    refine ⟨(F.stoppedWall_domain δ i ω t).1,?_⟩
    by_cases hi : i = Fin.last n
    · subst i
      rw [upperWall_last,ContinuousMap.const_apply]
    · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
      rw [upperWall_of_rank _ _ _ hj]
      exact (F.stoppedWall_domain δ j ω t).2.trans hCutU.le
  have hInitU (i : Fin (n+1)) (ω : Ω) : x i ≤ upperWall F δ u i ω 0 := by
    by_cases hi : i = Fin.last n
    · subst i
      rw [upperWall_last,ContinuousMap.const_apply]
      exact (hx _).2
    · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
      rw [upperWall_of_rank _ _ _ hj,F.stoppedWall_initial]
      exact (InterlacingWallIndices.equal_weak_incidence hxy).2 i j hj
  obtain ⟨U⟩ := exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull
    b σ l u hlu.le Lx hbC hσ scalarLinearYWModulus N
    (fun x hx z hz _ => hN x hx z hz) (fun i _ => x i) (fun _ => stronglyMeasurable_const)
    (F.stoppedWall δ) (upperWall F δ u) (F.stoppedWall_adapted δ) hUpAd T
    hSep (fun i ω => by rw [F.stoppedWall_initial]; exact hxy.1 i) hInitU hDom
  exact ⟨⟨F,U,hyCut,hCutU,hδ,hT,hGap,fun i => (hy i).2⟩⟩

namespace CompactStage

variable {σ b d : ℝ → ℝ} {l u yCut δ : ℝ} {T : ℝ≥0} {x y : Fin (n+1) → ℝ}
  (S : CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) σ b d l u yCut δ T x y)

def rawX (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (S.upper.equation i).path t ω

/-- The actual joint stage sensor depends only on the lower rows. -/
def sensor : ℝ≥0 → Ω → ℝ := lowerSensor S.lower.raw δ yCut

def cutoff : Ω → ℝ≥0 := lowerClock S.lower.raw δ yCut T

theorem cutoff_eq_closedExit : S.cutoff = boundedClosedExitTime S.sensor T := rfl

theorem cutoff_le_horizon (ω : Ω) : S.cutoff ω ≤ T :=
  lowerClock_le_horizon S.lower.raw δ yCut T ω

theorem sensor_continuous (ω : Ω) : Continuous (S.sensor · ω) :=
  lowerSensor_continuous S.lower.raw δ yCut S.lower.raw_continuous ω

theorem sensor_adapted : StronglyAdapted ℱ S.sensor :=
  lowerSensor_adapted S.lower.raw δ yCut ℱ S.lower.raw_adapted

theorem cutoff_isStoppingTime : IsStoppingTime ℱ (fun ω => (S.cutoff ω : WithTop ℝ≥0)) :=
  lowerClock_isStoppingTime S.lower.raw δ yCut T ℱ S.lower.raw_adapted S.lower.raw_continuous

theorem cutoff_pos (ω : Ω) : 0 < S.cutoff ω :=
  lowerClock_pos S.lower.raw δ yCut T S.lower.raw_continuous S.positive_gap S.positive_horizon
    (fun ω i => by rw [S.lower.raw_initial]; exact S.lower_init_inside i)
    (fun ω i => by rw [S.lower.raw_initial]; exact S.lower_init_gap i) ω

theorem lowerWalls_eq_raw (ω : Ω) {t : ℝ≥0} (ht : t ≤ S.cutoff ω) (i : Fin (n+1)) :
    S.lower.stoppedWall δ i ω t = S.lower.raw t ω i :=
  congrFun (walls_eq_raw S.lower.raw δ yCut T ω ht) i

/-- The actual simultaneous moving-wall incidence on the common prefix. -/
theorem interlaces (ω : Ω) {t : ℝ≥0} (ht : t ≤ S.cutoff ω) :
    equalInterlaces (S.rawX t ω) (S.lower.raw t ω) := by
  apply InterlacingWallIndices.equalInterlaces_of_incidence
  · intro i j hij
    have he : i = j := Option.some.inj hij
    subst j
    have hb := (S.upper.bounds i ω t).1
    rw [min_eq_left (ht.trans (S.cutoff_le_horizon ω)),S.lowerWalls_eq_raw ω ht i] at hb
    exact hb
  · intro i j hij
    have hb := (S.upper.bounds i ω t).2
    rw [min_eq_left (ht.trans (S.cutoff_le_horizon ω)),upperWall_of_rank _ _ _ hij,
      S.lowerWalls_eq_raw ω ht j] at hb
    exact hb

/-- The original lower equation keeps the left push. Its artificial right
push vanishes through the cutoff, so its upper support may use the
actual absorbing right boundary, which is still unreached. -/
def lowerEquation (U : ℝ≥0) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (YB i) (hYB i) ℱ (hYBa i) (hindY i) σ d
      (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u)
      (fun ω => min U (S.cutoff ω)) :=
  let A := S.lower.equation i
  A.restrictPrefixWithSupport (fun ω => min U (S.cutoff ω))
    (Eventually.of_forall fun ω => (min_le_right _ _).trans (S.cutoff_le_horizon ω))
    (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u)
    (Eventually.of_forall fun ω t _ => (S.lower.domain i ω t).1)
    (Eventually.of_forall fun ω t _ => (S.lower.domain i ω t).2.trans S.cutoff_lt_upperWall.le)
    (by
      filter_upwards [A.lower_contact] with ω hc
      exact ae_restrict_of_ae_restrict_of_subset
        (Iic_subset_Iic.mpr ((min_le_right _ _).trans (S.cutoff_le_horizon ω))) hc)
    (by
      filter_upwards [S.lower.inactive_pushes δ S.positive_gap S.lower_init_gap,A.upper_zero] with ω hP h₀
      let κ := min U (S.cutoff ω)
      have h₁ : A.upperPush ω κ = 0 := (hP i κ (min_le_right _ _)).1
      have hMeasure : (A.upperPush ω).measure.restrict (Iic κ) = 0 := by
        apply Measure.restrict_eq_zero.mpr
        rw [Reflection.stieltjes_measure_Iic_nnreal,h₁,h₀,sub_self,ENNReal.ofReal_zero]
      change ∀ᵐ t ∂(A.upperPush ω).measure.restrict (Iic κ), A.path t ω = _
      simp only [hMeasure,ae_zero,Filter.eventually_bot])

/-- The upper prefix retains its literal moving and physical regulators. -/
def upperEquation (U : ℝ≥0) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i) σ b
      (S.lower.stoppedWall δ i) (upperWall S.lower δ u i) (fun ω => min U (S.cutoff ω)) :=
  (S.upper.equation i).restrictPrefix (fun ω => min U (S.cutoff ω))
    (Eventually.of_forall fun ω => (min_le_right _ _).trans (S.cutoff_le_horizon ω))
    (S.lower.stoppedWall δ i) (upperWall S.lower δ u i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

def lowerBarrier : (Fin (n+1) ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (S.lower.stoppedWall δ) (fun _ _ => ContinuousMap.const _ l)

def upperBarrier : (Fin (n+1) ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ) :=
  Sum.elim (upperWall S.lower δ u) (fun _ _ => ContinuousMap.const _ u)

/-- The original coefficient equations in the order of the determinant rows. -/
def blockEquation (U : ℝ≥0) (i : Fin (n+1) ⊕ Fin (n+1)) :
    ReflectedPrefixEquation P (stageBrownian (XB := XB) (YB := YB) i)
      (stageBrownian_isBrownian (hXB := hXB) (hYB := hYB) i) ℱ
      (stageBrownian_adapted (hXBa := hXBa) (hYBa := hYBa) i)
      (stageBrownian_increment (hindX := hindX) (hindY := hindY) i)
      σ (Sum.elim (fun _ => b) (fun _ => d) i) (S.lowerBarrier i) (S.upperBarrier i)
      (fun ω => min U (S.cutoff ω)) :=
  match i with
  | .inl i => S.upperEquation U i
  | .inr i => S.lowerEquation U i

def blockPath (t : ℝ≥0) (ω : Ω) : (Fin (n+1) ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (S.rawX t ω) (S.lower.raw t ω)

theorem blockEquation_path (U : ℝ≥0) (i : Fin (n+1) ⊕ Fin (n+1)) :
    (S.blockEquation U i).path = fun t ω => S.blockPath t ω i := by
  cases i <;> rfl

theorem blockPath_continuous (ω : Ω) : Continuous (fun t => S.blockPath t ω) := by
  refine continuous_pi (fun i => ?_)
  cases i with
  | inl i => exact (continuous_apply i).comp (S.upper.continuous ω)
  | inr i => exact (continuous_apply i).comp (S.lower.raw_continuous ω)

theorem blockPath_stronglyAdapted : StronglyAdapted ℱ S.blockPath := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => by
    have he := congrArg (fun g : ℝ≥0 → Ω → ℝ => g t) (S.blockEquation_path T i)
    change (S.blockEquation T i).path t = (fun ω => S.blockPath t ω i) at he
    rw [← he]
    exact ((S.blockEquation T i).adapted t).measurable).stronglyMeasurable

def traceBox (l u yCut : ℝ) (U : ℝ≥0) : Set (ℝ × ((Fin (n+1) ⊕ Fin (n+1)) → ℝ)) :=
  Icc 0 (U : ℝ) ×ˢ pi univ (Sum.elim (fun _ => Icc l u) (fun _ => Icc l yCut))

theorem traceBox_compact (U : ℝ≥0) : IsCompact (traceBox (n := n) l u yCut U) :=
  isCompact_Icc.prod (isCompact_univ_pi fun i => by cases i <;> exact isCompact_Icc)

theorem trace_mem (U : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ min U (S.cutoff ω)) :
    ((t : ℝ),fun i => (S.blockEquation U i).path t ω) ∈ traceBox (n := n) l u yCut U := by
  refine ⟨⟨t.coe_nonneg,NNReal.coe_le_coe.mpr (ht.trans (min_le_left _ _))⟩,?_⟩
  apply mem_univ_pi.mpr
  intro i
  change (S.blockEquation U i).path t ω ∈ Sum.elim (fun _ : Fin (n+1) => Icc l u)
    (fun _ : Fin (n+1) => Icc l yCut) i
  rw [S.blockEquation_path]
  cases i with
  | inl i => exact S.upper.domain i ω t
  | inr i => exact S.lower.domain i ω t

theorem traceBox_geometry (l u yCut : ℝ) (U : ℝ≥0) (θ : ℝ)
    (hTime : (U : ℝ) < θ) (hCut : yCut < u) :
    ∀ z ∈ traceBox (n := n) l u yCut U,
      0 < θ-z.1 ∧ ∀ i, z.2 i ∈ Sum.elim (fun _ : Fin (n+1) => Icc l u) (fun _ : Fin (n+1) => Ico l u) i := by
  intro z hz
  refine ⟨sub_pos.mpr (hz.1.2.trans_lt hTime),?_⟩
  intro i
  cases i with
  | inl i => exact mem_univ_pi.mp hz.2 (.inl i)
  | inr i =>
    have hi : z.2 (.inr i) ∈ Icc l yCut := mem_univ_pi.mp hz.2 (.inr i)
    exact ⟨hi.1,hi.2.trans_lt hCut⟩

/-- An upper contact is either moving, including at the simultaneous
left contact, or the genuine last-row right reflection. -/
theorem upper_contact_actual_rank_or_right (U : ℝ≥0) (ω : Ω) (t : ℝ≥0)
    (ht : t ≤ min U (S.cutoff ω)) (i : Fin (n+1))
    (h : (S.blockEquation U (.inl i)).path t ω = S.lowerBarrier (.inl i) ω t ∨
      (S.blockEquation U (.inl i)).path t ω = S.upperBarrier (.inl i) ω t) :
    (S.blockEquation U (.inl i)).path t ω = u ∨
      ∃ j : Fin (n+1), (S.blockEquation U (.inl i)).path t ω = (S.blockEquation U (.inr j)).path t ω := by
  have ht' := ht.trans (min_le_right _ _)
  rcases h with h | h
  · exact Or.inr ⟨i,h.trans (S.lowerWalls_eq_raw ω ht' i)⟩
  · change S.rawX t ω i = upperWall S.lower δ u i ω t at h
    by_cases hi : i = Fin.last n
    · subst i
      rw [upperWall_last,ContinuousMap.const_apply] at h
      exact Or.inl h
    · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
      rw [upperWall_of_rank _ _ _ hj] at h
      exact Or.inr ⟨j,h.trans (S.lowerWalls_eq_raw ω ht' j)⟩

theorem lower_contact_physical (U : ℝ≥0) (ω : Ω) (t : ℝ≥0) (_ht : t ≤ min U (S.cutoff ω))
    (i : Fin (n+1))
    (h : (S.blockEquation U (.inr i)).path t ω = S.lowerBarrier (.inr i) ω t ∨
      (S.blockEquation U (.inr i)).path t ω = S.upperBarrier (.inr i) ω t) :
    (S.blockEquation U (.inr i)).path t ω = l := by
  rcases h with h | h
  · exact h
  · change S.lower.raw t ω i = u at h
    have hb : S.lower.raw t ω i ≤ yCut := (S.lower.domain i ω t).2
    rw [h] at hb
    exact (not_le_of_gt S.cutoff_lt_upperWall hb).elim

end CompactStage
end InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
