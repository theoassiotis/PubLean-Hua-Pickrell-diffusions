module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftLowerStage

/-! The compact equal-size source equations at one absorbing primal left
endpoint. The last X artificial wall is inactive through the joint
cutoff, and the only physical left regulator belongs to Y₁. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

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

section Upper
variable {σ b d : ℝ → ℝ} {wall yCut : ℝ} {T : ℝ≥0} {y : Fin (n+1) → ℝ}
  (L : LowerPrefix (P := P) (B := YB) (hB := hYB) (ℱ := ℱ) (hBa := hYBa) (hind := hindY)
    σ d wall yCut T y) (δ outer : ℝ)

/-- Each X has a genuine lower wall. The latest slot's upper bound is
only an artificial coordinate chart endpoint. -/
def upperWall : Fin (n+1) → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (L.stoppedWall δ) outer (InterlacingWallIndices.equal (n+1)).upper

theorem upperWall_of_rank {i j : Fin (n+1)}
    (h : (InterlacingWallIndices.equal (n+1)).upper i = some j) (ω : Ω) :
    upperWall L δ outer i ω = L.stoppedWall δ j ω := by
  simp [upperWall,InterlacingWallIndices.wall,h]

theorem upperWall_last (ω : Ω) :
    upperWall L δ outer (Fin.last n) ω = ContinuousMap.const _ outer := by
  rw [upperWall,InterlacingWallIndices.wall,
    InterlacingWallIndices.equal_upper_eq_none_of_last (by simp)]

theorem all_ranked_except_last (i : Fin (n+1)) (h : i ≠ Fin.last n) :
    ∃ j, (InterlacingWallIndices.equal (n+1)).upper i = some j := by
  have hj : i.val+1 < n+1 := by
    have hval : i.val ≠ n := fun he => h (Fin.ext he)
    have := i.isLt
    omega
  exact ⟨⟨i.val+1,hj⟩,InterlacingWallIndices.equal_upper_of_succ rfl⟩

end Upper

/-- The compact original-coefficient lower and upper systems used by
the stopped determinant proof. Its inner cutoffs are strictly inside
the artificial upper reflection endpoint. -/
structure CompactStage (σ b d : ℝ → ℝ) (wall yCut xCut outer δ : ℝ) (T : ℝ≥0)
    (x y : Fin (n+1) → ℝ) where
  lower : LowerPrefix (P := P) (B := YB) (hB := hYB) (ℱ := ℱ) (hBa := hYBa) (hind := hindY)
    σ d wall yCut T y
  upper : CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b wall outer T
    (lower.stoppedWall δ) (upperWall lower δ outer) (fun i _ => x i)
  wall_lt_yCut : wall < yCut
  yCut_lt_xCut : yCut < xCut
  xCut_lt_outer : xCut < outer
  positive_gap : 0 < δ
  positive_horizon : 0 < T
  lower_init_gap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc
  lower_init_inside : ∀ i, y i < yCut
  upper_init_inside : ∀ i, x i < xCut

namespace CompactStage

variable {σ b d : ℝ → ℝ} {wall yCut xCut outer δ : ℝ} {T : ℝ≥0}
  {x y : Fin (n+1) → ℝ}
  (S : CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) σ b d wall yCut xCut outer δ T x y)

def rawX (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (S.upper.equation i).path t ω

def cutoff : Ω → ℝ≥0 := jointClock S.lower.raw δ yCut T S.rawX xCut

theorem cutoff_le_lower (ω : Ω) : S.cutoff ω ≤ lowerClock S.lower.raw δ yCut T ω := by
  rw [cutoff,jointClock_eq_min]
  exact min_le_left _ _

theorem cutoff_le_upper (ω : Ω) :
    S.cutoff ω ≤ boundedClosedExitTime (fun t ω => xCut-S.rawX t ω (Fin.last n)) T ω := by
  rw [cutoff,jointClock_eq_min]
  exact min_le_right _ _

theorem cutoff_le_horizon (ω : Ω) : S.cutoff ω ≤ T :=
  (S.cutoff_le_lower ω).trans (lowerClock_le_horizon S.lower.raw δ yCut T ω)

theorem cutoff_isStoppingTime : IsStoppingTime ℱ (fun ω => (S.cutoff ω : WithTop ℝ≥0)) := by
  apply boundedClosedExitTime_isStoppingTime_of_continuous ℱ
  · intro t
    have hL := lowerSensor_adapted S.lower.raw δ yCut ℱ S.lower.raw_adapted t
    have hR : StronglyMeasurable[ℱ t] (fun ω => xCut-S.rawX t ω (Fin.last n)) :=
      (show StronglyMeasurable[ℱ t] (fun _ : Ω => xCut) from stronglyMeasurable_const).sub
        ((continuous_apply (Fin.last n)).comp_stronglyMeasurable (S.upper.adapted t))
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable (hL.prodMk hR)
  · intro ω
    exact (lowerSensor_continuous S.lower.raw δ yCut S.lower.raw_continuous ω).min
      (continuous_const.sub ((continuous_apply (Fin.last n)).comp (S.upper.continuous ω)))

theorem cutoff_pos (ω : Ω) : 0 < S.cutoff ω := by
  rw [cutoff,jointClock_eq_min]
  apply lt_min
  · exact lowerClock_pos S.lower.raw δ yCut T S.lower.raw_continuous S.positive_gap S.positive_horizon
      (fun ω i => by rw [S.lower.raw_initial]; exact S.lower_init_inside i)
      (fun ω i => by rw [S.lower.raw_initial]; exact S.lower_init_gap i) ω
  · have hContinuous : Continuous (fun t : ℝ≥0 => xCut-S.rawX t ω (Fin.last n)) :=
      continuous_const.sub ((continuous_apply (Fin.last n)).comp (S.upper.continuous ω))
    apply boundedClosedExitTime_pos_of_positive_initial
      (fun t ω => xCut-S.rawX t ω (Fin.last n)) T ω hContinuous _ S.positive_horizon
    change 0 < xCut-(S.upper.equation (Fin.last n)).path 0 ω
    rw [S.upper.initial]
    exact sub_pos.mpr (S.upper_init_inside _)

theorem lowerWalls_eq_raw (ω : Ω) {t : ℝ≥0} (ht : t ≤ S.cutoff ω) (i : Fin (n+1)) :
    S.lower.stoppedWall δ i ω t = S.lower.raw t ω i := by
  exact congrFun (walls_eq_raw S.lower.raw δ yCut T ω (ht.trans (S.cutoff_le_lower ω))) i

/-- The genuine incidence of the two rows, also at the common compact
stop and at simultaneous physical and moving-wall contact. -/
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

theorem upper_inactive_artificial_push :
    ∀ᵐ ω ∂P, ∀ t, t ≤ S.cutoff ω → (S.upper.equation (Fin.last n)).upperPush ω t = 0 := by
  let U := S.upper.equation (Fin.last n)
  filter_upwards [U.upper_contact,U.continuous_upper,U.upper_zero] with ω hc hC h0 t ht
  apply regulator_zero_through_of_no_contact _ hC h0 (ht.trans (S.cutoff_le_horizon ω)) hc
  intro s hs hscontact
  have hpos := boundedClosedExitTime_before (fun t ω => xCut-S.rawX t ω (Fin.last n)) T ω s
    (hs.trans_le (ht.trans (S.cutoff_le_upper ω)))
  change U.path s ω = upperWall S.lower δ outer (Fin.last n) ω s at hscontact
  rw [upperWall_last,ContinuousMap.const_apply] at hscontact
  change 0 < xCut-U.path s ω at hpos
  rw [hscontact] at hpos
  exact (not_lt_of_ge S.xCut_lt_outer.le) (sub_pos.mp hpos)

/-- The compact source clock allows only the physical lower push at Y₁,
and there is no artificial right push on either row up to the stop. -/
theorem inactive_pushes :
    ∀ᵐ ω ∂P, ∀ t, t ≤ S.cutoff ω →
      (S.upper.equation (Fin.last n)).upperPush ω t = 0 ∧
      ∀ i, (S.lower.equation i).upperPush ω t = 0 ∧
        (i ≠ 0 → (S.lower.equation i).lowerPush ω t = 0) := by
  filter_upwards [S.upper_inactive_artificial_push,
    S.lower.inactive_pushes δ S.positive_gap S.lower_init_gap] with ω hX hY t ht
  exact ⟨hX t ht,fun i => hY i t (ht.trans (S.cutoff_le_lower ω))⟩

end CompactStage

/-- Actual compact independent lower and moving-wall upper equations for
the single regular absorbing primal left branch of Proposition 5.7. -/
theorem exists_compactStage_of_bcPlus [P.IsComplete]
    {a b d : ℝ → ℝ} {I : Set ℝ} {wall yCut xCut outer δ : ℝ} {T : ℝ≥0}
    {x y : Fin (n+1) → ℝ}
    (R : ScalarDiffusionRegularOn a b I) (Rd : ScalarDiffusionRegularOn a d I)
    (D : ScalarRegularEndpointLimits a b I wall) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hChart : Icc wall outer \ {wall} ⊆ I)
    (hyCut : wall < yCut) (hxCut : yCut < xCut) (hOuter : xCut < outer)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b I) (hd : LipschitzOnWith Ly d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hδ : 0 < δ) (hT : 0 < T) (hy : ∀ i, y i ∈ Ico wall yCut)
    (hGap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (hx : ∀ i, x i < xCut) (hxy : equalInterlaces x y) :
    Nonempty (CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun p => Real.sqrt (2*a p)) b d wall yCut xCut outer δ T x y) := by
  let σ (z : ℝ) := Real.sqrt (2*a z)
  have hyChart : Icc wall yCut \ {wall} ⊆ I :=
    (sdiff_subset_sdiff_left (Icc_subset_Icc le_rfl ((hxCut.trans hOuter).le))).trans hChart
  obtain ⟨F⟩ : Nonempty (LowerPrefix (P := P) (B := YB) (hB := hYB) (ℱ := ℱ)
      (hBa := hYBa) (hind := hindY) σ d wall yCut T y) :=
    exists_lowerPrefix_of_bcPlus Rd Dd hyChart hyCut Ly hd hρ hNoise hNull hPaths
      (fun i => ⟨(hy i).1,(hy i).2.le⟩)
  have hWO := hyCut.trans (hxCut.trans hOuter)
  obtain ⟨hbC,hσ,hN⟩ := D.compact_coefficients R true hWO hChart Lx hb hρ hNoise
  have hUpAd (i : Fin (n+1)) : Adapted ℱ (fun t ω => upperWall F δ outer i ω t) :=
    InterlacingWallIndices.wall_adapted ℱ _ _ _ i (F.stoppedWall_adapted δ)
  have hSep (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) (_ : t ≤ T) :
      F.stoppedWall δ i ω t < upperWall F δ outer i ω t := by
    by_cases hi : i = Fin.last n
    · subst i
      rw [upperWall_last,ContinuousMap.const_apply]
      exact ((F.stoppedWall_domain δ _ ω t).2).trans_lt (hxCut.trans hOuter)
    · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
      rw [upperWall_of_rank _ _ _ hj]
      exact F.stoppedWall_strictMono δ hδ hGap ω t
        ((InterlacingWallIndices.equal (n+1)).ordered i i j (InterlacingWallIndices.equal_lower i) hj)
  have hDom (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) (_ : t ≤ T) :
      wall ≤ F.stoppedWall δ i ω t ∧ upperWall F δ outer i ω t ≤ outer := by
    refine ⟨(F.stoppedWall_domain δ i ω t).1,?_⟩
    by_cases hi : i = Fin.last n
    · subst i
      rw [upperWall_last,ContinuousMap.const_apply]
    · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
      rw [upperWall_of_rank _ _ _ hj]
      exact (F.stoppedWall_domain δ j ω t).2.trans (hxCut.trans hOuter).le
  have hInitU (i : Fin (n+1)) (ω : Ω) : x i ≤ upperWall F δ outer i ω 0 := by
    by_cases hi : i = Fin.last n
    · subst i
      rw [upperWall_last,ContinuousMap.const_apply]
      exact ((hx _).trans hOuter).le
    · obtain ⟨j,hj⟩ := all_ranked_except_last i hi
      rw [upperWall_of_rank _ _ _ hj,F.stoppedWall_initial]
      exact (InterlacingWallIndices.equal_weak_incidence hxy).2 i j hj
  obtain ⟨U⟩ := exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull
    b σ wall outer hWO.le Lx hbC hσ hρ 2 (by simpa only [NNReal.coe_ofNat] using hN)
    (fun i _ => x i) (fun _ => stronglyMeasurable_const)
    (F.stoppedWall δ) (upperWall F δ outer) (F.stoppedWall_adapted δ) hUpAd T
    hSep (fun i ω => by rw [F.stoppedWall_initial]; exact hxy.1 i) hInitU hDom
  exact ⟨⟨F,U,hyCut,hxCut,hOuter,hδ,hT,hGap,fun i => (hy i).2,hx⟩⟩

/-- Source form of the compact constructor, with the dual coefficient
equal to the printed drift in the interior and its actual BC+ limit at
the reflecting wall. -/
theorem exists_source_compactStage [P.IsComplete]
    {a b : ℝ → ℝ} {I : Set ℝ} {wall yCut xCut outer δ : ℝ} {T : ℝ≥0}
    {x y : Fin (n+1) → ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hChart : Icc wall outer \ {wall} ⊆ I)
    (hyCut : wall < yCut) (hxCut : yCut < xCut) (hOuter : xCut < outer)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b I)
    (hd : LipschitzOnWith Ly (fun z => deriv a z-b z) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hδ : 0 < δ) (hT : 0 < T) (hy : ∀ i, y i ∈ Ico wall yCut)
    (hGap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (hx : ∀ i, x i < xCut) (hxy : equalInterlaces x y) :
    ∃ d, EqOn d (fun z => deriv a z-b z) I ∧ ScalarRegularEndpointLimits a d I wall ∧
    Nonempty (CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun p => Real.sqrt (2*a p)) b d wall yCut xCut outer δ T x y) := by
  obtain ⟨d,hde,Rd,Dd⟩ := D.exists_dual_extension R
  have hLd : LipschitzOnWith Ly d I := lipschitzOnWith_iff_dist_le_mul.mpr (fun p hp q hq => by
    rw [hde hp,hde hq]
    exact hd.dist_le_mul p hp q hq)
  exact ⟨d,hde,Dd,exists_compactStage_of_bcPlus R Rd D Dd hChart hyCut hxCut hOuter Lx Ly hb hLd
    hρ hNoise hNull hPaths hδ hT hy hGap hx hxy⟩

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
