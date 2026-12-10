module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomLowerPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStageReadout

/-! Original-coefficient compact joint stages for random strict lower starts
in the absorbing-left equal-size SDER. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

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
  {σ b d : ℝ → ℝ} {wall yCut xCut outer : ℝ} {T : ℝ≥0}
  {y : Ω → Fin (n+1) → ℝ} {x : Fin (n+1) → ℝ}

/-- The finite collection of original lower compact prefixes, with the
whole initial row measured on the lower filtration. -/
abbrev RandomLowerPrefixFamily (σ d : ℝ → ℝ) (wall yCut : ℝ) (T : ℝ≥0)
    (y : Ω → Fin (n+1) → ℝ) :=
  ∀ i, RandomFixedWallPrefix P (YB i) (hYB i) ℱ (hYBa i) (hindY i) σ d wall yCut T (fun ω => y ω i)

namespace RandomLowerPrefixFamily

variable (F : RandomLowerPrefixFamily (P := P) (YB := YB) (hYB := hYB)
  (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY) σ d wall yCut T y)

def raw (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (F i).equation.path t ω

theorem raw_initial (ω : Ω) : F.raw 0 ω = y ω := funext fun i => (F i).initial ω

theorem raw_continuous (ω : Ω) : Continuous (F.raw · ω) := continuous_pi fun i => (F i).continuous ω

theorem raw_adapted : StronglyAdapted ℱ F.raw := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval (fun i => ((F i).equation.adapted t).measurable)).stronglyMeasurable

end RandomLowerPrefixFamily

section Walls

variable (F : RandomLowerPrefixFamily (P := P) (YB := YB) (hYB := hYB)
  (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY) σ d wall yCut T y)
  (G : RandomStageGaps ℱ y) (j : ℕ) (outer : ℝ)

local notation "lo" => G.stoppedWall F.raw j yCut T F.raw_continuous

def randomUpperWall : Fin (n+1) → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall lo outer (InterlacingWallIndices.equal (n+1)).upper

theorem randomUpperWall_of_rank {i k : Fin (n+1)}
    (h : (InterlacingWallIndices.equal (n+1)).upper i = some k) (ω : Ω) :
    randomUpperWall F G j outer i ω = lo k ω := by
  simp [randomUpperWall,InterlacingWallIndices.wall,h]

theorem randomUpperWall_last (ω : Ω) :
    randomUpperWall F G j outer (Fin.last n) ω = ContinuousMap.const _ outer := by
  rw [randomUpperWall,InterlacingWallIndices.wall,
    InterlacingWallIndices.equal_upper_eq_none_of_last (by simp)]

theorem randomLowerWall_domain (i : Fin (n+1)) (ω : Ω) (s : ℝ≥0) : lo i ω s ∈ Icc wall yCut :=
  (F i).domain ω _

theorem randomWalls_separated (hCut : yCut < outer) (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) :
    lo i ω t < randomUpperWall F G j outer i ω t := by
  by_cases hi : i = Fin.last n
  · subst i
    rw [randomUpperWall_last,ContinuousMap.const_apply]
    exact (randomLowerWall_domain F G j _ ω t).2.trans_lt hCut
  obtain ⟨k,hk⟩ := all_ranked_except_last i hi
  rw [randomUpperWall_of_rank _ _ _ _ hk]
  exact G.stoppedWall_strictMono F.raw j yCut T F.raw_continuous F.raw_initial ω t
    ((InterlacingWallIndices.equal (n+1)).ordered i i k (InterlacingWallIndices.equal_lower i) hk)

end Walls

/-- The same compact lower and genuine moving upper equations as in the
fixed-start system, with a time-zero random gap scale. -/
structure RandomCompactStage (σ b d : ℝ → ℝ) (wall yCut xCut outer : ℝ) (T : ℝ≥0)
    (x : Fin (n+1) → ℝ) (y : Ω → Fin (n+1) → ℝ) (G : RandomStageGaps ℱ y) (j : ℕ) where
  lower : RandomLowerPrefixFamily (P := P) (YB := YB) (hYB := hYB)
    (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY) σ d wall yCut T y
  upper : CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b wall outer T
    (G.stoppedWall lower.raw j yCut T lower.raw_continuous) (randomUpperWall lower G j outer)
    (fun i _ => x i)
  wall_lt_yCut : wall < yCut
  yCut_lt_xCut : yCut < xCut
  xCut_lt_outer : xCut < outer
  positive_horizon : 0 < T
  lower_init_inside : ∀ ω i, y ω i < yCut
  upper_init_inside : ∀ i, x i < xCut

/-- Given the literal compact lower prefixes, construct the moving-wall
upper stage without requiring a deterministic minimum initial gap. -/
theorem exists_randomCompactStage_of_bcPlus
    {a : ℝ → ℝ} {I : Set ℝ} {G : RandomStageGaps ℱ y} {j : ℕ}
    (F : RandomLowerPrefixFamily (P := P) (YB := YB) (hYB := hYB)
      (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY) (fun z => Real.sqrt (2*a z)) d wall yCut T y)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hChart : Icc wall outer \ {wall} ⊆ I)
    (hyCut : wall < yCut) (hxCut : yCut < xCut) (hOuter : xCut < outer)
    (Lx : ℝ≥0) (hb : LipschitzOnWith Lx b I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hT : 0 < T) (hy : ∀ ω i, y ω i < yCut) (hx : ∀ i, x i < xCut)
    (hxy : ∀ ω, equalInterlaces x (y ω)) :
    ∃ S : RandomCompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun p => Real.sqrt (2*a p)) b d wall yCut xCut outer T x y G j, S.lower = F := by
  let σ (z : ℝ) := Real.sqrt (2*a z)
  have hWO := hyCut.trans (hxCut.trans hOuter)
  obtain ⟨hbC,hσ,hN⟩ := D.compact_coefficients R true hWO hChart Lx hb hρ hNoise
  let lo := G.stoppedWall F.raw j yCut T F.raw_continuous
  let hi := randomUpperWall F G j outer
  have hLoAd (i : Fin (n+1)) : Adapted ℱ (fun t ω => lo i ω t) :=
    G.stoppedWall_adapted F.raw j yCut T F.raw_adapted F.raw_continuous i
  have hUpAd (i : Fin (n+1)) : Adapted ℱ (fun t ω => hi i ω t) :=
    InterlacingWallIndices.wall_adapted ℱ _ _ _ i hLoAd
  have hDom (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) (_ : t ≤ T) :
      wall ≤ lo i ω t ∧ hi i ω t ≤ outer := by
    refine ⟨(randomLowerWall_domain F G j i ω t).1,?_⟩
    change randomUpperWall F G j outer i ω t ≤ outer
    by_cases hi' : i = Fin.last n
    · subst i
      rw [randomUpperWall_last,ContinuousMap.const_apply]
    obtain ⟨k,hk⟩ := all_ranked_except_last i hi'
    rw [randomUpperWall_of_rank _ _ _ _ hk]
    exact (randomLowerWall_domain F G j k ω t).2.trans (hxCut.trans hOuter).le
  have hInitLo (i : Fin (n+1)) (ω : Ω) : lo i ω 0 ≤ x i := by
    change G.stoppedWall F.raw j yCut T F.raw_continuous i ω 0 ≤ x i
    rw [G.stoppedWall_initial F.raw j yCut T F.raw_continuous F.raw_initial]
    exact (hxy ω).1 i
  have hInitHi (i : Fin (n+1)) (ω : Ω) : x i ≤ hi i ω 0 := by
    change x i ≤ randomUpperWall F G j outer i ω 0
    by_cases hi' : i = Fin.last n
    · subst i
      rw [randomUpperWall_last,ContinuousMap.const_apply]
      exact ((hx _).trans hOuter).le
    obtain ⟨k,hk⟩ := all_ranked_except_last i hi'
    rw [randomUpperWall_of_rank _ _ _ _ hk,G.stoppedWall_initial F.raw j yCut T F.raw_continuous F.raw_initial]
    exact (InterlacingWallIndices.equal_weak_incidence (hxy ω)).2 i k hk
  obtain ⟨U⟩ := exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull
    b σ wall outer hWO.le Lx hbC hσ hρ 2 (by simpa only [NNReal.coe_ofNat] using hN)
    (fun i _ => x i) (fun _ => stronglyMeasurable_const) lo hi hLoAd hUpAd T
    (fun i ω t _ => randomWalls_separated F G j outer (hxCut.trans hOuter) i ω t) hInitLo hInitHi hDom
  exact ⟨⟨F,U,hyCut,hxCut,hOuter,hT,hy,hx⟩,rfl⟩

namespace RandomCompactStage

variable {G : RandomStageGaps ℱ y} {j : ℕ}
  (S : RandomCompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    σ b d wall yCut xCut outer T x y G j)

def rawX (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (S.upper.equation i).path t ω

def lowerCutoff : Ω → ℝ≥0 := G.lowerStop S.lower.raw j yCut T

def cutoff : Ω → ℝ≥0 := G.jointStop S.lower.raw j yCut T S.rawX xCut

theorem cutoff_eq_min (ω : Ω) : S.cutoff ω = min (S.lowerCutoff ω)
    (boundedClosedExitTime (fun t ω => xCut-S.rawX t ω (Fin.last n)) T ω) :=
  G.jointStop_eq_min S.lower.raw j yCut T S.rawX xCut ω

theorem cutoff_le_lower (ω : Ω) : S.cutoff ω ≤ S.lowerCutoff ω := by
  rw [S.cutoff_eq_min]
  exact min_le_left _ _

theorem cutoff_le_upper (ω : Ω) :
    S.cutoff ω ≤ boundedClosedExitTime (fun t ω => xCut-S.rawX t ω (Fin.last n)) T ω := by
  rw [S.cutoff_eq_min]
  exact min_le_right _ _

theorem cutoff_le_horizon (ω : Ω) : S.cutoff ω ≤ T :=
  (S.cutoff_le_lower ω).trans (lowerClock_le_horizon S.lower.raw (G.scale j ω) yCut T ω)

theorem cutoff_isStoppingTime : IsStoppingTime ℱ (fun ω => (S.cutoff ω : WithTop ℝ≥0)) :=
  G.jointStop_isStoppingTime S.lower.raw j yCut T S.rawX xCut S.lower.raw_adapted
    S.upper.adapted S.lower.raw_continuous S.upper.continuous

theorem cutoff_pos (ω : Ω) : 0 < S.cutoff ω := by
  rw [S.cutoff_eq_min]
  apply lt_min
  · exact G.lowerStop_pos S.lower.raw j yCut T S.lower.raw_continuous S.lower.raw_initial
      S.lower_init_inside S.positive_horizon ω
  · have hContinuous : Continuous (fun t : ℝ≥0 => xCut-S.rawX t ω (Fin.last n)) :=
      continuous_const.sub ((continuous_apply (Fin.last n)).comp (S.upper.continuous ω))
    apply boundedClosedExitTime_pos_of_positive_initial
      (fun t ω => xCut-S.rawX t ω (Fin.last n)) T ω hContinuous _ S.positive_horizon
    change 0 < xCut-(S.upper.equation (Fin.last n)).path 0 ω
    rw [S.upper.initial]
    exact sub_pos.mpr (S.upper_init_inside _)

theorem lowerWalls_eq_raw (ω : Ω) {t : ℝ≥0} (ht : t ≤ S.cutoff ω) (i : Fin (n+1)) :
    G.stoppedWall S.lower.raw j yCut T S.lower.raw_continuous i ω t = S.lower.raw t ω i :=
  G.stoppedWall_apply_eq S.lower.raw j yCut T S.lower.raw_continuous ω (ht.trans (S.cutoff_le_lower ω)) i

theorem interlaces (ω : Ω) {t : ℝ≥0} (ht : t ≤ S.cutoff ω) :
    equalInterlaces (S.rawX t ω) (S.lower.raw t ω) := by
  apply InterlacingWallIndices.equalInterlaces_of_incidence
  · intro i k hik
    have he : i = k := Option.some.inj hik
    subst k
    have hb := (S.upper.bounds i ω t).1
    rw [min_eq_left (ht.trans (S.cutoff_le_horizon ω)),S.lowerWalls_eq_raw ω ht i] at hb
    exact hb
  · intro i k hik
    have hb := (S.upper.bounds i ω t).2
    rw [min_eq_left (ht.trans (S.cutoff_le_horizon ω)),randomUpperWall_of_rank _ _ _ _ hik,
      S.lowerWalls_eq_raw ω ht k] at hb
    exact hb

def sensor (t : ℝ≥0) (ω : Ω) : ℝ := jointSensor S.lower.raw (G.scale j ω) yCut S.rawX xCut t ω

theorem cutoff_eq_closedExit : S.cutoff = boundedClosedExitTime S.sensor T := rfl

theorem sensor_continuous (ω : Ω) : Continuous (S.sensor · ω) :=
  (lowerSensor_continuous S.lower.raw (G.scale j ω) yCut S.lower.raw_continuous ω).min
    (continuous_const.sub ((continuous_apply (Fin.last n)).comp (S.upper.continuous ω)))

theorem sensor_adapted : StronglyAdapted ℱ S.sensor := by
  have hR (t : ℝ≥0) : StronglyMeasurable[ℱ t] (fun ω => xCut-S.rawX t ω (Fin.last n)) :=
    stronglyMeasurable_const.sub ((continuous_apply (Fin.last n)).comp_stronglyMeasurable (S.upper.adapted t))
  have hQ (q : ℕ) : Adapted ℱ (jointSensor S.lower.raw (initialGapScale (q+j)) yCut S.rawX xCut) := by
    intro t
    have hL := lowerSensor_adapted S.lower.raw (initialGapScale (q+j)) yCut ℱ S.lower.raw_adapted t
    exact ((continuous_fst.min continuous_snd).comp_stronglyMeasurable (hL.prodMk (hR t))).measurable
  intro t
  exact (adapted_initial_nat_select G.index G.measurable_index _ hQ t).stronglyMeasurable

end RandomCompactStage
end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
