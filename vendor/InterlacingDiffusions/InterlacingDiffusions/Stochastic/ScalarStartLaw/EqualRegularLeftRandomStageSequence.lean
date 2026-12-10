module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomLowerLifetime

/-! The nested absorbing-left random-start stages on the same completed
basis as the independent lower input. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage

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

/-- One actual random-start lower family in the small filtration and
cofinal original-driver joint stages in the joint filtration. -/
structure RandomStageSequence (σ b d : ℝ → ℝ) (I : Set ℝ) (wall c : ℝ)
    (x : Fin (n+1) → ℝ) (y : Ω → Fin (n+1) → ℝ) where
  charts : Charts I wall c
  lower_le : ℱY ≤ ℱ
  gaps : RandomStageGaps ℱY y
  lower : ∀ i, ScalarOneWallFamily P (YB i) (hYB i) ℱY (hYL i) (hindL i) σ d charts.lower
    (fun ω => y ω i)
  stages : ∀ j, RandomCompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    σ b d wall (charts.lower.cutoff j) (charts.inner.cutoff j) (charts.outer.cutoff j)
    (scalarInteriorHorizon j) x y (gaps.enlargeFiltration lower_le) j
  lower_raw_adapted : ∀ j, StronglyAdapted ℱY (stages j).lower.raw
  lower_comparison : ∀ᵐ ω ∂P, ∀ j,
    (stages j).lowerCutoff ω = RandomLowerFamily.stageClock lower (gaps.scale j ω) j ω ∧
    ∀ t ≤ RandomLowerFamily.physicalClock lower j ω,
      (stages j).lower.raw t ω = RandomLowerFamily.path lower t ω ∧
      ∀ i, ((stages j).lower i).equation.lowerPush ω t = (lower i).push t ω

/-- Construct the genuinely reflected lower row on its smaller
filtration and the moving upper row on the joint filtration, keeping
the same lower paths and pushes in both constructions. -/
theorem exists_randomStageSequence_of_bcPlus
    {a b d : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ}
    {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
    (R : ScalarDiffusionRegularOn a b I) (Rd : ScalarDiffusionRegularOn a d I)
    (D : ScalarRegularEndpointLimits a b I wall) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hc : c ∈ I) (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, wall < z)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b I) (hd : LipschitzOnWith Ly d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hLe : ℱY ≤ ℱ)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNullL : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱY 0] N)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ ω i, y ω i ∈ insert wall I)
    (hyM : StronglyMeasurable[ℱY 0] y) (hyRank : ∀ ω, StrictMono (y ω))
    (hxy : ∀ ω, equalInterlaces x (y ω)) :
    Nonempty (RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL)
      (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun p => Real.sqrt (2*a p)) b d I wall c x y) := by
  let σ (p : ℝ) := Real.sqrt (2*a p)
  obtain ⟨C,hX,_⟩ := exists_charts R.isOpen R.ordConnected hc hWall hSide x x hx hx
  obtain ⟨G⟩ := exists_randomStageGaps hyM hyRank
  have hY (j : ℕ) (ω : Ω) (i : Fin (n+1)) : y ω i < C.lower.cutoff j :=
    ((hxy ω).1 i).trans_lt (hX j i)
  have hYL' (ω : Ω) (i : Fin (n+1)) : wall ≤ y ω i :=
    (hy ω i).elim (fun he => he.ge) (fun hi => (hSide _ hi).le)
  have hYMa (i : Fin (n+1)) : StronglyMeasurable[ℱY 0] (fun ω => y ω i) :=
    (continuous_apply i).comp_stronglyMeasurable hyM
  have hFamily (i : Fin (n+1)) : Nonempty
      (ScalarOneWallFamily P (YB i) (hYB i) ℱY (hYL i) (hindL i) σ d C.lower (fun ω => y ω i)) :=
    exists_scalarOneWallFamily_of_bcPlus (hYB i) ℱY (hYL i) (hindL i) hNullL Rd Dd C.lower Ly hd
      hρ hNoise (fun ω => y ω i) (hYMa i)
      (fun j ω => ⟨hYL' ω i,(hY j ω i).le⟩) (fun j ω => hY j ω i)
  let F (i : Fin (n+1)) := (hFamily i).some
  have hPrefix (j : ℕ) (i : Fin (n+1)) : Nonempty
      (RandomFixedWallPrefix P (YB i) (hYB i) ℱY (hYL i) (hindL i) σ d wall
        (C.lower.cutoff j) (scalarInteriorHorizon j) (fun ω => y ω i)) := by
    obtain ⟨Lσ,hσ⟩ := Dd.exists_lipschitzOn_sqrt_two_compact Rd true (C.lower.wall_gap j)
      (C.lower.chart_subset j)
    have hd' := (Dd.compact_coefficients Rd true (C.lower.wall_gap j) (C.lower.chart_subset j)
      Ly hd hρ hNoise).1
    exact exists_randomFixedWallPrefix_of_lipschitzOn hNullL σ d wall (C.lower.cutoff j)
      (C.lower.wall_gap j) Lσ Ly hσ hd' (scalarInteriorHorizon j) (fun ω => y ω i) (hYMa i)
      (fun ω => ⟨hYL' ω i,(hY j ω i).le⟩)
  let A (j : ℕ) : RandomLowerPrefixFamily (P := P) (YB := YB) (hYB := hYB)
      (ℱ := ℱY) (hYBa := hYL) (hindY := hindL) σ d wall (C.lower.cutoff j)
      (scalarInteriorHorizon j) y := fun i => (hPrefix j i).some
  let B (j : ℕ) : RandomLowerPrefixFamily (P := P) (YB := YB) (hYB := hYB)
      (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY) σ d wall (C.lower.cutoff j)
      (scalarInteriorHorizon j) y := fun i =>
    (A j i).enlargeFiltration (hBg := hYBa i) (hindg := hindY i) hLe
  have hStage (j : ℕ) := exists_randomCompactStage_of_bcPlus (G := G.enlargeFiltration hLe)
    (j := j) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) (B j) R D
    (C.outer.chart_subset j) (C.lower.wall_gap j) (C.lower_lt_inner j) (C.inner_lt_outer j)
    Lx hb hρ hNoise hNull (scalarInteriorHorizon_pos j) (hY j)
    (fun i => (hX j i).trans (C.lower_lt_inner j)) hxy
  let S (j : ℕ) := (hStage j).choose
  have hS (j : ℕ) : (S j).lower = B j := (hStage j).choose_spec
  have hRaw (j : ℕ) : (S j).lower.raw = (A j).raw := by rw [hS]; rfl
  have hPush (j : ℕ) (i : Fin (n+1)) : ((S j).lower i).equation.lowerPush = (A j i).equation.lowerPush := by
    rw [hS]
    rfl
  refine ⟨⟨C,hLe,G,F,S,?_,?_⟩⟩
  · intro j
    rw [hRaw]
    exact (A j).raw_adapted
  · filter_upwards [randomLowerFamily_compactComparisons C.lower F A G Rd Dd Ly hd hρ hNoise]
      with ω h j
    exact ⟨by simpa only [RandomCompactStage.lowerCutoff,RandomStageGaps.lowerStop,
        hRaw,RandomStageGaps.scale,RandomStageGaps.enlargeFiltration] using (h j).1,
      fun t ht => ⟨by rw [hRaw]; exact ((h j).2 t ht).1,
        fun i => by rw [hPush]; exact ((h j).2 t ht).2 i⟩⟩

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
