module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftLowerLifetime
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreCharts

/-! A common deterministic exhaustion and the actual compact source stages
for the regular absorbing primal left endpoint of (20). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage

/-- The lower chart, the last-X cutoff chart and its padded artificial
reflection chart, all with the same physical left endpoint. -/
structure Charts (I : Set ℝ) (wall c : ℝ) where
  lowerInterior : ScalarInteriorExhaustion I c
  innerInterior : ScalarInteriorExhaustion I c
  outerInterior : ScalarInteriorExhaustion I c
  connected : OrdConnected I
  endpoint : wall ∈ closure I
  side : ∀ z ∈ I, wall < z
  lower_pad : ∀ j, lowerInterior.upper j < innerInterior.upper j
  upper_pad : ∀ j, innerInterior.upper j < outerInterior.upper j

namespace Charts

variable {I : Set ℝ} {wall c : ℝ} (C : Charts I wall c)

def lower : ScalarOneWallExhaustion I true wall :=
  ScalarOneWallExhaustion.ofInterior C.lowerInterior C.connected C.endpoint C.side

def inner : ScalarOneWallExhaustion I true wall :=
  ScalarOneWallExhaustion.ofInterior C.innerInterior C.connected C.endpoint C.side

def outer : ScalarOneWallExhaustion I true wall :=
  ScalarOneWallExhaustion.ofInterior C.outerInterior C.connected C.endpoint C.side

theorem lower_lt_inner (j : ℕ) : C.lower.cutoff j < C.inner.cutoff j := C.lower_pad j

theorem inner_lt_outer (j : ℕ) : C.inner.cutoff j < C.outer.cutoff j := C.upper_pad j

end Charts

theorem exists_charts {I : Set ℝ} {wall c : ℝ}
    (hI : IsOpen I) (hOrd : OrdConnected I) (hc : c ∈ I)
    (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, wall < z)
    {n : ℕ} (x y : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ i, y i ∈ insert wall I) :
    ∃ C : Charts I wall c, (∀ j i, x i < C.lower.cutoff j) ∧ (∀ j i, y i < C.lower.cutoff j) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion hI hOrd hc
  have hCover (z : ℝ) (hz : z ∈ insert wall I) : ∃ m, z < E.upper m := by
    rcases hz with (rfl | hz)
    · refine ⟨0,hSide _ (E.inside 0 ⟨((E.lower_initial 0).trans (E.upper_initial 0)).le,le_rfl⟩)⟩
    · obtain ⟨m,hm⟩ := E.covers z hz
      exact ⟨m,hm.2⟩
  choose ix hix using fun i => hCover (x i) (hx i)
  choose iy hiy using fun i => hCover (y i) (hy i)
  let offset := max (Finset.univ.sup ix) (Finset.univ.sup iy)
  let L := E.reindex (fun j => j+offset) (fun j k h => Nat.add_le_add_right h _) (fun j => Nat.le_add_right _ _)
  obtain ⟨M,hM⟩ := L.exists_strictly_padded
  obtain ⟨H,hH⟩ := M.exists_strictly_padded
  let C : Charts I wall c := ⟨L,M,H,hOrd,hWall,hSide,fun j => (hM j).2,fun j => (hH j).2⟩
  refine ⟨C,?_,?_⟩
  · intro j i
    have hle : ix i ≤ j+offset :=
      ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left (Finset.univ.sup ix) (Finset.univ.sup iy))).trans
        (Nat.le_add_left _ _)
    exact (hix i).trans_le (E.upper_monotone hle)
  · intro j i
    have hle : iy i ≤ j+offset :=
      ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right (Finset.univ.sup ix) (Finset.univ.sup iy))).trans
        (Nat.le_add_left _ _)
    exact (hiy i).trans_le (E.upper_monotone hle)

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

/-- The actual scalar lower lifetimes and compact joint source stages,
with the exact same-basis path/push agreement on their common prefix. -/
structure StageSequence (σ b d : ℝ → ℝ) (I : Set ℝ) (wall c : ℝ)
    (x y : Fin (n+1) → ℝ) where
  charts : Charts I wall c
  delta : ℕ → ℝ
  lower : ∀ i, ScalarOneWallFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i) σ d charts.lower
    (fun _ => y i)
  stages : ∀ j, CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    σ b d wall (charts.lower.cutoff j) (charts.inner.cutoff j) (charts.outer.cutoff j) (delta j)
    (scalarInteriorHorizon j) x y
  delta_positive : ∀ j, 0 < delta j
  delta_antitone : Antitone delta
  delta_tends_zero : Tendsto delta atTop (𝓝 0)
  initial_gap : ∀ j (i : Fin n), 2*delta j ≤ y i.succ-y i.castSucc
  lower_comparison : ∀ᵐ ω ∂P, ∀ j,
    lowerClock (stages j).lower.raw (delta j) (charts.lower.cutoff j)
      (scalarInteriorHorizon j) ω = LowerFamily.stageClock lower (delta j) j ω ∧
    ∀ t ≤ LowerFamily.physicalClock lower j ω,
      (stages j).lower.raw t ω = LowerFamily.path lower t ω ∧
      ∀ i, ((stages j).lower.equation i).lowerPush ω t = (lower i).push t ω

/-- Construct the actual source equations on a common nested sequence.
The lower compact witnesses retain independent coordinate paths on each cap. -/
theorem exists_stageSequence_of_bcPlus [P.IsComplete]
    {a b d : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ} {x y : Fin (n+1) → ℝ}
    (R : ScalarDiffusionRegularOn a b I) (Rd : ScalarDiffusionRegularOn a d I)
    (D : ScalarRegularEndpointLimits a b I wall) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hc : c ∈ I) (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, wall < z)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b I) (hd : LipschitzOnWith Ly d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ i, y i ∈ insert wall I)
    (hyRank : StrictMono y) (hxy : equalInterlaces x y) :
    Nonempty (StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun p => Real.sqrt (2*a p)) b d I wall c x y) := by
  obtain ⟨C,hX,hY⟩ := exists_charts R.isOpen R.ordConnected hc hWall hSide x y hx hy
  obtain ⟨δ,hδ,hmono,hzero,hG⟩ := DualInterlacingClock.exists_gapSequence hyRank
  have hYL (i : Fin (n+1)) : wall ≤ y i := (hy i).elim (fun he => he.ge) (fun hi => (hSide _ hi).le)
  have hFamily (i : Fin (n+1)) : Nonempty
      (ScalarOneWallFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
        (fun p => Real.sqrt (2*a p)) d C.lower (fun _ => y i)) :=
    exists_scalarOneWallFamily_of_bcPlus (hYB i) ℱ (hYBa i) (hindY i) hNull Rd Dd C.lower Ly hd
      hρ hNoise (fun _ => y i) stronglyMeasurable_const
      (fun j _ => ⟨hYL i,(hY j i).le⟩) (fun j _ => hY j i)
  let F (i : Fin (n+1)) := (hFamily i).some
  have hStage (j : ℕ) : Nonempty
      (CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
        (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
        (fun p => Real.sqrt (2*a p)) b d wall (C.lower.cutoff j) (C.inner.cutoff j)
        (C.outer.cutoff j) (δ j) (scalarInteriorHorizon j) x y) :=
    exists_compactStage_of_bcPlus R Rd D Dd (C.outer.chart_subset j) (C.lower.wall_gap j)
      (C.lower_lt_inner j) (C.inner_lt_outer j) Lx Ly hb hd hρ hNoise hNull hPaths (hδ j)
      (scalarInteriorHorizon_pos j) (fun i => ⟨hYL i,hY j i⟩) (hG j)
      (fun i => (hX j i).trans (C.lower_lt_inner j)) hxy
  let S (j : ℕ) := (hStage j).some
  refine ⟨⟨C,δ,F,S,hδ,hmono,hzero,hG,?_⟩⟩
  exact lowerFamily_compactComparisons C.lower F (fun j => (S j).lower) δ Rd Dd Ly hd hρ hNoise

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
