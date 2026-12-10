module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomHorizon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomStrictTimeStage
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftBorelKernel

/-! The random-start source SDER on the same initial-time product basis
used for its lower-only Doob tilt. -/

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

namespace RandomStageSequence

variable {a b d : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ}
  {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)

/-- The lower-only clock measures the true first collision or opposite
endpoint death. Its event uses neither the upper paths nor their drivers. -/
def lowerLifetime : Ω → WithTop ℝ≥0 := RandomLowerFamily.lifetime C.lower C.gaps

theorem lowerLifetime_isStoppingTime : IsStoppingTime ℱY C.lowerLifetime :=
  RandomLowerFamily.lifetime_isStoppingTime C.lower C.gaps

theorem Glued.lifetime_eq_lowerLifetime (G : Glued C) :
    C.jointLifetime =ᵐ[P] C.lowerLifetime := G.lifetime_eq

/-- The actual physical carrier while alive, including moving-wall
contact and the reflecting left endpoint of the lower row. -/
theorem Glued.live_mem (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.jointLifetime ω →
      C.blockPath t ω ∈ ScalarStartLaw.absorbingLeftEqualLiveCarrier (n+1) I wall := by
  filter_upwards [G.state_mem_halfClosed,C.interlaces_before_lifetime G.block_paths] with ω hM hI t ht
  exact ⟨hI t ht,(hM t ht).2,(hM t ht).1⟩

/-- Fixed positive deterministic observations lie in the strict interior
terminal carrier used by the Borel block kernel. -/
theorem Glued.fixedTime_rankedInterior (G : Glued C)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hPaths : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < C.jointLifetime ω →
      C.blockPath t ω ∈ rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I :=
  G.fixedTime_blockPath_rank_interior (C := C) R D Rd Dd hPaths ht

end RandomStageSequence

/-- The absorbing-left random lower-start SDER with literal source
coefficients, predeath gluing and exact lower-only lifetime. -/
theorem exists_absorbingLeft_randomGluedStage_of_dual
    {a b d : ℝ → ℝ} {I : Set ℝ} {wall c k v : ℝ}
    {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
    (R : ScalarDiffusionRegularOn a b I) (Rd : ScalarDiffusionRegularOn a d I)
    (D : ScalarRegularEndpointLimits a b I wall) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k v = ⊤)
    (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, wall < z)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b I) (hd : LipschitzOnWith Ly d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hLe : ℱY ≤ ℱ)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hNullL : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱY 0] N)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ ω i, y ω i ∈ insert wall I)
    (hyM : StronglyMeasurable[ℱY 0] y) (hyRank : ∀ ω, StrictMono (y ω))
    (hxy : ∀ ω, equalInterlaces x (y ω)) :
    ∃ C : RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL)
      (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun p => Real.sqrt (2*a p)) b d I wall c x y,
      C.Glued := by
  obtain ⟨C⟩ := exists_randomStageSequence_of_bcPlus
    (P := P) (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
    (hYL := hYL) (hindL := hindL) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    R Rd D Dd hc hWall hSide Lx Ly hb hd hρ hNoise hLe
    (fun N _ => hNull N) (fun N _ => hNullL N) hx hy hyM hyRank hxy
  exact ⟨C,C.glued_of_bcPlus R D hc hk hv hSigma Lx hb hρ hNoise⟩

/-- Source form on any completed basis carrying the actual strict lower
fibre draw in its lower-only time-zero filtration. -/
theorem exists_absorbingLeft_randomGluedStage_of_strictFibre
    {a b d : ℝ → ℝ} {I : Set ℝ} {wall c k v : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (Rd : ScalarDiffusionRegularOn a d I)
    (D : ScalarRegularEndpointLimits a b I wall) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hdSource : EqOn d (fun z => deriv a z - b z) I)
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k v = ⊤)
    (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, wall < z)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b I)
    (hd : LipschitzOnWith Ly (fun z => deriv a z-b z) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hLe : ℱY ≤ ℱ)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hNullL : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱY 0] N)
    (x : interiorStrictChamber I (n+1)) (initialFibre : Ω → StrictEqualInitialFibre x)
    (hInitial : Measurable[ℱY 0] initialFibre) :
    ∃ C : RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL)
      (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun p => Real.sqrt (2*a p)) b d I wall c x.val (fun ω => (initialFibre ω).lowerState),
      C.Glued := by
  have hLd : LipschitzOnWith Ly d I := lipschitzOnWith_iff_dist_le_mul.mpr (fun p hp q hq => by
    rw [hdSource hp,hdSource hq]
    exact hd.dist_le_mul p hp q hq)
  exact exists_absorbingLeft_randomGluedStage_of_dual R Rd D Dd hc hk hv hSigma hWall hSide
    Lx Ly hb hLd hρ hNoise hLe hNull hNullL
    (fun i => mem_insert_of_mem _ (x.property.2 i))
    (fun ω i => mem_insert_of_mem _ ((initialFibre ω).lower_mem_interval i))
    (StrictEqualInitialFibre.lowerState_measurable.comp hInitial).stronglyMeasurable
    (fun ω => (initialFibre ω).strictMono) (fun ω => (initialFibre ω).interlaces)

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
