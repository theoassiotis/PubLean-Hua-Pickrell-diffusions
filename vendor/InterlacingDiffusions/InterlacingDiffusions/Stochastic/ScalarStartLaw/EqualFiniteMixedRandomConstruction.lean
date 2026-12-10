module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomUpperStage

/-! The actual compact mixed stages on the original joint Brownian
basis, with the autonomous lower row constructed in its own filtration. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {𝒢 ℱ : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

local notation "Idx" => Fin (n+1) ⊕ Fin (n+1)
local notation "T" => scalarInteriorHorizon

/-- Compact stages using the original coefficients and both physical
reflecting walls. Random starts are known in the lower time-zero filtration. -/
structure Construction (a b d : ℝ → ℝ) (l u : ℝ) (x : Fin (n+1) → ℝ)
    (y : Ω → Fin (n+1) → ℝ) where
  capBase : ℝ
  capBase_mem : capBase ∈ Ioo l u
  y_lt_capBase : ∀ ω i, y ω i < capBase
  y_strict : ∀ ω, StrictMono (y ω)
  y_measurable : Measurable[𝒢 0] y
  lower_to_joint : 𝒢 ≤ ℱ
  lower : LowerFamily P YB hYB 𝒢 hYBa hindY a d l u y
  upper : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun z => Real.sqrt (2*a z)) b l u (T j)
    (wallPath lower.raw y capBase u lower.raw_continuous j)
    (upperWall lower.raw y capBase u lower.raw_continuous j)
    (fun i _ => x i)
  lower_patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ T j → lower.path t ω = lower.raw j t ω

/-- An interior deterministic upper row bounds every admissible initial
lower row away from the right absorbing endpoint. -/
theorem exists_initialCap_of_upperInterior {l u : ℝ} {x : Fin (n+1) → ℝ}
    {y : Ω → Fin (n+1) → ℝ} (hx : ∀ i, x i ∈ Ioo l u)
    (hxy : ∀ ω, equalInterlaces x (y ω)) :
    ∃ c ∈ Ioo l u, ∀ ω i, y ω i < c := by
  let dmax := Finset.univ.sup' Finset.univ_nonempty x
  have hMax (i : Fin (n+1)) : x i ≤ dmax := Finset.le_sup' x (Finset.mem_univ i)
  have hMaxU : dmax < u :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ => (hx i).2
  let c := (dmax+u)/2
  have hLc : l < c := by dsimp [c]; linarith only [(hx 0).1,hMax 0,hMaxU]
  have hCu : c < u := by dsimp [c]; linarith only [hMaxU]
  have hC (ω : Ω) (i : Fin (n+1)) : y ω i < c := by
    have h := ((hxy ω).1 i).trans (hMax i)
    dsimp [c]
    linarith only [h,hMaxU]
  exact ⟨c,⟨hLc,hCu⟩,hC⟩

/-- A uniform initial lower cap is enough to start the compact equations,
including at an upper reflecting wall. -/
theorem exists_construction_of_initialCap
    {a b : ℝ → ℝ} {l u : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
    (A : ScalarTwoRegularExtension a b l u)
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b (Ioo l u))
    (hd : LipschitzOnWith Ly A.dualDrift (Ioo l u))
    (hNullY : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[𝒢 0] N)
    (hGF : 𝒢 ≤ ℱ)
    {c : ℝ} (hc : c ∈ Ioo l u) (hC : ∀ ω i, y ω i < c)
    (hx : ∀ i, x i ∈ Icc l u) (hy : ∀ ω i, y ω i ∈ Icc l u)
    (hyM : Measurable[𝒢 0] y) (hyRank : ∀ ω, StrictMono (y ω))
    (hxy : ∀ ω, equalInterlaces x (y ω)) :
    Nonempty (Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ) (YB := YB) (hYB := hYB)
      (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      a b A.dualDrift l u x y) := by
  have hlu : l < u := hc.1.trans hc.2
  obtain ⟨G⟩ := exists_lowerFamily (hYB := hYB) (hYBa := hYBa) (hindY := hindY) A hlu Ly hd hNullY hyM hy
  obtain ⟨Lσ,hLσ⟩ := exists_compact_noise_lipschitz A
  have hD := dual_lipschitzOn_Icc A hlu Ly hd
  have hY := G.prefixes_agree hlu Lσ Ly hLσ hD
  have hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N :=
    fun N hN h0 => hGF 0 N (hNullY N hN h0)
  have hYad (j : ℕ) : StronglyAdapted ℱ (G.raw j) :=
    fun t => (G.raw_adapted j t).mono (hGF t)
  have hyMF : Measurable[ℱ 0] y := hyM.mono (hGF 0) le_rfl
  obtain ⟨S⟩ := exists_upperPrefixes (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    G.raw y c u G.raw_continuous R hlu Dₗ Dᵤ Lx hb hNull x
    hx hYad hyMF G.raw_mem hc.2 G.raw_initial hyRank hC hxy
  exact ⟨⟨c,hc,hC,hyRank,hyM,hGF,G,S,G.path_eq_raw (hY.mono fun _ h j k t ht =>
    (h j k t ht).1)⟩⟩

theorem exists_construction
    {a b : ℝ → ℝ} {l u : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
    (A : ScalarTwoRegularExtension a b l u)
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b (Ioo l u))
    (hd : LipschitzOnWith Ly A.dualDrift (Ioo l u))
    (hNullY : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[𝒢 0] N)
    (hGF : 𝒢 ≤ ℱ)
    (hx : ∀ i, x i ∈ Ioo l u) (hy : ∀ ω i, y ω i ∈ Icc l u)
    (hyM : Measurable[𝒢 0] y) (hyRank : ∀ ω, StrictMono (y ω))
    (hxy : ∀ ω, equalInterlaces x (y ω)) :
    Nonempty (Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ) (YB := YB) (hYB := hYB)
      (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      a b A.dualDrift l u x y) := by
  obtain ⟨c,hc,hC⟩ := exists_initialCap_of_upperInterior hx hxy
  exact exists_construction_of_initialCap A R Dₗ Dᵤ Lx Ly hb hd hNullY hGF hc hC
    (fun i => Ioo_subset_Icc_self (hx i)) hy hyM hyRank hxy

namespace Construction

variable {a b d : ℝ → ℝ} {l u : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ) (YB := YB) (hYB := hYB)
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    a b d l u x y)

local notation "c₀" => C.capBase
local notation "σ" => (fun z => Real.sqrt (2*a z))
local notation "lo" => wallPath C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "hi" => upperWall C.lower.raw y C.capBase u C.lower.raw_continuous

def cutoff : ℕ → Ω → ℝ≥0 := clock C.lower.raw y c₀ u

def cutoffSensor : ℕ → ℝ≥0 → Ω → ℝ := sensor C.lower.raw y c₀ u

theorem cutoff_eq_closedExit (j : ℕ) :
    C.cutoff j = boundedClosedExitTime (C.cutoffSensor j) (T j) := rfl

theorem cutoff_le_horizon (j : ℕ) (ω : Ω) : C.cutoff j ω ≤ T j :=
  clock_le_horizon C.lower.raw y c₀ u j ω

theorem cutoff_pos (j : ℕ) (ω : Ω) : 0 < C.cutoff j ω :=
  clock_pos C.lower.raw y c₀ u C.capBase_mem.2.le C.lower.raw_initial C.y_strict C.y_lt_capBase C.lower.raw_continuous j ω

theorem cutoffSensor_adapted (j : ℕ) : StronglyAdapted ℱ (C.cutoffSensor j) := fun t =>
  (sensor_adapted C.lower.raw y c₀ u 𝒢 C.lower.raw_adapted C.y_measurable j t).mono (C.lower_to_joint t)

theorem cutoffSensor_continuous (j : ℕ) (ω : Ω) : Continuous (C.cutoffSensor j · ω) :=
  sensor_continuous C.lower.raw y c₀ u C.lower.raw_continuous j ω

theorem cutoff_isStoppingTime_lower (j : ℕ) :
    IsStoppingTime 𝒢 (fun ω => (C.cutoff j ω : WithTop ℝ≥0)) :=
  clock_isStoppingTime C.lower.raw y c₀ u 𝒢 C.lower.raw_adapted C.y_measurable C.lower.raw_continuous j

theorem cutoff_ae_monotone : ∀ᵐ ω ∂P, Monotone (fun j => C.cutoff j ω) :=
  clock_ae_monotone C.lower.raw y C.capBase u C.capBase_mem.2.le C.lower.raw_initial
    C.y_strict C.y_lt_capBase C.lower.raw_continuous
    (C.lower_patch.mono fun _ h j k t ht =>
      (h j t (ht.trans (min_le_left _ _))).symm.trans (h k t (ht.trans (min_le_right _ _))))

def lifetime : Ω → WithTop ℝ≥0 := EqualFiniteMixedRandomStage.lifetime C.lower.raw y c₀ u

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < C.lifetime ω ↔ ∃ j, t < C.cutoff j ω :=
  EqualFiniteMixedRandomStage.lt_lifetime_iff C.lower.raw y c₀ u ω t

theorem lifetime_isStoppingTime_lower : IsStoppingTime 𝒢 C.lifetime :=
  EqualFiniteMixedRandomStage.lifetime_isStoppingTime C.lower.raw y c₀ u 𝒢
    C.lower.raw_adapted C.y_measurable C.lower.raw_continuous

theorem lifetime_isStoppingTime : IsStoppingTime ℱ C.lifetime :=
  fun t => C.lower_to_joint t _ (C.lifetime_isStoppingTime_lower t)

theorem lifetime_pos (ω : Ω) : (0 : WithTop ℝ≥0) < C.lifetime ω :=
  (C.lt_lifetime_iff ω 0).mpr ⟨0,C.cutoff_pos 0 ω⟩

theorem lt_lifetime_iff_physical_lower :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω ↔
      ω ∉ collisionEvent C.lower.path t ∧ ∀ s ≤ t, ∀ i, C.lower.path s ω i < u :=
  EqualFiniteMixedRandomStage.lt_lifetime_iff_physical_lower C.lower.raw y c₀ u C.lower.path C.capBase_mem.2
    C.lower.raw_initial C.y_strict C.y_lt_capBase C.lower.raw_continuous C.lower.path_initial
    ((C.lower.path_regular C.lower_patch).mono fun _ h => h.1) C.lower_patch

theorem killing_face :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, C.lifetime ω = (L : WithTop ℝ≥0) →
      (¬ Function.Injective (C.lower.path L ω)) ∨ ∃ i, C.lower.path L ω i = u :=
  EqualFiniteMixedRandomStage.killing_face C.lower.raw y c₀ u C.lower.path C.lt_lifetime_iff_physical_lower
    ((C.lower.path_regular C.lower_patch).mono fun _ h t i => (h.2 t i).2)

theorem rawLower_on_cutoff (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ C.cutoff j ω) :
    StrictMono (C.lower.raw j t ω) ∧ ∀ i, C.lower.raw j t ω i ∈ Icc l (rightCap c₀ u j) := by
  have h := raw_before_clock C.lower.raw y c₀ u C.capBase_mem.2.le C.lower.raw_initial
    C.y_strict C.y_lt_capBase C.lower.raw_continuous j ω ht
  exact ⟨h.1,fun i => ⟨(C.lower.raw_mem j ω t i).1,h.2 i⟩⟩

def rawUpper (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ((C.upper j).equation i).path t ω

theorem rawUpper_interlaces (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ C.cutoff j ω) :
    equalInterlaces (C.rawUpper j t ω) (C.lower.raw j t ω) := by
  apply InterlacingWallIndices.equalInterlaces_of_incidence
  · intro i k hik
    have hEq : i = k := Option.some.inj hik
    subst k
    have hB := ((C.upper j).bounds i ω t).1
    rw [min_eq_left (ht.trans (C.cutoff_le_horizon j ω)),wall_lower_apply,
      walls_eq_raw C.lower.raw y c₀ u j ω ht] at hB
    exact hB
  · intro i k hik
    have hB := ((C.upper j).bounds i ω t).2
    change C.rawUpper j t ω i ≤ hi j i ω (min t (T j)) at hB
    rw [min_eq_left (ht.trans (C.cutoff_le_horizon j ω)),
      upperWall_of_rank C.lower.raw y c₀ u C.lower.raw_continuous j hik,wall_lower_apply,
      walls_eq_raw C.lower.raw y c₀ u j ω ht] at hB
    exact hB

theorem local_walls_eq_lower :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ C.cutoff j ω →
      walls C.lower.raw y c₀ u j t ω = C.lower.path t ω := by
  filter_upwards [C.lower_patch] with ω h j t ht
  exact (walls_eq_raw C.lower.raw y c₀ u j ω ht).trans
    (h j t (ht.trans (C.cutoff_le_horizon j ω))).symm

/-- The actual primal equation through the closed lower cutoff. -/
def upperEquation (j : ℕ) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i) σ b
      (lo j i) (hi j i) (C.cutoff j) :=
  ((C.upper j).equation i).restrictPrefix (C.cutoff j)
    (Eventually.of_forall (C.cutoff_le_horizon j)) (lo j i) (hi j i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

end Construction
end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage
