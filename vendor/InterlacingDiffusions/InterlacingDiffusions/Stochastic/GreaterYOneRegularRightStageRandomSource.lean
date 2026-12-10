module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomConstruction
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomNonarrival

/-! Actual compact random-start physical stages, with autonomous lower
reflection and no artificial physical-endpoint kill. The selected initial
gap is measurable, while the scalar source charts stay independent of the
analytic kernel exhaustion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (a b d : ℝ → ℝ) (I : Set ℝ) (wall : ℝ) (x : Fin n → ℝ) (y : Ω → Fin (n+1) → ℝ)

/-- Actual autonomous one-wall lower families and actual two-adjacent-wall
upper stages, all on the supplied common Brownian basis. The initial-state
stage exhaustion is separate from any analytic kernel exhaustion. -/
structure RandomSourceConstruction where
  exhaustion : ScalarOneWallExhaustion I false wall
  lowerFamily : ∀ i, ScalarOneWallFamily P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    (fun z => Real.sqrt (2*a z)) d exhaustion (fun ω => y ω i)
  lower_lifetime : ∀ i, ∀ᵐ ω ∂P, (lowerFamily i).lifetime ω = ⊤
  lowerRow : LowerRow ℱ n I wall y
  lower_eq : ∀ᵐ ω ∂P, ∀ t i, lowerRow.path t ω i = (lowerFamily i).path t ω
  upper : RandomStageConstruction (a := a) (b := b) (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i))
    (hindX := fun i => hind (.inl i)) lowerRow exhaustion x

/-- A fixed lower initial anchor gives an actual compact random-start
construction. The common chart covers every sample, but no common positive
initial gap is assumed. -/
theorem exists_randomSourceConstruction
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hwall : wall ∈ closure I) (hside : ∀ z ∈ I, z < wall)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a d I c k q = ⊤)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hyM : StronglyMeasurable[ℱ 0] y) (hy : ∀ ω, StrictMono (y ω))
    (hyI : ∀ ω i, y ω i ∈ insert wall I) (hxy : ∀ ω, greaterYInterlaces x (y ω))
    {r : ℝ} (hr : r ∈ insert wall I) (hLower : ∀ ω i, r ≤ y ω i)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    Nonempty (RandomSourceConstruction B hB ℱ hBa hind a b d I wall x y) := by
  classical
  obtain ⟨W,hW⟩ := ScalarOneWallExhaustion.exists_for_initial (isLower := false)
    R.isOpen R.ordConnected hwall (by simpa using hside) hr
  have hgap (j : ℕ) (ω : Ω) (i : Fin (n+1)) : W.cutoff j < y ω i :=
    (hW j).2.trans_le (hLower ω i)
  have hstate (j : ℕ) (ω : Ω) (i : Fin (n+1)) : y ω i ∈ Icc (W.lower j) (W.upper j) := by
    refine ⟨(hgap j ω i).le,?_⟩
    rcases hyI ω i with he | hi
    · exact he.le
    · exact (hside _ hi).le
  have hF (i : Fin (n+1)) := exists_scalarOneWallFamily_of_bcPlus_noYW
    (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i)) (fun N _ hN => hNull N hN)
    Rd Dd W (fun ω => y ω i) ((continuous_apply i).comp_stronglyMeasurable hyM)
    (fun j ω => hstate j ω i) (fun j ω => hgap j ω i)
  let F (i : Fin (n+1)) := (hF i).some
  have hCon (i : Fin (n+1)) : ∀ᵐ ω ∂P, (F i).lifetime ω = ⊤ :=
    (F i).random_lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top Rd Dd hc hk hq hSigma
  obtain ⟨G,hG⟩ := exists_lowerRow_of_scalarFamilies F hCon hyM hyI hNull
  obtain ⟨C⟩ := exists_randomStageConstruction (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    G W x R D L hb hy (fun j ω i => (hgap j ω i).le) hside hxy hNull
  exact ⟨⟨W,F,hCon,G,hG,C⟩⟩

/-- Compact random initial support supplies the lower anchor automatically.
All initial coordinates and the physical right wall remain literal. -/
theorem exists_randomSourceConstruction_of_compact
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hwall : wall ∈ closure I) (hside : ∀ z ∈ I, z < wall)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a d I c k q = ⊤)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hyM : StronglyMeasurable[ℱ 0] y) (hy : ∀ ω, StrictMono (y ω))
    (hxy : ∀ ω, greaterYInterlaces x (y ω))
    {K : Set (Fin (n+1) → ℝ)} (hK : IsCompact K)
    (hKI : ∀ z ∈ K, ∀ i, z i ∈ insert wall I) (hyK : ∀ ω, y ω ∈ K)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    Nonempty (RandomSourceConstruction B hB ℱ hBa hind a b d I wall x y) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨y ω₀,hyK ω₀⟩
    (continuous_apply (0 : Fin (n+1))).continuousOn
  exact exists_randomSourceConstruction B hB ℱ hBa hind a b d I wall x y
    R D Rd Dd hwall hside hc hk hq hSigma L hb hyM hy
    (fun ω i => hKI _ (hyK ω) i) hxy (hKI z hz 0)
    (fun ω i => (hmin (hyK ω)).trans (hy ω |>.monotone (Fin.zero_le i))) hNull

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
