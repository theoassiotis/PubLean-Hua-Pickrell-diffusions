module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageLive

/-! Arbitrary deterministic starts choose their own physical stage charts.
The analytic scalar kernel exhaustion is not changed by this construction. -/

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
  (a b d : ℝ → ℝ) (I : Set ℝ) (wall : ℝ) (x : Fin n → ℝ) (y : Fin (n+1) → ℝ)

/-- Actual autonomous one-wall lower families and actual two-adjacent-wall
upper stages, all on the supplied common Brownian basis. The initial-state
stage exhaustion is separate from any analytic kernel exhaustion. -/
structure SourceConstruction where
  exhaustion : ScalarOneWallExhaustion I false wall
  lowerFamily : ∀ i, ScalarOneWallFamily P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    (fun z => Real.sqrt (2*a z)) d exhaustion (fun _ => y i)
  lower_lifetime : ∀ i, ∀ᵐ ω ∂P, (lowerFamily i).lifetime ω = ⊤
  lowerRow : LowerRow ℱ n I wall (fun _ => y)
  lower_eq : ∀ᵐ ω ∂P, ∀ t i, lowerRow.path t ω i = (lowerFamily i).path t ω
  upper : StageConstruction (a := a) (b := b) (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i))
    (hindX := fun i => hind (.inl i)) lowerRow exhaustion x

/-- Regular original coefficients and the exact opposite-end Feller
nonarrival test construct the deterministic-start physical stage. The
right endpoint is retained, and arbitrary starts need no chart-0 constraint
in the unrelated analytic scalar kernel family. -/
theorem exists_sourceConstruction
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hwall : wall ∈ closure I) (hside : ∀ z ∈ I, z < wall)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a d I c k q = ⊤)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hy : StrictMono y) (hyI : ∀ i, y i ∈ insert wall I) (hxy : greaterYInterlaces x y)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    Nonempty (SourceConstruction B hB ℱ hBa hind a b d I wall x y) := by
  classical
  obtain ⟨W,hW⟩ := ScalarOneWallExhaustion.exists_for_initial (isLower := false)
    R.isOpen R.ordConnected hwall (by simpa using hside) (hyI 0)
  have hgap (j : ℕ) (i : Fin (n+1)) : W.cutoff j < y i :=
    (hW j).2.trans_le (hy.monotone (Fin.zero_le i))
  have hstate (j : ℕ) (i : Fin (n+1)) : y i ∈ Icc (W.lower j) (W.upper j) := by
    refine ⟨(hgap j i).le,?_⟩
    rcases hyI i with he | hi
    · exact he.le
    · exact (hside _ hi).le
  have hF (i : Fin (n+1)) := exists_scalarOneWallFamily_of_bcPlus_noYW
    (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i)) (fun N _ hN => hNull N hN)
    Rd Dd W (fun _ => y i) stronglyMeasurable_const (fun j _ => hstate j i) (fun j _ => hgap j i)
  let F (i : Fin (n+1)) := (hF i).some
  have hCon (i : Fin (n+1)) : ∀ᵐ ω ∂P, (F i).lifetime ω = ⊤ :=
    (F i).lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top Rd Dd hc hk hq hSigma
  obtain ⟨G,hG⟩ := exists_lowerRow_of_scalarFamilies F hCon
    (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω => y)) (fun _ => hyI) hNull
  obtain ⟨C⟩ := exists_stageConstruction (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    G W x R D L hb hy (fun j i => (hgap j i).le) hside hxy hNull
  exact ⟨⟨W,F,hCon,G,hG,C⟩⟩

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
