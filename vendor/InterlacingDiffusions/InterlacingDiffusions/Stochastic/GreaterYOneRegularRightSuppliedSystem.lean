module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathPairAgreement

/-! Supplied original equations for the opposite unequal absorbing-right
branch. The autonomous lower row reflects at the physical right wall. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

/-- The supplied finite lower death is witnessed by escape at the
opposite endpoint or by a vanishing gap of adjacent lower coordinates.
The physical right wall is part of the reflecting state. -/
def IsRightReflectedLowerDeathTrace {n : ℕ} (I : Set ℝ)
    (Y : ℝ≥0 → Fin (n+1) → ℝ) (r : ℝ≥0) : Prop :=
  (∃ (i : Fin (n+1)) (e : EReal), (∀ z ∈ I, e < (z : EReal)) ∧
    Tendsto (fun t => (Y t i : EReal)) (𝓝[<] r) (𝓝 e)) ∨
  ∃ i : Fin n, Tendsto (fun t => Y t i.succ - Y t i.castSucc) (𝓝[<] r) (𝓝 0)

/-- The original paired SDER, specified on bounded live prefixes on the
supplied basis. The upper reflections are at the two adjacent lower paths. -/
structure SuppliedRightReflectedGreaterY {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b d : ℝ → ℝ) (I : Set ℝ) (wall : ℝ) (x : Fin n → ℝ) (y : Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → Fin n → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  lower_initial : lower 0 =ᵐ[P] fun _ => y
  lower_adapted : StronglyAdapted ℱ lower
  lower_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i, lower t ω i ∈ insert wall I) ∧ StrictMono (lower t ω) ∧ ContinuousAt (fun s => lower s ω) t
  interlaces : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    greaterYInterlaces (upper t ω) (lower t ω)
  lower_death : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, lifetime ω = (t : WithTop ℝ≥0) →
    0 < t ∧ IsRightReflectedLowerDeathTrace I (fun s => lower s ω) t
  lower_prefix : ∀ (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    ∃ U : ∀ i, OneWallPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
      (fun z => Real.sqrt (2*a z)) d false (scalarConstantWall wall) r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = lower t ω i
  upper_prefix : ∀ (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    Nonempty (SuppliedRankedReflectedPrefix P (fun i => B (.inl i)) (fun i => hB (.inl i))
      ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun z => Real.sqrt (2*a z)) b
      (InterlacingWallIndices.greaterY n) upper lower r)

namespace SuppliedRightReflectedGreaterY

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (S : SuppliedRightReflectedGreaterY P B hB ℱ hBa hind a b d I wall x y)

/-- Direct observation of the original supplied pair. -/
def observation (t : ℝ≥0) (ω : Ω) : (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  (S.upper t ω,S.lower t ω)

theorem ae_lifetime_pos : ∀ᵐ ω ∂P, 0 < S.lifetime ω := by
  filter_upwards [S.lower_death] with ω h
  by_contra! h0
  exact (lt_irrefl (0 : ℝ≥0)) (h 0 (le_antisymm h0 bot_le)).1

end SuppliedRightReflectedGreaterY

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
