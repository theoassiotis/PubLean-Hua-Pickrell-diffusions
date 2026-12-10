module

public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon
public import InterlacingDiffusions.Kernel.NNRealKilledCarrierIdentification
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreCharts

/-! The actual strict-fibre random-start equal-size right-regular system on the
same independent initial product used for the lower-input tilt. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

/-- Original random-start regular-wall solution and its cofinal reflected
equations, with the autonomous lower row on the lower-only filtration. -/
structure RegularEqualRightCouplingBasis {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {I : Set ℝ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ ℱY : Filtration ℝ≥0 mΩ) (XB : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (a b : ℝ → ℝ) (wall : ℝ)
    (x : interiorStrictChamber I (n+1)) (y : Ω → Fin (n+1) → ℝ)
    (K : ℝ≥0 → Kernel (interlacingLiveSet (equalInitialWeak (n+1)) (insert wall I) I)
      (interlacingLiveSet (equalInitialWeak (n+1)) (insert wall I) I)) where
  observation : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
  lowerPush : ℝ≥0 → Ω → Fin (n+1) → ℝ
  upperPush : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lowerLifetime : Ω → WithTop ℝ≥0
  initial : ∀ ω, observation 0 ω = (x.val,y ω)
  adapted : StronglyAdapted ℱ observation
  lower_adapted : StronglyAdapted ℱY (fun t ω => (observation t ω).2)
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  lowerLifetime_isStoppingTime : IsStoppingTime ℱY lowerLifetime
  lifetime_eq_lower : lifetime =ᵐ[P] lowerLifetime
  lifetime_pos : ∀ᵐ ω ∂P, 0 < lifetime ω
  continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousAt (fun u => observation u ω) t
  regulator_continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousOn (fun u => lowerPush u ω) (Iic t) ∧ ContinuousOn (fun u => upperPush u ω) (Iic t)
  live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    observation t ω ∈ interlacingLiveSet (equalInitialWeak (n+1)) (insert wall I) I
  killed : ∀ z₀ : interlacingLiveSet (equalInitialWeak (n+1)) (insert wall I) I, ∀ s t : ℝ≥0, s < t →
    ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime s).bind (K (t-s))
  reflected : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hB : ∀ i, IsBrownianReal (XB i) Q) (hBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q),
    Q ≪ P → ∀ T : ℝ≥0, (∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < lifetime ω) →
    ∃ A : ReflectedContactHorizon Q hB ℱ hBa hind a b
      (oneWallLowerContactGap (InterlacingWallIndices.equal (n+1)) false wall)
      (oneWallUpperContactGap (InterlacingWallIndices.equal (n+1)) false wall) observation T,
      A.lowerPush = lowerPush ∧ A.upperPush = upperPush


end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
