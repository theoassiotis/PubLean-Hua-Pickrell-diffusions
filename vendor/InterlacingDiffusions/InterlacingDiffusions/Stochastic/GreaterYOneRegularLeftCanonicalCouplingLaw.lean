module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftCanonicalSDER
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftCanonicalDrivers

/-! A single original canonical law and the canonical original-coefficient
SDER, contact measures and Brownian independence of its spatial reflection. -/
@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace InterlacingDiffusions.Stochastic
open ContinuousPathHorizon

/-- Strengthen the genuine-horizon producer while retaining its original
law, windows and all readouts in their existing order. -/
theorem exists_oneWallCanonicalReflectedLaw_with_reverseGreaterY_of_horizons
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall)
    (hPhysical : IsLocallyClosed (insert wall I))
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → ((Fin m) → ℝ) × ((Fin (m+1)) → ℝ))
    (L U : ℝ≥0 → Ω → (Fin m) → ℝ) (B : (Fin m) → ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hZ : StronglyAdapted ℱ Z) (hL : StronglyAdapted ℱ L) (hU : StronglyAdapted ℱ U)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hZc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => Z s ω) t)
    (hLUc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousOn (fun s => L s ω) (Iic t) ∧ ContinuousOn (fun s => U s ω) (Iic t))
    (hBc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => B i t ω))
    (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (hAC : ∀ n, Q n ≪ P)
    (hAlive : ∀ n : ℕ, ∀ᵐ ω ∂Q n, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω)
    (hQ : ∀ m n : ℕ, m ≤ n → ∀ A : Set Ω,
      MeasurableSet[ℱ (m : ℝ≥0)] A → Q n A = Q m A)
    (hB : ∀ (n : ℕ) i, IsBrownianReal (B i) (Q n))
    (hind : ∀ (n : ℕ) i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) (Q n))
    (hVec : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (fun i => B i t ω) - (fun i => B i s ω)) inferInstance)
      (ℱ s) (Q n))
    (hDrivers : ∀ n : ℕ, iIndepFun (fun i ω t => B i t ω) (Q n))
    (hLower : ∀ n : ℕ, IndepFun (fun ω t i => B i t ω) (fun ω t => (Z t ω).2) (Q n))
    (C : ∀ n : ℕ, ReflectedContactHorizon (Q n) (hB n) ℱ hBa (hind n) a b
      (oneWallLowerContactGap (InterlacingWallIndices.greaterY m) isLower wall) (oneWallUpperContactGap (InterlacingWallIndices.greaterY m) isLower wall) Z (n : ℝ≥0))
    (hPush : ∀ n : ℕ, (C n).lowerPush = L ∧ (C n).upperPush = U)
    (hX : ∀ (n : ℕ), ∀ᵐ ω ∂Q n, ∀ t ≤ (n : ℝ≥0), ∀ i, (Z t ω).1 i ∈ insert wall I) :
    let W := reflectedPathValues Z L U B
    ∃ (ν : Measure C(ℝ≥0,ReflectedPathValues (Fin m) (Fin (m+1))))
      (F : ∀ n : ℕ, Ω → Segment (ReflectedPathValues (Fin m) (Fin (m+1))) n)
      (hν : IsProbabilityMeasure ν),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν a b I (InterlacingWallIndices.greaterY m) isLower wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin (m+1))) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin (m+1)))) =>
        (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin (m+1))) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ n : ℕ, Measurable[ℱ (n : ℝ≥0)] (F n)) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω →
        ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω) ∧
      (∀ n, ν.map (ContinuousPathHorizon.restrict n) = (Q n).map (F n)) ∧
      HasCanonicalOneWallReflectedSDER (ν.map (greaterYReverseReflectedPath m))
        (fun z => a (-z)) (fun z => -b (-z)) ((fun z : ℝ => -z) ⁻¹' I)
        (InterlacingWallIndices.greaterY m) (!isLower) (-wall) ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin (m+1))) =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) (ν.map (greaterYReverseReflectedPath m))) ∧
      iIndepFun (fun i (f : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin (m+1)))) =>
        (canonicalReflectedDriver i).comp f) (ν.map (greaterYReverseReflectedPath m)) ∧
      IndepFun (fun f : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin (m+1))) =>
        canonicalReflectedDriverVector.comp f) (fun f => canonicalReflectedLowerRow.comp f)
        (ν.map (greaterYReverseReflectedPath m)) := by
  intro W
  obtain ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw⟩ :=
    exists_oneWallCanonicalReflectedLaw_of_horizons R (InterlacingWallIndices.greaterY m) D hPhysical
      P ℱ Z L U B τ hτ hNull hZ hL hU hBa hZc hLUc hBc Q hAC hAlive hQ
      hB hind hVec hDrivers hLower C hPush hX
  letI := hν
  have hFm (j : ℕ) : Measurable (F j) := (hF j).mono (ℱ.le _) le_rfl
  have hEq (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t : Iic (j : ℝ≥0), F j ω t = W t ω := by
    filter_upwards [(hAC j).ae_le hWindow,hAlive j] with ω h hLive t
    exact h j hLive t
  have hRefSDER := hasCanonicalOneWallReflectedSDER_reverseGreaterY_of_horizons R D hPhysical
    ν Q F hFm hLaw Z L U B hEq hZ hL hU hBa hB hind C hPush hX
  obtain ⟨hRefVInd,hRefDInd,hRefYInd⟩ := reverseGreaterY_canonicalDrivers_of_horizon_laws
    ν Q F hFm hLaw Z L U B hEq hZ hL hU hBa hVec hDrivers hLower
  exact ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw,hRefSDER,hRefVInd,hRefDInd,hRefYInd⟩

end InterlacingDiffusions.Stochastic
