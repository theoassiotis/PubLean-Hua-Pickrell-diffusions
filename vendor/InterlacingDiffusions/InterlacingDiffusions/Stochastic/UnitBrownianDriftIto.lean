module

public import InterlacingDiffusions.Stochastic.IntervalPushBrownianFormula
public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesIto

/-! The unit-noise Itô formula with the accumulated drift and both
contact integrals retained at an actual bounded stopping time. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

set_option maxHeartbeats 1000000 in
/-- The Brownian martingale term has zero mean on a bounded stopped
prefix where the spatial derivatives of the test are uniformly bounded. -/
theorem unitBrownian_drift_ito_bounded_stopping
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (X β : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hβ : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => β r.toNNReal ω i) volume s t)
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω)) (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0) (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t-kU i ω t))
    (hXI : ∀ i t, (fun ω => X t ω i-X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t)) =ᵐ[P]
      fun ω => B i t ω-B i 0 ω)
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (C : ℝ≥0)
    (hFbound : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      ‖vectorPartial F (Sum.inr i) (timeSpaceState X t ω)‖ ≤ (C : ℝ)) :
    ∃ M : Ω → ℝ, Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
      ∀ᵐ ω ∂P, F (timeSpaceState X (ρ ω) ω) - F (timeSpaceState X 0 ω) =
        M ω +
        (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
          vectorPartial F (Sum.inl ()) (timeSpaceState X r.toNNReal ω)) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
          vectorPartial F (Sum.inr i) (timeSpaceState X r.toNNReal ω) * β r.toNNReal ω i) +
        (∑ i, signedStieltjesIntegral (kL i) (kU i)
          (fun t w => vectorPartial F (Sum.inr i) (timeSpaceState X t w)) (ρ ω) ω) +
        (1/2 : ℝ) * ∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
          vectorSecondPartial F (Sum.inr i) (Sum.inr i) (timeSpaceState X r.toNNReal ω) := by
  let K : ℝ≥0 → Ω → ι → ℝ := fun _ _ _ => 1
  have hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i) :=
    fun _ _ => stronglyMeasurable_const
  have hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i) :=
    fun _ => Eventually.of_forall fun _ => continuous_const
  have hItô (i : ι) (t : ℝ≥0) : (fun ω => X t ω i-X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t)) =ᵐ[P]
        continuousLocalIto (hB i) ℱ (hBa i) (hind i)
          (fun t ω => K t ω i) (hKa i) (hKc i) t :=
    (hXI i t).trans (ScalarStartLaw.continuousLocalIto_one_eq_increment (hB i) (hBa i) (hind i) t).symm
  obtain ⟨J,hJ,hFormula⟩ := timeDependent_ito_C2_finiteVariation_continuous
    B hB ℱ hBa hind hcross hjoint X β K hXa hXc hβ hKa hKc kL kU
    hkL hkU hkL0 hkU0 hRa hItô F hF
  let U (i : ι) (t : ℝ≥0) (ω : Ω) :=
    vectorPartial F (Sum.inr i) (timeSpaceState X t ω)
  have hUa (i : ι) : StronglyAdapted ℱ (U i) := fun t =>
    (vectorPartial_continuous F hF (Sum.inr i)).comp_stronglyMeasurable
      (timeSpaceState_stronglyAdapted ℱ X hXa t)
  have hUc (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t => U i t ω) :=
    hXc.mono fun ω hω =>
      (vectorPartial_continuous F hF (Sum.inr i)).comp (timeSpaceState_continuous X ω hω)
  have hMean (i : ι) :=
    canonicalLocalItoSpec_bounded_stopping_mean (hB i) ℱ (hBa i) (hind i) (U i)
      (hUa i) (hUc i) (J i)
      (by simpa only [U,K,mul_one] using hJ i) ρ hρ T hρT C
      (hFbound.mono fun ω hω t ht => hω t ht i)
  refine ⟨fun ω => ∑ i, J i (ρ ω) ω, integrable_finsetSum _ (fun i _ => (hMean i).1), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hMean i).1)]
    simp only [(hMean _).2,Finset.sum_const_zero]
  · filter_upwards [hFormula] with ω hω
    simpa only [K,one_pow,mul_one,signedStieltjesIntegral] using hω (ρ ω)

end InterlacingDiffusions.Stochastic
