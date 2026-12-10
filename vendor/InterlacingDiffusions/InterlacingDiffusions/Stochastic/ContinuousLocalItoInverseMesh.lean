module

public import InterlacingDiffusions.Stochastic.ContinuousLocalItoWeightedMesh
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesIto

/-! A nonvanishing diffusion coefficient permits recovery of its
original Brownian increment from the actual local martingale part. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_indistinguishable)

namespace InterlacingDiffusions.Stochastic

/-- The actual Brownian increment is recovered by weighting the
martingale increments by the reciprocal diffusion coefficient. -/
theorem continuousLocalIto_inverseLeftSum_tendstoInMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hK0 : ∀ᵐ ω ∂P, ∀ t, K t ω ≠ 0) (T : ℝ≥0) :
    TendstoInMeasure P
      (randomLeftSum (continuousLocalIto hB ℱ hBa hind K hKa hKc) (fun t ω => (K t ω)⁻¹) T)
      atTop (fun ω => B T ω-B 0 ω) := by
  let W (t : ℝ≥0) (ω : Ω) := (K t ω)⁻¹
  have hWa : StronglyAdapted ℱ W := fun t => ((hKa t).measurable.inv).stronglyMeasurable
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [hKc,hK0] with ω hc hn
    exact hc.inv₀ hn
  have h := continuousLocalIto_weightedLeftSum_tendstoInMeasure hB ℱ hBa hind W K hWa hKa hWc hKc T
  have h1 : ∀ᵐ ω ∂P, ∀ t, W t ω * K t ω = 1 :=
    hK0.mono fun ω hω t => inv_mul_cancel₀ (hω t)
  have hU := continuousLocalIto_indistinguishable hB ℱ hBa hind
    (fun t ω => W t ω * K t ω) (fun _ _ => 1) (fun t => (hWa t).mul (hKa t))
    (fun _ => stronglyMeasurable_const) (hWc.mp (hKc.mono fun _ hK hW => hW.mul hK))
    (Eventually.of_forall fun _ => continuous_const) h1
  apply TendstoInMeasure.congr_right _ h
  filter_upwards [hU,ScalarStartLaw.continuousLocalIto_one_eq_increment hB hBa hind T] with ω hω hb
  exact (hω T).trans hb

end InterlacingDiffusions.Stochastic
