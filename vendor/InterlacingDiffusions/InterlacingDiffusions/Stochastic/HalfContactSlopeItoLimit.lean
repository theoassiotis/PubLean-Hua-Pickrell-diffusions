module

public import InterlacingDiffusions.Stochastic.ContinuousWeightStoppedOccupation
public import InterlacingDiffusions.Stochastic.HalfContactFiniteVariation

/-! The actual smooth half-contact slope deficit removes the stopped
canonical stochastic integral on a nonnegative zero-occupation window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

section Ito
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (D K : ℝ≥0 → Ω → ℝ)
  (hDa : StronglyAdapted ℱ D) (hKa : StronglyAdapted ℱ K)
  (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
  (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))

include hDa hKa hDc hKc in
/-- The original canonical stochastic integral weighted by
`1 - softAbsoluteSlope (1/(n+1))` tends to zero at the actual stop. -/
theorem halfContactWeight_localIto_stopped_tendsto_zero
    (T : ℝ≥0) (ρ : Ω → ℝ≥0) (hρm : Measurable ρ)
    (hρstop : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρ : ∀ᵐ ω ∂P, ρ ω ≤ T)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 ≤ D t ω)
    (hOccupation : ∀ᵐ ω ∂P,
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)), D r.toNNReal ω ≠ 0) :
    TendstoInMeasure P (fun n ω => continuousLocalIto hB ℱ hBa hind
      (fun t ω => halfContactWeight n (D t ω) * K t ω)
      (adapted_continuousWeight_mul ℱ halfContactWeight continuous_halfContactWeight D K hDa hKa n)
      (ae_continuous_continuousWeight_mul halfContactWeight continuous_halfContactWeight D K hDc hKc n)
      (ρ ω) ω) atTop 0 :=
  continuousWeight_localIto_stopped_tendsto_zero_of_zero_occupation
    hB ℱ hBa hind halfContactWeight continuous_halfContactWeight D K hDa hKa hDc hKc
    2 T norm_halfContactWeight_le_two (fun _ hx => halfContactWeight_tendsto_zero_of_pos hx)
    ρ hρm hρstop hρ hNonneg hOccupation
end Ito

namespace LinearTraceOccupation
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual affine-trace half-contact integrand in coordinate `i`. -/
def halfContactTraceIntegrand (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (i : ι) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  halfContactWeight n (trace c d (S.X t ω)) * (c i * S.K t ω i)

theorem adapted_halfContactTraceIntegrand (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (i : ι) (n : ℕ) :
    StronglyAdapted S.filtration (halfContactTraceIntegrand S c d i n) := by
  apply adapted_continuousWeight_mul S.filtration halfContactWeight continuous_halfContactWeight
  · exact fun t => ((traceCLM c).continuous.comp_stronglyMeasurable (S.hXa t)).sub stronglyMeasurable_const
  · exact fun t => stronglyMeasurable_const.mul (S.hKa i t)

theorem ae_continuous_halfContactTraceIntegrand (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (i : ι) (n : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t => halfContactTraceIntegrand S c d i n t ω) := by
  apply ae_continuous_continuousWeight_mul halfContactWeight continuous_halfContactWeight
  · exact S.hXc.mono fun ω hc => ((traceCLM c).continuous.comp hc).sub continuous_const
  · exact (S.hKc i).mono fun ω hc => continuous_const.mul hc

/-- This is the genuine canonical integral of the affine-trace integrand. -/
def halfContactTraceIto (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (i : ι) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (S.hB i) S.filtration (S.hBa i) (S.hind i)
    (halfContactTraceIntegrand S c d i n)
    (adapted_halfContactTraceIntegrand S c d i n)
    (ae_continuous_halfContactTraceIntegrand S c d i n)

/-- Direct adapter for the actual affine occupation data. Nonnegative stopped
trace and its already-proved zero occupation remove each stochastic coordinate. -/
theorem halfContactTraceIto_stopped_tendsto_zero (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (i : ι) (T : ℝ≥0)
    (ρ : Ω → ℝ≥0) (hρm : Measurable ρ)
    (hρstop : IsStoppingTime S.filtration (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρ : ∀ᵐ ω ∂P, ρ ω ≤ T)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 ≤ trace c d (S.X t ω))
    (hOccupation : ∀ᵐ ω ∂P,
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)), trace c d (S.X r.toNNReal ω) ≠ 0) :
    TendstoInMeasure P (fun n ω => halfContactTraceIto S c d i n (ρ ω) ω) atTop 0 := by
  exact halfContactWeight_localIto_stopped_tendsto_zero (S.hB i) S.filtration (S.hBa i) (S.hind i)
    (fun t ω => trace c d (S.X t ω)) (fun t ω => c i * S.K t ω i)
    (fun t => ((traceCLM c).continuous.comp_stronglyMeasurable (S.hXa t)).sub stronglyMeasurable_const)
    (fun t => stronglyMeasurable_const.mul (S.hKa i t))
    (S.hXc.mono fun ω hc => ((traceCLM c).continuous.comp hc).sub continuous_const)
    ((S.hKc i).mono fun ω hc => continuous_const.mul hc)
    T ρ hρm hρstop hρ hNonneg hOccupation
end LinearTraceOccupation
end InterlacingDiffusions.Stochastic
