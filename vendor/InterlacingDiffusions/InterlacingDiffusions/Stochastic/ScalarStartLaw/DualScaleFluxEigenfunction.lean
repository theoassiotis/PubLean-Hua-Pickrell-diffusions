module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralEndpointFlux
public import InterlacingDiffusions.Stochastic.SpectralLifetimeEigenfunction

/-! The genuine dual killed eigenrelation (43) of arXiv:1607.07182v3.
The actual compact stopped expectations pass to the lifetime law using
the conservative primal scale-flux tails, including accessible dual
endpoints. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x - b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- The actual killed dual transition sends the normalized scale derivative
of the primal eigenfunction to the same exponential eigenmultiple. The
signed tails come from the corresponding actual conservative primal law. -/
theorem dual_kernel_scaleFlux_eigenfunction_of_tails
    {k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ 2 φ I)
    (hφi : Integrable φ (scalarSpeedMeasure a b I c k))
    (rate : ℝ) (hEigen : EqOn (scalarDiffusionGenerator a b φ) (fun x => -rate * φ x) I)
    (hTails : ∀ y ∈ I, scalarScaleFlux a b c k φ y =
      rate * ∫ z in Ioi y, φ z ∂scalarSpeedMeasure a b I c k ∧
      scalarScaleFlux a b c k φ y =
        -rate * ∫ z in Iic y, φ z ∂scalarSpeedMeasure a b I c k)
    (x : I) (t : ℝ≥0) :
    (∫ z, scalarScaleFlux a b c k φ z ∂G.kernel R.dual (x,t)) =
      Real.exp (-rate*(t:ℝ)) * scalarScaleFlux a b c k φ x.val := by
  let D := ‖rate‖ * ∫ z, ‖φ z‖ ∂scalarSpeedMeasure a b I c k
  obtain ⟨hC,hD⟩ := scaleFlux_dual_differential_eigenfunction R hc hk φ hφ rate hEigen
  obtain ⟨hL,hU⟩ := tendsto_scaleFlux_compact_endpoints_of_tails R
    (exhaustionAtStart E (startingStage E x) (mem_startingStage E x)) hφi hTails
  rw [G.kernel_apply R.dual]
  exact (G.interior x).killedLaw_eigen_of_bounded_eigenfunction R.dual
    (scalarScaleFlux a b c k φ) hC rate hD D.toNNReal
    (fun y hy => (norm_scaleFlux_le_of_upperTail hφi (hTails y hy).1).trans
      (Real.le_coe_toNNReal _)) hL hU t

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
