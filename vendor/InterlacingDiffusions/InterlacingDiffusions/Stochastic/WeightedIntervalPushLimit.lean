module

public import InterlacingDiffusions.Stochastic.IntervalPushExpectation

/-! Remove bounds on individual regulators by an increasing sequence of
chart prefixes, using one integrable endpoint and occupation envelope. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace InterlacingDiffusions.Stochastic

/-- If the stopped tests admit a common integrable endpoint envelope and
their time integrals come from one nonnegative observation, a converging
sequence of prefixes transfers the bounds to the full stopped regulators.
The ambient measure can be the exact terminal tilt used for every prefix. -/
theorem integrable_stoppedRegulatorPair_of_occupation_envelope
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (ρ : Ω → ℝ≥0) (ρn : ℕ → Ω → ℝ≥0)
    (hρn : ∀ᵐ ω ∂Q, Tendsto (fun n => ρn n ω) atTop (𝓝 (ρ ω)) ∧ ∀ n, ρn n ω ≤ ρ ω)
    (hcL : ∀ᵐ ω ∂Q, ContinuousAt (kL ω) (ρ ω))
    (hcU : ∀ᵐ ω ∂Q, ContinuousAt (kU ω) (ρ ω))
    (hL0 : ∀ᵐ ω ∂Q, kL ω 0 = 0) (hU0 : ∀ᵐ ω ∂Q, kU ω 0 = 0)
    (E : Ω → ℝ) (En : ℕ → Ω → ℝ) (hE : Integrable E Q)
    (hEnI : ∀ n, Integrable (En n) Q) (hEn : ∀ n, En n ≤ᵐ[Q] E)
    (c : ℝ → Ω → ℝ)
    (hci : ∀ᵐ ω ∂Q, IntegrableOn (fun t => c t ω) (Ioc (0 : ℝ) (ρ ω : ℝ)) volume)
    (hcn : ∀ᵐ ω ∂Q, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)), 0 ≤ c t ω)
    (hcI : Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (ρ ω : ℝ), c t ω) Q)
    (hcnI : ∀ n, Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (ρn n ω : ℝ), c t ω) Q)
    (hkI : ∀ n, Integrable (fun ω => kL ω (ρn n ω) + kU ω (ρn n ω)) Q)
    (hBound : ∀ n, (∫ ω, (kL ω (ρn n ω) + kU ω (ρn n ω)) ∂Q) ≤
      (∫ ω, En n ω ∂Q) + ∫ ω, (∫ t in Ioc (0 : ℝ) (ρn n ω : ℝ), c t ω) ∂Q) :
    Integrable (fun ω => kL ω (ρ ω) + kU ω (ρ ω)) Q ∧
    (∫ ω, (kL ω (ρ ω) + kU ω (ρ ω)) ∂Q) ≤
      (∫ ω, E ω ∂Q) + ∫ ω, (∫ t in Ioc (0 : ℝ) (ρ ω : ℝ), c t ω) ∂Q := by
  apply integrable_nonneg_limit_of_integral_le hkI
  · intro n
    filter_upwards [hL0,hU0] with ω hLω hUω
    exact add_nonneg (hLω ▸ (kL ω).mono zero_le) (hUω ▸ (kU ω).mono zero_le)
  · filter_upwards [hρn,hcL,hcU] with ω hρω hLω hUω
    exact (hLω.tendsto.comp hρω.1).add (hUω.tendsto.comp hρω.1)
  · intro n
    apply (hBound n).trans
    apply add_le_add (integral_mono_ae (hEnI n) hE (hEn n))
    apply integral_mono_ae (hcnI n) hcI
    filter_upwards [hρn,hci,hcn] with ω hρω hi hn
    exact setIntegral_mono_set hi hn
      (ae_of_all _ (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (hρω.2 n))))

end InterlacingDiffusions.Stochastic
