module

public import InterlacingDiffusions.Stochastic.StieltjesMeasurability
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobInputLaw

/-! Measurability of the actual signed Stieltjes primitive evaluated
at a sample-dependent horizon. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

private theorem aestronglyMeasurable_at_random_horizon {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, StronglyMeasurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (T : Ω → ℝ≥0) (hT : Measurable T) :
    AEStronglyMeasurable (fun ω => X (T ω) ω) P := by
  obtain ⟨F,hF,hEq⟩ := ScalarStartLaw.exists_measurable_lowerContinuousPath P X
    (fun t => (hX t).measurable) hXc
  have hEval : Continuous (fun p : C(ℝ≥0,ℝ) × ℝ≥0 => p.1 p.2) := continuous_eval
  exact (((hEval.measurable.comp (hF.prodMk hT)).stronglyMeasurable).aestronglyMeasurable).congr
    (hEq.mono fun ω hω => hω (T ω))

/-- The signed integral against two actual continuous Stieltjes pushes
has an a.e. measurable value at a measurable random horizon, using
only pointwise measurability of the integrand and of the net push. -/
theorem aestronglyMeasurable_signedStieltjesIntegral_random_horizon
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (kL kU : Ω → StieltjesFunction ℝ≥0) (L : ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0) (hT : Measurable T)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω)) (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hL : ∀ t, StronglyMeasurable (L t))
    (hR : ∀ t, StronglyMeasurable (fun ω => kL ω t-kU ω t)) :
    AEStronglyMeasurable (fun ω => signedStieltjesIntegral kL kU L (T ω) ω) P := by
  let R (t : ℝ≥0) (ω : Ω) := kL ω t-kU ω t
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => R t ω) := by
    filter_upwards [hkL,hkU] with ω hl hu
    exact hl.sub hu
  let M (n : ℕ) (ω : Ω) := signedStieltjesMeshSum kL kU L (T ω) n ω
  have hm (n i : ℕ) : Measurable (fun ω => uniformTime (T ω) n i) :=
    (hT.div_const _).mul_const _
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := M) (fun n => ?_) ?_
  · have hmL (i : ℕ) := aestronglyMeasurable_at_random_horizon P L hL hLc _ (hm n i)
    have hmR (i : ℕ) := aestronglyMeasurable_at_random_horizon P R hR hRc _ (hm n i)
    have h := Finset.aestronglyMeasurable_sum (Finset.range n) (fun i _ =>
      (hmL i).mul ((hmR (i+1)).sub (hmR i)))
    convert h using 1
    funext ω
    simp [M,R,signedStieltjesMeshSum,Finset.sum_apply]
  · filter_upwards [hkL,hkU,hLc] with ω hl hu hc
    exact tendsto_uniformStieltjesNetSum (kL ω) (kU ω) hl hu (T := T ω) hc.continuousOn

end InterlacingDiffusions.Stochastic
