module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerConditionalTransition
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYRankedCompactEpsilon

/-! The exact greater-Y conditional killed kernel after the positive
remaining time is removed from its resolved compact tests. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q₀ : Measure Ξ} [IsFiniteMeasure Q₀] {n : ℕ}
local notation "r₀" => greaterYFlowRankEquiv n
local notation "live₀" => interlacingLiveSet {z | greaterYInterlaces z.1 z.2} I I

theorem nnrealKilledCarrierMeasure_eq_bind_actualGreaterYFellerBlock_of_conditional_mean
    (z : live₀)
    (U : ℝ≥0 → Ξ → (Fin n → ℝ) × (Fin (n+1) → ℝ))
    (σ : Ξ → WithTop ℝ≥0)
    (hσ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < σ ω})
    (hU : ∀ u, Measurable (U u))
    (hLive : ∀ᵐ ω ∂Q₀, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) < σ ω → U u ω ∈ live₀)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ξ)
    (hStrict : ∀ᵐ ω ∂Q₀, (t : WithTop ℝ≥0) < σ ω →
      StrictMono (Sum.elim (U t ω).1 (U t ω).2 ∘ r₀))
    (hMean : ActualRankedCompactConditionalMean (Q₀ := Q₀) F G R hNull hc hk r₀ U σ s t A)
    {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperN a b I c k v = ⊤) :
    nnrealKilledCarrierMeasure (Q₀.restrict A) z U σ t =
      (nnrealKilledCarrierMeasure (Q₀.restrict A) z U σ s).bind
        (actualGreaterYFellerBlockKernel F G R hNull hc hk (t-s)) := by
  let hw := isClosed_greaterYInterlacing n
  have := actualGreaterYFellerBlockKernel_isFinite F G R hNull hc hk (n := n) hv hl hu (t-s)
  apply nnrealKilledCarrierMeasure_eq_bind_of_ranked_conditional_tests Q₀ r₀ R.isOpen hw z U σ hσ hU
  intro f hf
  have hd : 0 < (t : ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have he : ((t : ℝ)-s).toNNReal = t-s := by
    simpa only [Real.toNNReal_coe] using congrArg Real.toNNReal (NNReal.coe_sub hst.le).symm
  have hK := f.hasCompactSupport
  have hEps := actualFellerRankedCompactGreaterYTest_epsilon_hypotheses
    F G R hNull hc hk hK hf f Subset.rfl hv hl hu
  have h := setIntegral_ranked_actualFellerBlockTest_eq_of_conditional_mean F G R hNull hc hk r₀ hw
    z U σ hσ hU hLive hst A hStrict hMean hK hf f Subset.rfl
    (fun d hd => by
      have := actualGreaterYFellerBlockKernel_isFinite F G R hNull hc hk (n := n) hv hl hu d.toNNReal
      have h (u : live₀) := integral_ranked_actualGreaterYFellerBlockKernel_eq_test
        F G R hNull hc hk hv hl hu hK hf f Subset.rfl hd u
      simp_rw [← h]
      exact (rankedLiveCompactFunction (S := live₀) r₀ f).continuous.stronglyMeasurable.integral_kernel.measurable)
    hEps.1 hEps.2.1 hEps.2.2
  have hAct (u : live₀) := integral_ranked_actualGreaterYFellerBlockKernel_eq_test
    F G R hNull hc hk hv hl hu hK hf f Subset.rfl hd u
  simp only [he] at hAct
  simp_rw [hAct]
  exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
