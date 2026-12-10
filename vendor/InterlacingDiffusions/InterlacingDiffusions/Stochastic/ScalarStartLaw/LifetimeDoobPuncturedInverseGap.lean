module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobPuncturedChartUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PuncturedEntranceInverseGap

/-! The physical lower-wall inverse-gap estimate on an actual punctured
lifetime determinant entrance, localized at its first chart exit. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw

/-- A fixed compact chart gives integrable physical inverse gaps for the
actual punctured determinant Doob source from an interior coincidence.
The conclusion holds uniformly for all smaller observation horizons. -/
theorem lifetimeDoob_punctured_chart_inverseGap_timeIntegral_bound
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {hBa₀ : StronglyAdapted ℱ₀ B₀}
    {hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
    (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I)
    (hdual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    {N : ℕ} {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x₀)
    (hW : derivativeDeterminant h x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((N+1)-1 : ℕ)
      (fun z => actualLifetimeRegularDensity F₀ R hNull₀ hc hk t z y) x₀)
    (hMeas : Measurable (fun y : interiorStrictChamber I (N+1) => evaluationDeterminant h y.val))
    (hPos : ∀ y : interiorStrictChamber I (N+1), 0 < evaluationDeterminant h y.val)
    (hEig : ∀ (t : ℝ≥0) (y : interiorStrictChamber I (N+1)),
      ∫⁻ z, ENNReal.ofReal (evaluationDeterminant h z.val) ∂actualFellerKMKernel F₀ R hNull₀ hc hk t y =
        fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h y.val))
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel (interiorStrictChamber I (N+1)) C(ℝ≥0,E)) [IsMarkovKernel κ]
    (read : C(E,Fin (N+1) → ℝ))
    (Y : interiorStrictChamber I (N+1) → ℝ≥0 → C(ℝ≥0,E) → interiorStrictChamber I (N+1))
    (hY : ∀ x t, StronglyMeasurable (Y x t))
    (hRead : ∀ x t, (fun p => (Y x t p).val) =ᵐ[κ x] fun p => read (p t))
    (hLive : ∀ x, ∀ᵐ p ∂κ x, ∀ t, read (p t) ∈ interiorStrictChamber I (N+1))
    (U : MarkovTransitionFamily (interiorStrictChamber I (N+1)))
    (hKernel : ∀ s t, U.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk (t-s)
      (fellerDoobEigenvalue rate (t-s)) (fun z => ENNReal.ofReal (evaluationDeterminant h z.val)))
    (hFDD : ∀ x, HasMarkovFiniteDimensionalLaws (κ x) (Y x) (Measure.dirac x) U)
    (P : Measure C(PositiveTime,E)) [IsFiniteMeasure P]
    (hTail : ∀ s : PositiveTime, P.map (restrict s) = κ ∘ₘ
      confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure (volume : Measure ℝ) I)
        (actualLifetimeRegularDensity F₀ R hNull₀ hc hk) h rate x₀ s.val) :
    ∃ l u : ℝ, x₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧ ∃ K C : ℝ≥0,
      LipschitzOnWith K (scalarLampertiPrimitive a c) (Icc l u) ∧
      ∀ (T : ℝ), 0 < T → T < 1 → ∀ i j : Fin (N+1), i < j →
        let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) (N+1))
        let W (t : ℝ) (p : C(PositiveTime,E)) := (D t).indicator (fun q =>
          (read (q (positiveTimeOfReal t)) j - read (q (positiveTimeOfReal t)) i)⁻¹) p
        Integrable (fun q : ℝ × C(PositiveTime,E) => W q.1 q.2) ((volume.restrict (Ioc 0 T)).prod P) ∧
          Integrable (fun p => ∫ t in Ioc 0 T, W t p) P ∧
          (∫ p, (∫ t in Ioc 0 T, W t p) ∂P) ≤
            (K : ℝ)*(C : ℝ) * ∫ t in Ioc 0 T,
              brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a c x₀) t := by
  obtain ⟨l,u,hx,hseg,C,g,hC,_,hG,hDom⟩ :=
    lifetimeDoob_punctured_chart_terminalMeasure_le_gaussianEntrance F₀ R hNull₀ hc hk
      hb hdual hx₀ h rate hh hW hJet hMeas hPos hEig κ read Y hY hRead hLive U hKernel hFDD P hTail
  obtain ⟨K,hK⟩ := exists_lipschitzOnWith_lampertiPrimitive_Icc R hc hseg
  obtain ⟨v,_⟩ := exists_interior_coalescing_sequence (N+1) R.isOpen hx₀
  refine ⟨l,u,hx,hseg,K,C.toNNReal,hK,?_⟩
  intro T hT hT₁ i j hij
  exact puncturedEntrance_inverseGap_timeIntegral_bound P read R hc hseg hK (v 0) hG
    x₀ C.toNNReal (fun s hs => by simpa only [ENNReal.coe_toNNReal hC] using hDom s hs)
    hT hT₁ hij

end InterlacingDiffusions.Stochastic.ScalarStartLaw
