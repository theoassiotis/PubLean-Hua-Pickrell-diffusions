module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobPuncturedInverseGap
public import InterlacingDiffusions.Stochastic.PositiveTimeObservedTail
public import InterlacingDiffusions.Stochastic.PositiveTimeObservedIntegral

/-! The physical inverse-gap estimate for an observed row of the actual
positive-time carrier, with its own determinant Doob transitions. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw

/-- The inverse-gap estimate on a projected punctured row requires only
the actual delayed Markov finite-dimensional laws with the normalized
confluent marginals. The deterministic-start continuous source kernel
and the projected tail identity are derived. -/
theorem lifetimeDoob_observed_punctured_chart_inverseGap_timeIntegral_bound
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
    (P : Measure C(PositiveTime,E)) [IsProbabilityMeasure P]
    (read : C(E,Fin (N+1) → ℝ))
    (U : MarkovTransitionFamily (interiorStrictChamber I (N+1)))
    (hKernel : ∀ s t, U.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk (t-s)
      (fellerDoobEigenvalue rate (t-s)) (fun z => ENNReal.ofReal (evaluationDeterminant h z.val)))
    (Y : PositiveTime → ℝ≥0 → C(ℝ≥0,E) → interiorStrictChamber I (N+1))
    (hRead : ∀ s t, (fun p => (Y s t p).val) =ᵐ[P.map (PositiveTimePathLaw.restrict s)]
      fun p => read (p t))
    (hFDD : ∀ s : PositiveTime, HasMarkovFiniteDimensionalLaws
      (P.map (PositiveTimePathLaw.restrict s)) (Y s)
      (confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure (volume : Measure ℝ) I)
        (actualLifetimeRegularDensity F₀ R hNull₀ hc hk) h rate x₀ s.val) U) :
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
  let n := N+1
  let J := interiorStrictChamber I n
  let η := fellerDoobEigenvalue rate
  let H (z : J) := ENNReal.ofReal (evaluationDeterminant h z.val)
  let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure (n := n) (volume : Measure ℝ) I)
    (actualLifetimeRegularDensity F₀ R hNull₀ hc hk) h rate x₀
  obtain ⟨v,_⟩ := exists_interior_coalescing_sequence n R.isOpen hx₀
  let z₀ := v 0
  obtain ⟨κ,hκ,M,hM,hActual⟩ := exists_actualLifetimeDoob_positionKernel F₀ R hNull₀ hc hk
    z₀ H hMeas.ennreal_ofReal (fun z => ⟨ENNReal.ofReal_pos.mpr (hPos z),ENNReal.ofReal_lt_top⟩)
    η (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hEig
  have hEq : M = U := by
    have hKu : M.kernel = U.kernel := funext fun s => funext fun t => (hM s t).trans (hKernel s t).symm
    cases M
    cases U
    cases hKu
    rfl
  have hLives := fun z => (hActual z).1
  have hActualFDD (z : J) : HasMarkovFiniteDimensionalLaws (κ z)
      (fun t p => observationIn z₀ id (p t)) (Measure.dirac z) U := hEq ▸ (hActual z).2
  let : IsMarkovKernel κ := hκ
  let Q := P.map (fun p : C(PositiveTime,E) => read.comp p)
  have hMap : Measurable (fun p : C(PositiveTime,E) => read.comp p) :=
    (read.continuous_postcomp (X := PositiveTime)).measurable
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hMap.aemeasurable).2 inferInstance
  obtain ⟨hν,_,_⟩ := lifetimeConfluentDoob_entranceLaw_of_actual_eigenfunction F₀ R hNull₀ hc hk
    hb hdual hx₀ h rate hh hW hJet hMeas hPos hEig
  have hJ : IsOpen J := isOpen_interiorStrictChamber R.isOpen n
  have hTail (s : PositiveTime) : Q.map (PositiveTimePathLaw.restrict s) = κ ∘ₘ ν s.val := by
    let : IsProbabilityMeasure (ν s.val) := hν _ s.property
    exact observedPuncturedPath_tail_eq_comp_of_markovFDD hJ.measurableSet z₀ κ U hActualFDD
      hLives P read s (ν s.val) (Y s) (hFDD s) (hRead s)
  let W (_ : J) (t : ℝ≥0) (p : C(ℝ≥0,Fin n → ℝ)) := observationIn z₀ id (p t)
  have hWm (z : J) (t : ℝ≥0) : StronglyMeasurable (W z t) :=
    ((measurable_observationIn hJ.measurableSet z₀ measurable_id).comp
      (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hWread (z : J) (t : ℝ≥0) : (fun p => (W z t p).val) =ᵐ[κ z]
      fun p => (ContinuousMap.id (Fin n → ℝ)) (p t) :=
    (hLives z).mono fun p hp => observationIn_coe_of_mem z₀ id _ (hp t)
  obtain ⟨l,u,hx,hseg,K,C,hK,hBound⟩ :=
    lifetimeDoob_punctured_chart_inverseGap_timeIntegral_bound F₀ R hNull₀ hc hk
      hb hdual hx₀ h rate hh hW hJet hMeas hPos hEig κ (ContinuousMap.id (Fin n → ℝ))
      W hWm hWread hLives U hKernel hActualFDD Q hTail
  refine ⟨l,u,hx,hseg,K,C,hK,?_⟩
  intro T hT hT₁ i j hij
  let V := interiorStrictChamber (Ioo l u) n
  have hV : IsOpen V := isOpen_interiorStrictChamber isOpen_Ioo n
  let f (z : Fin n → ℝ) : ℝ := (z j-z i)⁻¹
  have hf : Measurable f := ((measurable_pi_apply j).sub (measurable_pi_apply i)).inv
  obtain ⟨hInt,_,hExpected⟩ := hBound T hT hT₁ i j hij
  obtain ⟨hJoint,hTime,hExpect⟩ := puncturedChart_timeIntegral_of_observedLaw P read hV f hf T hInt
  exact ⟨hJoint,hTime,hExpect.trans_le hExpected⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
