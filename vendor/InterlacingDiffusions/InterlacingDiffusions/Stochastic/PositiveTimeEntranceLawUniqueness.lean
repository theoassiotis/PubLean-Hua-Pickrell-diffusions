module

public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel

/-! The source entrance cylinders determine the physical continuous law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

open ContinuousPathHorizon ScalarStartLaw

/-- Entrance cylinders determine the continuous position law when the
typed readout agrees at every deterministic positive time. -/
theorem measure_eq_of_common_positionEntranceFDD_ae_readout
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : MeasurableSet S) (z₀ : S)
    (a : ℕ → ℝ≥0) (hLim : Tendsto a atTop (𝓝 0)) (hPos : ∀ n, 0 < a n)
    (P Q : Measure C(PositiveTime,E)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ t : PositiveTime, ∀ᵐ p ∂P, p t ∈ S)
    (hQ : ∀ t : PositiveTime, ∀ᵐ p ∂Q, p t ∈ S)
    (η : ℝ≥0 → Measure S) (M : MarkovTransitionFamily S)
    (hPFDD : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) η M)
    (hQFDD : HasEntranceFiniteDimensionalLaws Q (observe (observationIn z₀ id) z₀) η M) : P = Q := by
  apply measure_eq_of_restrict_eq a hLim hPos
  intro n
  let s : PositiveTime := ⟨a n,hPos n⟩
  let T := restrict (E := E) s
  have hT : Measurable T := measurable_restrict s
  let Z (t : ℝ≥0) (p : C(ℝ≥0,E)) := observationIn z₀ id (p t)
  have hO : Measurable (observationIn z₀ id) := measurable_observationIn hS z₀ measurable_id
  have hZ (t : ℝ≥0) : Measurable (Z t) := hO.comp (ContinuousMap.measurable_eval t)
  have hShift (t : ℝ≥0) (p : C(PositiveTime,E)) :
      observe (observationIn z₀ id) z₀ (a n+t) p = Z t (T p) :=
    dite_eq_left ((hPos n).trans_le le_self_add)
  have recent (ν : Measure C(PositiveTime,E)) [IsProbabilityMeasure ν]
      (hν : HasEntranceFiniteDimensionalLaws ν (observe (observationIn z₀ id) z₀) η M) :
      HasMarkovFiniteDimensionalLaws (ν.map T) Z (η (a n)) (entranceShiftTransitions M (a n)) :=
    (hν (a n) (hPos n)).map_base T hT
      (fun t => measurable_observe (observationIn z₀ id) hO z₀ (a n+t)) hZ (fun t p => (hShift t p).symm)
  have valid (ν : Measure C(PositiveTime,E)) (hν : ∀ t : PositiveTime, ∀ᵐ p ∂ν, p t ∈ S) (t : ℝ≥0) :
      (fun p => (Z t p).val) =ᵐ[ν.map T] fun p => p t := by
    have hEq : MeasurableSet {p : C(ℝ≥0,E) | (Z t p).val = p t} :=
      measurableSet_eq_fun (measurable_subtype_coe.comp (hZ t)) (ContinuousMap.measurable_eval t)
    apply (ae_map_iff hT.aemeasurable hEq).mpr
    exact (hν ⟨a n+t,(hPos n).trans_le le_self_add⟩).mono fun p hp =>
      observationIn_coe_of_mem z₀ id _ hp
  let : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (Q.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  exact measure_eq_of_common_markovFDD_readout (P.map T) (Q.map T) Z Z hZ hZ
    Subtype.val measurable_subtype_coe (valid P hP) (valid Q hQ) (η (a n)) (entranceShiftTransitions M (a n))
    (recent P hPFDD) (recent Q hQFDD)

/-- Two physical continuous entrance laws are equal when their typed
position observations have the same entrance cylinders. -/
theorem measure_eq_of_common_positionEntranceFDD
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : MeasurableSet S) (z₀ : S)
    (a : ℕ → ℝ≥0) (hLim : Tendsto a atTop (𝓝 0)) (hPos : ∀ n, 0 < a n)
    (P Q : Measure C(PositiveTime,E)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ S)
    (hQ : ∀ᵐ p ∂Q, ∀ t : PositiveTime, p t ∈ S)
    (η : ℝ≥0 → Measure S) (M : MarkovTransitionFamily S)
    (hPFDD : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) η M)
    (hQFDD : HasEntranceFiniteDimensionalLaws Q (observe (observationIn z₀ id) z₀) η M) : P = Q :=
  measure_eq_of_common_positionEntranceFDD_ae_readout hS z₀ a hLim hPos P Q
    (fun t => hP.mono fun _ hp => hp t) (fun t => hQ.mono fun _ hp => hp t) η M hPFDD hQFDD

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
