module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobObservedInverseGap
public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel

/-! The lower determinant inverse-gap estimate applies to any observed
joint entrance with the actual projected finite-dimensional laws. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open PositiveTimePathLaw ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {m n : ℕ}

local notation "Y" => interiorStrictChamber I (n+1)
local notation "Pair" => (Fin m → ℝ) × (Fin (n+1) → ℝ)
local notation "d" => actualLifetimeRegularDensity F R hNull hc hk
local notation "K" => actualFellerKMKernel (n := n+1) F R hNull hc hk

/-- Use the actual projected lower entrance FDD to bound the physical
inverse-gap occupation through the common interior starting time. -/
theorem confluentObservedLower_inverseGap_timeIntegral_bound
    {Lb Ld : ℝ≥0} (hb : LipschitzOnWith Lb b I)
    (hd : LipschitzOnWith Ld (fun z => deriv a z-b z) I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (g : Fin (n+1) → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => d t z y) x₀)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y)
    (hDet : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂K t y = fellerDoobEigenvalue rate t * h y)
    {S : Set Pair} (hS : MeasurableSet S) (z₀ : S)
    (down : S → Y) (hDown : Measurable down) (hDownVal : ∀ z, (down z).val = z.val.2)
    (Q : Measure C(PositiveTime,Pair)) [IsProbabilityMeasure Q]
    (hLive : ∀ᵐ p ∂Q, ∀ t : PositiveTime, p t ∈ S)
    (V : MarkovTransitionFamily Y)
    (hV : ∀ s t, V.kernel s t = actualFellerKMDoobKernel F R hNull hc hk
      (t-s) (fellerDoobEigenvalue rate (t-s)) h)
    (hFDD : HasEntranceFiniteDimensionalLaws Q
      (fun t p => down (observe (observationIn z₀ id) z₀ t p))
      (confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) d g rate x₀) V) :
    ∃ l u : ℝ, x₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧ ∃ L C : ℝ≥0,
      LipschitzOnWith L (scalarLampertiPrimitive a c) (Icc l u) ∧
      ∀ (T : ℝ), 0 < T → T < 1 → ∀ i j : Fin (n+1), i < j →
        let read : C(Pair,Fin (n+1) → ℝ) := ⟨Prod.snd,continuous_snd⟩
        let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) (n+1))
        let W (t : ℝ) (p : C(PositiveTime,Pair)) := (D t).indicator (fun q =>
          ((q (positiveTimeOfReal t)).2 j - (q (positiveTimeOfReal t)).2 i)⁻¹) p
        Integrable (fun q : ℝ × C(PositiveTime,Pair) => W q.1 q.2) ((volume.restrict (Ioc 0 T)).prod Q) ∧
          Integrable (fun p => ∫ t in Ioc 0 T, W t p) Q ∧
          (∫ p, (∫ t in Ioc 0 T, W t p) ∂Q) ≤
            (L : ℝ)*(C : ℝ) * ∫ t in Ioc 0 T,
              brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a c x₀) t := by
  let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) d g rate x₀
  let read : C(Pair,Fin (n+1) → ℝ) := ⟨Prod.snd,continuous_snd⟩
  let obs := observationIn z₀ (id : Pair → Pair)
  let Z (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := down (obs (p t))
  have hObs : Measurable obs := measurable_observationIn hS z₀ measurable_id
  have hZ (t : ℝ≥0) : Measurable (Z t) :=
    (hDown.comp hObs).comp (ContinuousMap.measurable_eval t)
  let η := fellerDoobEigenvalue rate
  let T (t : ℝ≥0) : Kernel Y Y := actualFellerKMDoobKernel F R hNull hc hk t (η t) h
  have hElapsed := entranceShiftTransitions_eq_of_elapsed_family V T hV
  have hDelay (s : PositiveTime) : HasMarkovFiniteDimensionalLaws
      (Q.map (PositiveTimePathLaw.restrict s)) Z (ν s.val) V := by
    have hSource := hFDD s.val s.property
    rw [hElapsed] at hSource
    have hComm (t : ℝ≥0) (p : C(PositiveTime,Pair)) :
        Z t (PositiveTimePathLaw.restrict s p) = down (observe obs z₀ (s.val+t) p) := by
      rw [observe_pos obs z₀ (⟨s.val+t,s.property.trans_le
        (show s.val ≤ s.val+t from le_self_add)⟩ : PositiveTime) p]
      rfl
    have hM (t : ℝ≥0) : Measurable (fun p => down (observe obs z₀ (s.val+t) p)) :=
      hDown.comp (measurable_observe obs hObs z₀ (s.val+t))
    exact hSource.map_base (PositiveTimePathLaw.restrict s) (PositiveTimePathLaw.measurable_restrict s)
      hM hZ hComm
  have hRead (s : PositiveTime) (t : ℝ≥0) :
      (fun p => (Z t p).val) =ᵐ[Q.map (PositiveTimePathLaw.restrict s)] fun p => read (p t) := by
    have hMeas : MeasurableSet {p : C(ℝ≥0,Pair) | (Z t p).val = read (p t)} :=
      measurableSet_eq_fun (measurable_subtype_coe.comp (hZ t))
        (read.continuous.measurable.comp (ContinuousMap.measurable_eval t))
    apply (ae_map_iff (PositiveTimePathLaw.measurable_restrict s).aemeasurable hMeas).mpr
    filter_upwards [hLive] with p hp
    let r : PositiveTime := ⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩
    change (down (obs (p r))).val = (p r).2
    rw [hDownVal]
    exact congrArg Prod.snd (observationIn_coe_of_mem z₀ id (p r) (hp r))
  have hEq : (fun y : Y => ENNReal.ofReal (evaluationDeterminant g y.val)) = h := funext hDet
  have hgPos (y : Y) : 0 < evaluationDeterminant g y.val :=
    ENNReal.ofReal_pos.mp ((hDet y).symm ▸ hPos y)
  have hgMeas : Measurable (fun y : Y => evaluationDeterminant g y.val) := by
    have hEval : (fun y : Y => evaluationDeterminant g y.val) = ENNReal.toReal ∘ h := by
      funext y
      simp only [Function.comp_apply,← hDet y,ENNReal.toReal_ofReal (hgPos y).le]
    rw [hEval]
    exact ENNReal.measurable_toReal.comp hh
  have hgEig (t : ℝ≥0) (y : Y) :
      (∫⁻ z, ENNReal.ofReal (evaluationDeterminant g z.val) ∂K t y) =
        η t * ENNReal.ofReal (evaluationDeterminant g y.val) := by
    change (∫⁻ z, (fun z : Y => ENNReal.ofReal (evaluationDeterminant g z.val)) z ∂K t y) =
      η t * (fun z : Y => ENNReal.ofReal (evaluationDeterminant g z.val)) y
    rw [hEq]
    exact hEigen t y
  exact lifetimeDoob_observed_punctured_chart_inverseGap_timeIntegral_bound F R hNull hc hk
    hb hd hx₀ g rate hg hW hJet hgMeas hgPos hgEig Q read V
    (fun s t => by rw [hEq]; exact hV s t) (fun _ t => Z t) hRead hDelay

end InterlacingDiffusions.Stochastic.ScalarStartLaw
