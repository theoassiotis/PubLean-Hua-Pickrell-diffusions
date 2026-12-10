module

public import InterlacingDiffusions.Stochastic.CanonicalPhysicalEdgePush
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointStateRestartKernel

/-! Uniform fixed-chart physical edge bounds on the actual joint Doob
restart rows, with the original upper Brownian drivers and no local
regularity assumption on the lower killed eigenfunction. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

local notation "S" => UnequalInitialLive I (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)

variable {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
  (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
  (hEigen : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y = fellerDoobEigenvalue rate t * h y)
local notation "M" =>
  actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen

include hyb in
/-- The stopped physical push at either outer coordinate has expectation
bounded by the fixed physical chart diameter and drift bound. The result
applies to any representative of the actual strict joint restart law. -/
theorem nonregularJointRestartRow_lintegral_stoppedEdgePush_le
    (z₀ : S) (z : NonregularUnequalStrictState I (n+1)) (ν : Measure C(ℝ≥0,V))
    (hRow : NonregularJointRestartRow a b z₀ z.val M ν)
    (T : ℝ≥0) (l u : ℝ) (hSeg : Icc l u ⊆ I)
    (D : ℝ≥0) (hD : ∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ))
    (hInit : 0 ≤ jointIntervalChartSensor l u z.val.val)
    (i : Fin (n+2)) (hWall : (InterlacingWallIndices.unequal (n+1)).lower i = none ∨
      (InterlacingWallIndices.unequal (n+1)).upper i = none) (lower : Bool) :
    (∫⁻ p, coincidenceStoppedPushPayoff (jointIntervalChartSensor l u) T lower i
      (canonicalReflectedPositionPushPaths p) ∂ν) ≤
        ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ)) := by
  obtain ⟨C,ν',F,hRow',hStart,_,_,hF,hFPath,hLaw,hHorizon,hB,hBa,hInd,⟨A⟩⟩ :=
    exists_actualNonregularUnequalJointStartFullLaw_withPrefixes F₀ G₀ R hNull hc hk
      rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen z₀ z
  rw [hRow.law_eq R hRow']
  let q := ⌈T⌉₊
  have hTq : T ≤ (q : ℝ≥0) := Nat.le_ceil _
  let _ := (hHorizon q).1
  let x : interiorStrictChamber I (n+2) := ⟨z.val.val.1,z.property.1,z.val.property.2.2.1⟩
  let y : StrictUnequalInitialFibre x := ⟨z.val.val.2,z.property.2⟩
  let μ := Measure.dirac y
  let D₀ := constructedBrownianDriverMeasure (Fin (n+2) ⊕ Fin (n+1))
  let _ : IsProbabilityMeasure D₀ := constructedBrownianDriverMeasure_probability _
  let _ : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let _ : IsProbabilityMeasure (μ.prod D₀).completion := completion_probability _
  have ht := (hHorizon q).2.1
  have hl := (hHorizon q).2.2
  have hp := Filter.Eventually.mono
    (Filter.Eventually.and (ht.absolutelyContinuous.ae_le hFPath) hl) fun _ hω =>
    hω.1 q hω.2
  have hFMeas := (hF q).mono (Filtration.le _ _) le_rfl
  exact A.lintegral_canonicalChartEdgePush_le_of_horizonLaw i hWall
    (ht.brownian i) (ht.coordinate_increment_indep i) ht.absolutelyContinuous
    (initialProductCompleteFiltration_null_initial _ _ _) ν' q (F q) hFMeas hp (hLaw q) hl T hTq
    R l u hSeg D hD (Filter.Eventually.mono (ht.absolutelyContinuous.ae_le hStart)
      fun ω hω => by rw [hω]; exact hInit) lower

end InterlacingDiffusions.Stochastic.ScalarStartLaw
