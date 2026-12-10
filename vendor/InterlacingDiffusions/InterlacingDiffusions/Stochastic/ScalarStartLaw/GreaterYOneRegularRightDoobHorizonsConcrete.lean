module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightDoobHorizons
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightInteriorKilledLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightNormalizedKernel

/-! Concrete fixed-start Doob horizon laws for the actual absorbing-right
source and its literal interior joint and lower determinant kernels. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {m : ℕ} (A : (Fin (m+1) ⊕ Fin ((m+1)+1)) → ℝ≥0 → Ξ → ℝ)
  (hA : ∀ i, IsBrownianReal (A i) Q) (ℱA : Filtration ℝ≥0 mΞ)
  (hAa : ∀ i, StronglyAdapted ℱA (A i))
  (hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q)
  {x : Fin (m+1) → ℝ} {y : Fin ((m+1)+1) → ℝ}
  (C : SourceConstruction A hA ℱA hAa hindA a b d I wall x y)
  (hSide : ∀ z ∈ I, z < wall)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => A i t ω-A i s ω) (fun ω => A j t ω-A j s ω) Q)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (A i t ω-A i s ω,A j t ω-A j s ω)) inferInstance) (ℱA s) Q)

variable (hNullA : ∀ N : Set Ξ, Q N=0 → MeasurableSet[ℱA 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => A (.inl i) t ω) (fun ω t => A (.inr j) t ω) Q)


local notation "weak" => {p : (Fin (m+1) → ℝ) × (Fin (m+2) → ℝ) | greaterYInterlaces p.1 p.2}
local notation "Pair" => interlacingLiveSet weak I I
local notation "Lower" => interiorStrictChamber I (m+2)
local notation "Z" => C.upper.doobPairObservation
local notation "τ" => C.lowerRow.collisionTime
local notation "Qi" => actualGreaterYOneRegularRightInteriorPairKernel (n := m+1)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "KY" => actualGreaterYOneRegularRightInteriorLowerKernel (n := m+1)
  Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Qh" => actualGreaterYOneRegularRightInteriorJointDoob (n := m)
  X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd

include D hd q₀ huv hEnd hSide hNullA hCross hJoint hInd in
/-- The actual determinant semigroup and actual eventwise source law
supply every fixed-start finite Doob horizon with no abstract kernel-law
premise. The lower eigenfunction retains the original interior domain. -/
theorem absorbingRight_source_fixedStartDoob_finiteHorizons
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) (hStart : (x,y) ∈ Pair)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = fellerDoobEigenvalue rate t * h y) :
    let z₀ : Pair := ⟨(x,y),hStart⟩
    let η := fellerDoobEigenvalue rate
    let μ (T : ℝ≥0) := nnrealKilledDoobMeasure Q z₀ Z τ (h ∘ liveYProjection) η T
    (∀ T, IsProbabilityMeasure (μ T)) ∧
    (∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱA s] A → μ t A = μ s A) ∧
    (∀ T : ℝ≥0, (∀ᵐ ω ∂μ T, (T : WithTop ℝ≥0) < τ ω) ∧
      ∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂μ T, (liveCarrierPath z₀ Z t ω).val = Z t ω) ∧
    (∀ T, ∃ M : MarkovTransitionFamily Pair,
      (∀ s t, M.kernel s t = Qh rate h (min t T-min s T)) ∧
      HasMarkovFiniteDimensionalLaws (μ T) (fun t => liveCarrierPath z₀ Z (min t T : ℝ≥0))
        (Measure.dirac z₀) M) ∧
    (∀ T,
      let Yobs := lowerClockObservation (liveYProjection z₀) C.lowerRow.path τ T
      let weight (q : Bool × Lower) := if q.1 = true then ((η T)⁻¹/h (liveYProjection z₀))*h q.2 else 0
      μ T = Q.withDensity (weight ∘ Yobs)) := by
  let _ (t : ℝ≥0) : IsFiniteKernel (Qi t) := actualGreaterYOneRegularRightInteriorPairKernel_isFinite
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  exact C.fixedStartDoob_finiteHorizons_of_projection R D R' D' hSide hInd hNullA Qi
    (actualGreaterYOneRegularRightInteriorPairKernel_zero X Y G R R' D' hNull hc hk L hbd hρ hNoise u v)
    (actualGreaterYOneRegularRightInteriorPairKernel_add X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd Lb hb)
    KY (actualGreaterYOneRegularRightInteriorPairKernel_project_y X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd) hStart
    (fun s t hst S hS => absorbingRightInteriorKilledLaw_eq_bind X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA C hSide hCross hJoint hNullA hInd
      hStart ⟨(x,y),hStart⟩ hst S hS) rate h hh hPosFin hEigen

end InterlacingDiffusions.Stochastic.ScalarStartLaw
