module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightContinuousFromBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightNormalizedProductBasis

/-! The continuous normalized random-fibre coupling for a regular
absorbing right endpoint and a natural or exit opposite endpoint. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon OneWallRegularTwoLevelStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (Dpr : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val) (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Pair" => GreaterYInitialLive I (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing (n+1)
local notation "Γ" => physicalWeightedFibreKernel R.isOpen hw (actualPhysicalDualSpeed I a b c k)
local notation "Π" => liveYProjectionKernel weak I I
local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "Λh" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "Qi" => actualGreaterYOneRegularRightInteriorPairKernel (n := n+1)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Qc" => actualGreaterYOneRegularRightPairKernel (n := n+1)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "KY" => actualGreaterYOneRegularRightInteriorLowerKernel (n := n+1)
  Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "KX" => actualFellerKMKernel (n := n+1) X R hNull hc hk
local notation "η" => fellerDoobEigenvalue

local notation "Qh" => actualGreaterYOneRegularRightInteriorJointDoob (n := n)
  X Y G R R' Dpr D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
local notation "KYh" => actualGreaterYOneRegularRightInteriorLowerDoob (n := n)
  Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
local notation "KXh" => fun rate h t => actualFellerKMDoobKernel X R hNull hc hk t (η rate t) (H h)

local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+2))
local notation "Path" => C(ℝ≥0,V)

variable {Ωp : Type*} {mΩp : MeasurableSpace Ωp} (Pp : Measure Ωp) [IsProbabilityMeasure Pp]
  (D : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ωp → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) Pp) (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) Pp)

local notation "Phys" => greaterYOneRegularRightPairState (n+1) I wall
local notation "w" => InterlacingWallIndices.greaterY (n+1)

include Dpr hd q₀ huv hEnd hD hDm hDi in
/-- The continuous reflected coupling from the normalized source fibre. It retains the two original upper pushes and independent upper
Brownian drivers. The position laws and posterior use the original
interior eigenfunction, with the full normalizing fibre integral. -/
theorem actualGreaterYOneRegularRightContinuousCoupling_onDrivers
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x₀ : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν a b I w false wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) := by
  apply actualGreaterYOneRegularRightContinuousCoupling_of_reference X Y G R R' Dpr D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hEnd Pp D hD hDm hDi Lb hb x₀ rate h hh hPos hNormalizer hEigen
  exact exists_greaterYOneRegularRightNormalizedProductBasis (n := n) X Y G R R' Dpr D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hEnd Pp D hD hDm hDi Lb hb x₀ h hh (hNormalizer x₀)

include Dpr hd q₀ huv hEnd in
/-- The right-wall coupling with its independent Brownian drivers
constructed on the common canonical product basis. -/
theorem actualGreaterYOneRegularRightContinuousCoupling
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x₀ : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν a b I w false wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) := by
  let ι := Fin (n+1) ⊕ Fin (n+2)
  let P' := constructedBrownianDriverMeasure ι
  let B' := constructedBrownianDriver ι
  let : IsProbabilityMeasure P' := constructedBrownianDriverMeasure_probability ι
  obtain ⟨hB',hBa',_,_,_,_⟩ := constructedBrownianDrivers_contract ι
  have hBm (i : ι) (t : ℝ≥0) := ((hBa' i t).mono ((constructedBrownianDriverFiltration ι).le t)).measurable
  exact actualGreaterYOneRegularRightContinuousCoupling_onDrivers X Y G R R' Dpr D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hEnd P' B' hB' hBm
    (constructedBrownianDrivers_iIndepFun_paths ι) Lb hb x₀ rate h hh hPos hNormalizer hEigen

end InterlacingDiffusions.Stochastic.ScalarStartLaw
