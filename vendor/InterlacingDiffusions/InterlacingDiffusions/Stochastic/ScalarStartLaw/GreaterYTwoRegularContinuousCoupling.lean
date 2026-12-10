module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularProductBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularContinuousFromBasis

/-! The normalized random-fibre continuous coupling for two regular
absorbing primal endpoints. The lower row may physically reflect at
both endpoints and has its interior Doob law at deterministic times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2700000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ScalarTwoRegularSiegmundFamily ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ}
local notation "Idx" => Fin (m+1) ⊕ Fin (m+2)

variable (B : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {l u : ℝ} {hlu : l < u}
  {Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l}
  {Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u}
  {Ld : ℝ≥0} {x : Fin (m+1) → ℝ} {y : Fin (m+2) → ℝ}
  (S : GreaterYTwoRegularSourceSetup (P := P)
    (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
    (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) hlu Dₗ Dᵤ Ld x y)

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)

local notation "I" => Ioo l u
local notation "weak" => {z : (Fin (m+1) → ℝ) × (Fin (m+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (m+1)
local notation "Lower" => interiorStrictChamber I (m+2)
local notation "Q" => S.scalar.actualGreaterYTwoRegularInteriorPairKernel (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "Kᵞ" => S.scalar.actualGreaterYTwoRegularInteriorLowerKernel (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "Π" => liveYProjectionKernel weak I I
local notation "Qh" => S.scalar.actualGreaterYTwoRegularInteriorJointDoob (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "KYh" => S.scalar.actualGreaterYTwoRegularInteriorLowerDoob (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "KXh" => actualGreaterYTwoRegularInteriorUpperDoob (E := S.swapped) (n := m+1)
  hNull S.lifetime S.anchor_mem S.normalization_pos
local notation "Λh" => actualGreaterYTwoRegularInteriorNormalizedLink (E := S.swapped) (n := m+1)
local notation "H" => actualGreaterYTwoRegularInteriorNormalizer (n := m+1) S.swapped
local notation "η" => fellerDoobEigenvalue

variable {Ωp : Type*} {mΩp : MeasurableSpace Ωp} (Pp : Measure Ωp) [IsProbabilityMeasure Pp]
  (D : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ωp → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) Pp) (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) Pp)

local notation "V" => ReflectedPathValues (Fin (m+1)) (Fin (m+2))
local notation "Path" => C(ℝ≥0,V)
local notation "Phys" => twoRegularGreaterYBlockLiveSet l u (m+1)
local notation "w" => InterlacingWallIndices.greaterY (m+1)

include hNull hcross hjoint hInd hD hDm hDi in
/-- An actual continuous reflected coupling from the normalized source
fibre. It retains the two original upper pushes and independent upper
Brownian drivers. The position laws and posterior use the original
interior eigenfunction, with the full normalizing fibre integral. -/
theorem actualGreaterYTwoRegularContinuousCoupling
    (R : ScalarDiffusionRegularOn a b I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x₀ : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kᵞ t y = η rate t * h y) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) := by
  apply actualGreaterYTwoRegularContinuousCoupling_of_reference B hB ℱ hBa hind S
    hNull hcross hjoint hInd Pp D hD hDm hDi R Lb hb x₀ rate h hh hPos hNormalizer hEigen
  let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
  let speedFin := reverseAbsorbedPhysicalDualSpeed_ne_top S.swapped
  let μ := StrictGreaterYInitialFibre.measure (x := x₀) isOpen_Ioo speedFin hf
  let _ : IsProbabilityMeasure μ :=
    (greaterYTwoRegularStrictFibre_product_start S.swapped Pp h hh x₀ (hNormalizer x₀)).1
  exact exists_greaterYTwoRegularProductCouplingBasis B hB ℱ hBa hind S hNull hcross hjoint hInd
    Pp D hD hDm hDi x₀ μ R Lb hb

end InterlacingDiffusions.Stochastic.ScalarStartLaw
