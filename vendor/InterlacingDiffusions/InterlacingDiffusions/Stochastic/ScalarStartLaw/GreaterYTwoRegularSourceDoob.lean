module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSourceKernelAlgebra
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorDoobHorizons
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport

/-! The original lower eigenfunction produces the genuine Doob kernels
and the fixed-start finite-horizon laws of the physical greater-Y SDER.
All unweighted identities come from the original source construction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open GreaterYRegularCompactStage ScalarTwoRegularSiegmundFamily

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
local notation "Z" => pairObservation S.stages
local notation "τ" => S.lower.collisionTime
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

include hNull hcross hjoint hInd in
/-- The three actual Markov semigroups, projection, and normalized
intertwining for the paper's interior eigenfunction and full fibre
normalizer. The normalized link stays on the actual upper fibre. -/
theorem greaterYTwoRegular_source_doobSemigroups
    (R : ScalarDiffusionRegularOn a b I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kᵞ t y = η rate t * h y) :
    (Qh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Qh rate h t)) ∧
      ∀ s t, Qh rate h (s+t) = Qh rate h t ∘ₖ Qh rate h s) ∧
    (KYh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KYh rate h t)) ∧
      ∀ s t, KYh rate h (s+t) = KYh rate h t ∘ₖ KYh rate h s) ∧
    (KXh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KXh rate h t)) ∧
      ∀ s t, KXh rate h (s+t) = KXh rate h t ∘ₖ KXh rate h s) ∧
    IsMarkovKernel (Λh h) ∧
    (∀ t, Λh h ∘ₖ KXh rate h t = Qh rate h t ∘ₖ Λh h) ∧
    (∀ t, Π ∘ₖ Qh rate h t = KYh rate h t ∘ₖ Π) ∧
    ∀ x : Upper, ∀ᵐ z ∂Λh h x, z.val.1 = x.val := by
  obtain ⟨hAdd,hProj,hWeighted⟩ := greaterYTwoRegular_source_physicalKernelAlgebra
    B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb
  obtain ⟨hQ,hY,hX,hΛ,hI⟩ := S.scalar.actualGreaterYTwoRegularInterior_doobSemigroups_of_closed_identities
    hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
    rate h hh hPos hNormalizer hEigen hAdd hProj hWeighted
  refine ⟨hQ,hY,hX,hΛ,hI,?_,?_⟩
  · intro t
    let _ := S.scalar.actualGreaterYTwoRegularInteriorPairKernel_isSFinite (n := m+1)
      hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos t
    let _ := S.scalar.actualGreaterYTwoRegularInteriorLowerKernel_isFinite (n := m+1)
      hlu hNull Ld S.reflectedLipschitz S.reflectedRegular t
    have hp := S.scalar.actualGreaterYTwoRegularInterior_projection_of_closed
      hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos hProj t
    exact (projected_hTransform measurable_liveYProjection (Q t) (Kᵞ t)
      hp hh hPos (fellerDoobEigenvalue_pos_finite rate t) (hEigen t)).2.2
  · intro x
    exact ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_Ioo (isClosed_greaterYInterlacing (m+1))
      (measurable_reverseAbsorbedPhysicalDualSpeed S.swapped) (reverseAbsorbedPhysicalDualSpeed_ne_top S.swapped)
      (hh.comp measurable_liveYProjection) x

include hNull hcross hjoint hInd in
/-- The actual fixed-start original-coefficient SDER under its interior
lower eigenfunction, on coherent deterministic finite horizons. -/
theorem greaterYTwoRegular_source_fixedStartDoob_finiteHorizons
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hStart : (x,y) ∈ Pair)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kᵞ t y = fellerDoobEigenvalue rate t * h y) :
    let z₀ : Pair := ⟨(x,y),hStart⟩
    let e := fellerDoobEigenvalue rate
    let μ (T : ℝ≥0) := nnrealKilledDoobMeasure P z₀ Z τ (h ∘ liveYProjection) e T
    (∀ T, IsProbabilityMeasure (μ T)) ∧
    (∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A → μ t A = μ s A) ∧
    (∀ T : ℝ≥0, (∀ᵐ ω ∂μ T, (T : WithTop ℝ≥0) < τ ω) ∧
      ∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂μ T, (liveCarrierPath z₀ Z t ω).val = Z t ω) ∧
    (∀ T, ∃ M : MarkovTransitionFamily Pair,
      (∀ s t, M.kernel s t = Qh rate h (min t T-min s T)) ∧
      HasMarkovFiniteDimensionalLaws (μ T) (fun t => liveCarrierPath z₀ Z (min t T : ℝ≥0))
        (Measure.dirac z₀) M) ∧
    (∀ T,
      let Yobs := lowerClockObservation (liveYProjection z₀) S.lower.path τ T
      let weight (q : Bool × Lower) := if q.1 = true then ((e T)⁻¹/h (liveYProjection z₀))*h q.2 else 0
      μ T = P.withDensity (weight ∘ Yobs)) := by
  have hProj := (greaterYTwoRegular_source_physicalKernelAlgebra
    B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb).2.1
  exact greaterYTwoRegular_interior_fixedStartDoob_finiteHorizons_of_projection
    B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb hStart rate h hh hPosFin hEigen
    (S.scalar.actualGreaterYTwoRegularInterior_projection_of_closed
      hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos hProj)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
