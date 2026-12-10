module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSuppliedCanonicalComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSuppliedInteriorReadout
public import InterlacingDiffusions.Stochastic.ConstructedBrownianDrivers

/-! The supplied transformed greater-Y pair at two regular absorbing
endpoints has the canonical source Doob law and the physical posterior. -/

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
open ScalarTwoRegularSiegmundFamily ContinuousPathHorizon TwoRegularJointStage OneWallRegularTwoLevelStage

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
local notation "Kᵞ" => S.scalar.actualGreaterYTwoRegularInteriorLowerKernel (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "Qh" => S.scalar.actualGreaterYTwoRegularInteriorJointDoob (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "KYh" => S.scalar.actualGreaterYTwoRegularInteriorLowerDoob (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "KXh" => actualGreaterYTwoRegularInteriorUpperDoob (E := S.swapped) (n := m+1)
  hNull S.lifetime S.anchor_mem S.normalization_pos
local notation "Λh" => actualGreaterYTwoRegularInteriorNormalizedLink (E := S.swapped) (n := m+1)
local notation "H" => actualGreaterYTwoRegularInteriorNormalizer (n := m+1) S.swapped
local notation "η" => fellerDoobEigenvalue

local notation "V" => ReflectedPathValues (Fin (m+1)) (Fin (m+2))
local notation "Path" => C(ℝ≥0,V)
local notation "Phys" => twoRegularGreaterYBlockLiveSet l u (m+1)
local notation "w" => InterlacingWallIndices.greaterY (m+1)

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {A : Fin (m+1) → ℝ≥0 → Ξ → ℝ} {hA : ∀ i, IsBrownianReal (A i) Q}
  {ℱA : Filtration ℝ≥0 mΞ} {hAa : ∀ i, StronglyAdapted ℱA (A i)}
  {hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q}

include hNull hcross hjoint hInd in
/-- The actual supplied transformed pair has the normalized source
law. Its lower coordinates may visit either reflecting endpoint. The
upper conditional transition and lower posterior use the full supplied
upper history. -/
theorem suppliedGreaterYTwoRegularDoob_markov
    (R : ScalarDiffusionRegularOn a b I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x₀ : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kᵞ t y = η rate t * h y)
    (U : SuppliedTwoRegularFullyRankedTransformedSystem Q A hA ℱA hAa hindA a b l u w x₀.val)
    (YS : ℝ≥0 → Ξ → Lower) (hYS : ∀ t, StronglyMeasurable (YS t))
    (hYSraw : ∀ t, (fun ω => (YS t ω).val) =ᵐ[Q] fun ω => (U.lower t ω).val)
    (M : MarkovTransitionFamily Lower)
    (hLower : HasNaturalMarkovProperty Q YS hYS M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = KYh rate h (t-s))
    (hLowerInit : Q.map (YS 0) = (Λh h x₀).map liveYProjection) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) ∧
      IdentDistrib (fun ω t => U.observation t ω) (fun (f : Path) t => (f t).1) Q ν ∧
      HasSuppliedGreaterYInteriorCouplingLaws (P := Q) (IX := Icc l u) (IY := Icc l u)
        x₀ z₀ (Λh h) (KXh rate h) (Qh rate h) U.observation U.observation_measurable YS := by
  let Pp := constructedBrownianDriverMeasure Idx
  let D := constructedBrownianDriver Idx
  let _ : IsProbabilityMeasure Pp := constructedBrownianDriverMeasure_probability Idx
  have hD := (constructedBrownianDrivers_contract Idx).1
  have hDm (i : Idx) (t : ℝ≥0) : Measurable (D i t) :=
    (((constructedBrownianDrivers_contract Idx).2.1 i t).mono
      ((constructedBrownianDriverFiltration Idx).le t)).measurable
  have hDi := constructedBrownianDrivers_iIndepFun_paths Idx
  obtain ⟨ν,hν,z₀,hSDER,_,hDrivers,hIndν,hPhysical,hLaws⟩ :=
    actualGreaterYTwoRegularContinuousCoupling B hB ℱ hBa hind S hNull hcross hjoint hInd
      Pp D hD hDm hDi R Lb hb x₀ rate h hh hPos hNormalizer hEigen
  let _ : IsProbabilityMeasure ν := hν
  obtain ⟨_,_,⟨_,hMkX,_⟩,hΛ,_,_,_⟩ :=
    greaterYTwoRegular_source_doobSemigroups B hB ℱ hBa hind S hNull hcross hjoint hInd
      R Lb hb rate h hh hPos hNormalizer hEigen
  let _ : IsMarkovKernel (Λh h) := hΛ
  let _ (t : ℝ≥0) : IsMarkovKernel (KXh rate h t) := hMkX t
  let Yν (t : ℝ≥0) (f : Path) : Lower := liveYProjection
    (observationIn z₀ (fun e : V => e.1) (f t))
  obtain ⟨Mν,hYν,hKYν,hLowerν⟩ := hLaws.lower_markov
  let speedFin := reverseAbsorbedPhysicalDualSpeed_ne_top S.swapped
  let μ := StrictGreaterYInitialFibre.measure (x := x₀) isOpen_Ioo speedFin (h ∘ liveYProjection)
  let _ : IsProbabilityMeasure μ := (greaterYTwoRegularStrictFibre_product_start
    S.swapped Pp h hh x₀ (hNormalizer x₀)).1
  let fallback : StrictGreaterYInitialFibre x₀ := Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ)
  have hPair : IdentDistrib (fun ω t => U.observation t ω) (fun (f : Path) t => (f t).1) Q ν :=
    suppliedTwoRegularGreaterY_pair_identDistrib_of_lowerMarkov R hlu Dₗ Dᵤ Lb hb
      x₀ fallback U ν hSDER (hPhysical.mono fun _ he t => (he t).1) hLaws.upper_initial
      YS hYS hYSraw Yν hYν hLaws.lower_observation (hLowerInit.trans hLaws.lower_initial.symm)
      M Mν (fun s t hst => (hKYν s t).trans (hLowerK s t hst).symm)
      hLower hLowerν hDrivers hIndν
  have hCarrier : ∀ᵐ ω ∂Q, ∀ t, U.observation t ω ∈ Phys := by
    filter_upwards [U.actual_geometry] with ω hω t
    obtain ⟨hY,hYI,hX,hL,hU⟩ := hω t
    exact ⟨InterlacingWallIndices.greaterY_weak_incidence_iff.mpr ⟨hL,hU⟩,hY,hX,hYI⟩
  refine ⟨ν,hν,z₀,hSDER,hLaws,hPair,?_⟩
  exact hasSuppliedGreaterYInteriorCouplingLaws_of_identDistrib isOpen_Ioo x₀ z₀
    (Λh h) (KXh rate h) (Qh rate h) (KYh rate h) U.observation U.observation_measurable
    hCarrier U.upper_continuous YS hYSraw ν hLaws (hPhysical.mono fun _ ho t => (ho t).2) hPair

end InterlacingDiffusions.Stochastic.ScalarStartLaw
