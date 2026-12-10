module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSourceDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorRankSupport
public import InterlacingDiffusions.Stochastic.CanonicalGreaterYInteriorCoupling

/-! The source upper and lower Markov laws and posterior from the
actual normalized-link joint finite-dimensional laws. This readout
only requires evidence at deterministic observations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000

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

local notation "V" => ReflectedPathValues (Fin (m+1)) (Fin (m+2))
local notation "Path" => C(ℝ≥0,V)

include hNull hcross hjoint hInd in
/-- The actual normalized joint law gives both Markov marginals and
the conditional lower law given the full upper history. -/
theorem greaterYTwoRegular_source_markovReadout
    (R : ScalarDiffusionRegularOn a b I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kᵞ t y = η rate t * h y)
    (x₀ : Upper) (z₀ : Pair) (ν : Measure Path) [IsProbabilityMeasure ν]
    (M : MarkovTransitionFamily Pair)
    (hM : ∀ s t, M.kernel s t = Qh rate h (t-s))
    (hFDD : HasMarkovFiniteDimensionalLaws ν
      (fun t f => observationIn z₀ (fun z : V => z.1) (f t)) (Λh h x₀) M)
    (hPair : ∀ t : ℝ≥0, ∀ᵐ f ∂ν,
      (observationIn z₀ (fun z : V => z.1) (f t)).val = (f t).1) :
    HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) := by
  obtain ⟨_,hY,hX,hΛ,hInter,hProject,hFibre⟩ := greaterYTwoRegular_source_doobSemigroups
    B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb rate h hh hPos hNormalizer hEigen
  let _ : IsMarkovKernel (Λh h) := hΛ
  let raw (t : ℝ≥0) (f : Path) := (f t).1
  let Z (t : ℝ≥0) (f : Path) := observationIn z₀ (fun z : V => z.1) (f t)
  have hS : MeasurableSet Pair := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing (m+1))
    isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hZ (t : ℝ≥0) : StronglyMeasurable (Z t) :=
    ((measurable_observationIn hS z₀ measurable_fst).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hCh : MeasurableSet (Upper : Set (Fin (m+1) → ℝ)) :=
    (isOpen_interiorStrictChamber isOpen_Ioo (m+1)).measurableSet
  have hEvent : MeasurableSet {z : Pair | z.val.1 ∈ (Upper : Set (Fin (m+1) → ℝ))} :=
    (measurable_fst.comp measurable_subtype_coe) hCh
  have hInterior (t : ℝ≥0) : ∀ᵐ f ∂ν, (Z t f).val.1 ∈ (Upper : Set (Fin (m+1) → ℝ)) := by
    rw [← ae_map_iff (hZ t).measurable.aemeasurable hEvent]
    rcases eq_zero_or_pos t with rfl | ht
    · rw [hFDD.initial]
      exact (hFibre x₀).mono fun z hz => hz ▸ x₀.property
    have hLaw : ν.map (Z t) = (Λh h x₀).bind (Qh rate h t) := by
      have hObs := hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
      simpa [Z,markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,
        observedChain,hM] using hObs
    rw [hLaw,ae_iff]
    change ((Λh h x₀).bind (Qh rate h t)) {z : Pair | z.val.1 ∈ (Upper : Set (Fin (m+1) → ℝ))}ᶜ = 0
    rw [Measure.bind_apply hEvent.compl (Qh rate h t).aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z =>
      ae_iff.mp (S.scalar.actualGreaterYTwoRegularInteriorJointDoob_ae_upperStrict
        hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
        ht rate h hh z))
  let U := OneWallRegularTwoLevelStage.elapsedTransitionFamily (KXh rate h) hX
  let D := OneWallRegularTwoLevelStage.elapsedTransitionFamily (KYh rate h) hY
  have hInter' (s t : ℝ≥0) (_ : s ≤ t) : Λh h ∘ₖ U.kernel s t = M.kernel s t ∘ₖ Λh h := by
    rw [hM]
    exact hInter (t-s)
  have hProject' (s t : ℝ≥0) (_ : s ≤ t) : Π ∘ₖ M.kernel s t = D.kernel s t ∘ₖ Π := by
    rw [hM]
    exact hProject (t-s)
  let φ : Pair → Upper := physicalUpperProjection x₀
  have hSupport (x : Upper) : ∀ᵐ z ∂Λh h x, φ z = x := by
    filter_upwards [hFibre x] with z hz
    exact Subtype.ext ((physicalUpperProjection_eq_of_mem x₀ z (hz ▸ x.property)).trans hz)
  obtain ⟨hPairY,hFixedX,hInitX,hInitY,⟨hYₘ,hMarkovY⟩,hMarkovX,hPost⟩ :=
    greaterYInteriorCoupling_readout ν isOpen_Ioo x₀ (Λh h) hSupport M U D hInter' hProject'
      raw (fun t => measurable_fst.comp (ContinuousMap.measurable_eval t)) Z hZ hFDD hPair hInterior
  have hφ : Measurable φ := measurable_physicalUpperProjection isOpen_Ioo x₀
  have hObs (t : ℝ≥0) : StronglyMeasurable (φ ∘ Z t) :=
    (hφ.comp (hZ t).measurable).stronglyMeasurable
  have hFDD' : HasMarkovFiniteDimensionalLaws ν Z (Λh h ∘ₘ Measure.dirac x₀) M := by
    rw [Measure.dirac_bind (Λh h).measurable]
    exact hFDD
  obtain ⟨hInitTyped,hMarkovTyped⟩ := markovFunctions_process ν (Measure.dirac x₀) U M (Λh h) φ
    hφ hSupport hInter' Z (fun t => (hZ t).measurable) hObs hFDD'
  have hLiteral (t : ℝ≥0) : ∀ᵐ f ∂ν, (φ (Z t f)).val = (f t).1.1 := by
    filter_upwards [hPair t,hInterior t] with f hp hi
    exact (physicalUpperProjection_eq_of_mem x₀ (Z t f) hi).trans (congrArg Prod.fst hp)
  exact ⟨hPairY,hFixedX,hInitX,hInitY,⟨M,hM,hFDD⟩,
    ⟨D,hYₘ,fun _ _ => rfl,hMarkovY⟩,
    ⟨U,hObs,fun _ _ => rfl,hInitTyped,hMarkovTyped,hLiteral⟩,hMarkovX,hPost⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
