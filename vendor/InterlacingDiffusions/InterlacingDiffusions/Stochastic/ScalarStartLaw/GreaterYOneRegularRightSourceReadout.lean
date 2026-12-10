module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightNormalizedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYInitialFibreProduct
public import InterlacingDiffusions.Stochastic.CanonicalGreaterYInteriorCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobContinuousCoupling

/-! The actual upper history and autonomous lower readouts for the
normalized one-right-wall model. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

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
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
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
  X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
local notation "KYh" => actualGreaterYOneRegularRightInteriorLowerDoob (n := n)
  Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
local notation "KXh" => fun rate h t => actualFellerKMDoobKernel X R hNull hc hk t (η rate t) (H h)

local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+2))
local notation "Path" => C(ℝ≥0,V)

include D hd q₀ huv hEnd in
/-- Positive deterministic times of the transformed joint kernel have
strict interior upper coordinates. -/
theorem actualGreaterYOneRegularRightInteriorJointDoob_ae_upperStrict
    {t : ℝ≥0} (ht : 0 < t) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h) (z : Pair) :
    ∀ᵐ w ∂Qh rate h t z, w.val.1 ∈ Upper := by
  let _ := actualGreaterYOneRegularRightInteriorPairKernel_isFinite (n := n+1)
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  let iP := greaterYOneRegularRightInteriorPairInclusion (n := n+1) (I := I) (wall := wall)
  let pack := greaterYOneRegularRightPackLive (n := n+1) (I := I) (wall := wall)
  let K := actualGreaterYOneRegularRightAmbientBlockKernel (n := n+1)
    X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
  let ranks := greaterYFlowRankEquiv (n+1)
  let O := rankedInteriorTerminal ranks I
  have hmP := (measurableEmbedding_greaterYOneRegularRightInteriorPairInclusion
    (n := n+1) (wall := wall) R.isOpen).measurable
  have hmPack := (measurableEmbedding_greaterYOneRegularRightPackLive
    (n := n+1) (wall := wall) R.isOpen.measurableSet).measurable
  have hMap : Measure.map (pack ∘ iP) (Qi t z) = K t (pack (iP z)) := by
    rw [← Measure.map_map hmPack hmP,
      map_actualGreaterYOneRegularRightInteriorPairKernel X Y G R R' D D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv hEnd,
      map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv hEnd]
  have hO : ∀ᵐ w ∂K t (pack (iP z)), w ∈ O := by
    rw [ae_iff]
    exact actualGreaterYOneRegularRightAmbientBlockKernel_apply_terminalCompl X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht (pack (iP z))
  rw [← hMap] at hO
  have hS := (isOpen_rankedInteriorTerminal ranks R.isOpen).measurableSet
  have hA : ∀ᵐ w ∂Qi t z, pack (iP w) ∈ O := (ae_map_iff (hmPack.comp hmP).aemeasurable hS).mp hO
  have hW : Measurable (h ∘ (liveYProjection : Pair → Lower)) := hh.comp measurable_liveYProjection
  have hAC : Qh rate h t z ≪ Qi t z := by
    unfold actualGreaterYOneRegularRightInteriorJointDoob hTransform weightedKernel
    rw [Kernel.withDensity_apply _ (measurable_weight hW hW _)]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hAC.ae_le hA] with w hTerm
  refine ⟨?_,w.property.2.2.1⟩
  intro i j hij
  have hRank : ranks.symm (.inl i) < ranks.symm (.inl j) := by
    change ((unequalFlowRankEquiv (n+1)).symm (.inr i)).val <
      ((unequalFlowRankEquiv (n+1)).symm (.inr j)).val
    simp only [unequalFlowRankEquiv_symm_val,unequalFlowRank]
    omega
  have hp := hTerm.1 hRank
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,pack,iP,greaterYOneRegularRightPackLive,
    greaterYOneRegularRightInteriorPairInclusion,Sum.elim_inl] using hp

include hc in
/-- The normalized full fibre starts from the prescribed upper row. -/
theorem actualGreaterYOneRegularRightNormalizedLink_initial_upper
    (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (x : Upper) (hPos : 0 < H h x ∧ H h x < ∞) :
    ∀ᵐ z ∂Λh h x, z.val.1 = x.val := by
  let P₀ : Measure ℝ := Measure.dirac 0
  have h := (greaterYStrictFibre_product_start (n := n) P₀ R hc h hh x hPos).2
  rw [← h.map_eq]
  apply (ae_map_iff h.aemeasurable _).mpr
  · exact Eventually.of_forall fun w => w.1.upper_eq
  · exact (measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton _)

include D hd q₀ huv hEnd in
/-- The actual normalized joint law gives both Markov marginals and
the conditional lower law given the full upper history. -/
theorem greaterYOneRegularRight_source_markovReadout
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y)
    (x₀ : Upper) (z₀ : Pair) (ν : Measure Path) [IsProbabilityMeasure ν]
    (M : MarkovTransitionFamily Pair)
    (hM : ∀ s t, M.kernel s t = Qh rate h (t-s))
    (hFDD : HasMarkovFiniteDimensionalLaws ν
      (fun t f => observationIn z₀ (fun z : V => z.1) (f t)) (Λh h x₀) M)
    (hPair : ∀ t : ℝ≥0, ∀ᵐ f ∂ν,
      (observationIn z₀ (fun z : V => z.1) (f t)).val = (f t).1) :
    HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) := by
  obtain ⟨_,hY,hX,hΛ,hInter⟩ := actualGreaterYOneRegularRightInteriorDoobSemigroups X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd Lb hb rate h hh hPos hNormalizer hEigen
  have hProject (t : ℝ≥0) := (actualGreaterYOneRegularRightInteriorDoob_project_y X Y G R R' D D'
    hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd rate h hh hPos hEigen t).2.2
  have hFibre (x : Upper) := actualGreaterYOneRegularRightNormalizedLink_initial_upper (k := k) R hc
    h hh x (hNormalizer x)
  let _ : IsMarkovKernel (Λh h) := hΛ
  let raw (t : ℝ≥0) (f : Path) := (f t).1
  let Z (t : ℝ≥0) (f : Path) := observationIn z₀ (fun z : V => z.1) (f t)
  have hS : MeasurableSet (interlacingLiveSet weak I I) := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hZ (t : ℝ≥0) : StronglyMeasurable (Z t) :=
    ((measurable_observationIn hS z₀ measurable_fst).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hCh : MeasurableSet (Upper : Set (Fin (n+1) → ℝ)) :=
    (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hEvent : MeasurableSet {z : Pair | z.val.1 ∈ (Upper : Set (Fin (n+1) → ℝ))} :=
    (measurable_fst.comp measurable_subtype_coe) hCh
  have hInterior (t : ℝ≥0) : ∀ᵐ f ∂ν, (Z t f).val.1 ∈ (Upper : Set (Fin (n+1) → ℝ)) := by
    rw [← ae_map_iff (hZ t).measurable.aemeasurable hEvent]
    rcases eq_zero_or_pos t with rfl | ht
    · rw [hFDD.initial]
      exact (hFibre x₀).mono fun z hz => hz ▸ x₀.property
    have hLaw : ν.map (Z t) = (Λh h x₀).bind (Qh rate h t) := by
      have hObs := hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
      simpa [Z,markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,
        observedChain,hM] using hObs
    rw [hLaw,ae_iff]
    change ((Λh h x₀).bind (Qh rate h t)) {z : Pair | z.val.1 ∈ (Upper : Set (Fin (n+1) → ℝ))}ᶜ = 0
    rw [Measure.bind_apply hEvent.compl (Qh rate h t).aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z =>
      ae_iff.mp (actualGreaterYOneRegularRightInteriorJointDoob_ae_upperStrict X Y G R R' D D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv hEnd ht rate h hh z))
  let U := OneWallRegularTwoLevelStage.elapsedTransitionFamily (KXh rate h) hX
  let VY := OneWallRegularTwoLevelStage.elapsedTransitionFamily (KYh rate h) hY
  have hInter' (s t : ℝ≥0) (_ : s ≤ t) : Λh h ∘ₖ U.kernel s t = M.kernel s t ∘ₖ Λh h := by
    rw [hM]
    exact hInter (t-s)
  have hProject' (s t : ℝ≥0) (_ : s ≤ t) : Π ∘ₖ M.kernel s t = VY.kernel s t ∘ₖ Π := by
    rw [hM]
    exact hProject (t-s)
  let φ : Pair → Upper := physicalUpperProjection x₀
  have hSupport (x : Upper) : ∀ᵐ z ∂Λh h x, φ z = x := by
    filter_upwards [hFibre x] with z hz
    exact Subtype.ext ((physicalUpperProjection_eq_of_mem x₀ z (hz ▸ x.property)).trans hz)
  obtain ⟨hPairY,hFixedX,hInitX,hInitY,⟨hYₘ,hMarkovY⟩,hMarkovX,hPost⟩ :=
    greaterYInteriorCoupling_readout ν R.isOpen x₀ (Λh h) hSupport M U VY hInter' hProject'
      raw (fun t => measurable_fst.comp (ContinuousMap.measurable_eval t)) Z hZ hFDD hPair hInterior
  have hφ : Measurable φ := measurable_physicalUpperProjection R.isOpen x₀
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
    ⟨VY,hYₘ,fun _ _ => rfl,hMarkovY⟩,
    ⟨U,hObs,fun _ _ => rfl,hInitTyped,hMarkovTyped,hLiteral⟩,hMarkovX,hPost⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
