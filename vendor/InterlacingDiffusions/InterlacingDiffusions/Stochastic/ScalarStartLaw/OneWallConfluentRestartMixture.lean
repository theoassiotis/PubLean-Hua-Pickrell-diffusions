module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularJointStateFullKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Stochastic.CanonicalSDERMixture
public import InterlacingDiffusions.Stochastic.CanonicalBrownianVectorLaw
public import InterlacingDiffusions.Stochastic.CanonicalVectorNoiseMixture

/-! Full one-wall restart mixtures on the strict support of the actual
normalized fibre and of the positive-time entrance states. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw

variable {I : Set ℝ} {wall c k : ℝ} {a b : ℝ → ℝ} {n : ℕ} {isLower : Bool}

local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "w" => InterlacingWallIndices.unequal (n+1)

/-- The actual normalized fibre charges only strict interior joint starts. -/
theorem ae_oneWallUnequalNormalizedLink_strict {W : ScalarOneWallExhaustion I isLower wall}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hc : c ∈ I) (hk : 0 < k) (h : Y → ℝ≥0∞) (hh : Measurable h) (x : Xi) :
    ∀ᵐ z ∂Λ R.isOpen h x, z ∈ oneWallUnequalStrictStates I wall n := by
  rw [← map_oneWallInitialFibreMeasure (W := W) x R D hc hk h hh]
  have he := measurableEmbedding_regularStrictFibrePair (wall := wall) x R.ordConnected R.isOpen
  exact (ae_map_iff he.measurable.aemeasurable
      (measurableSet_oneWallUnequalStrictStates R.isOpen wall n)).mpr
        (ae_of_all _ fun y => ⟨x.property,y.property⟩)

/-- A probability mixture of full one-wall restart laws retains all the
canonical equations and the exact joint Markov laws of its initial state. -/
structure OneWallUnequalRestartMixture {I : Set ℝ} {wall : ℝ} {n : ℕ}
    (a b : ℝ → ℝ) (isLower : Bool)
    (z₀ : interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I)
    (M : MarkovTransitionFamily (interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I))
    (μ : Measure (interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I))
    (ν : Measure C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))) [IsProbabilityMeasure ν] : Prop where
  sder : HasCanonicalOneWallReflectedSDER ν a b I (InterlacingWallIndices.unequal (n+1)) isLower wall
  vectorIndependent : ∀ s t : ℝ≥0, s ≤ t → Indep
    (MeasurableSpace.comap (fun p : C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1))) =>
      (p t).2.2.2-(p s).2.2.2) inferInstance) (canonicalFiltration s) ν
  driversIndependent : iIndepFun (fun (i : Fin (n+2))
    (p : C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))) => (canonicalReflectedDriver i).comp p) ν
  lowerIndependent : IndepFun (fun p : C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1))) =>
    canonicalReflectedDriverVector.comp p) (fun p => canonicalReflectedLowerRow.comp p) ν
  physical : ∀ᵐ p ∂ν, ∀ t : ℝ≥0,
    (p t).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
  jointFDD : HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn z₀ id (p t).1) μ M
  noContact : ∀ t : ℝ≥0, 0 < t → ∀ (i : Fin (n+2)) (j : Fin (n+1)),
    ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j
  noWall : ∀ t : ℝ≥0, 0 < t → ∀ (i : Fin (n+2)), ∀ᵐ p ∂ν, (p t).1.1 i ≠ wall

/-- Use the exact rows almost surely for the initial law; the arbitrary
extension away from strict starts supplies only bona fide path solutions. -/
theorem oneWallUnequal_restartMixture_properties
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hLoc : IsLocallyClosed (insert wall I)) (z₀ : Live) (M : MarkovTransitionFamily Live)
    (J : Kernel Live Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ oneWallUnequalStrictStates I wall n, OneWallUnequalJointRestartRow a b isLower z₀ z M (J z))
    (hTotal : ∀ z, ∃ q : ↥(oneWallUnequalStrictStates I wall n),
      OneWallUnequalJointRestartRow a b isLower z₀ q.val M (J z))
    (μ : Measure Live) [IsProbabilityMeasure μ] (hStrict : ∀ᵐ z ∂μ, z ∈ oneWallUnequalStrictStates I wall n) :
    OneWallUnequalRestartMixture a b isLower z₀ M μ (J ∘ₘ μ) := by
  let ν := J ∘ₘ μ
  have hSDER (z : Live) : HasCanonicalOneWallReflectedSDER (J z) a b I w isLower wall :=
    (hTotal z).choose_spec.sder
  let B (p : Path) : C(ℝ≥0,Fin (n+2) → ℝ) := canonicalReflectedDriverVector.comp p
  have hB : Measurable B := canonicalReflectedDriverVector.continuous_postcomp.measurable
  let ρ := (J z₀).map B
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hInd (z : Live) : iIndepFun (fun i (p : Path) => (canonicalReflectedDriver i).comp p) (J z) :=
    (hTotal z).choose_spec.driversIndependent
  have hBrown (z : Live) (i : Fin (n+2)) :
      IsBrownianReal (fun (t : ℝ≥0) p => B p t i) (J z) := (hSDER z i).choose
  have hρ (z : Live) : (J z).map B = ρ := brownianVector_map_eq_of_coordinate_paths
    (J z) (J z₀) B B hB hB (hBrown z) (hBrown z₀) (hInd z) (hInd z₀)
  obtain ⟨hLawB,hVec,hLower⟩ := canonicalReflectedVectorNoise_mixture μ J ρ hρ
    (fun z => (hTotal z).choose_spec.vectorIndependent) (fun z => (hTotal z).choose_spec.lowerIndependent)
  have hDriver : iIndepFun (fun (i : Fin (n+2)) (p : Path) => (canonicalReflectedDriver i).comp p) ν := by
    let D (i : Fin (n+2)) := brownianVectorCoordinate i
    let F (p : Path) (i : Fin (n+2)) := (canonicalReflectedDriver i).comp p
    have hF (i : Fin (n+2)) : Measurable (fun p => F p i) :=
      (measurable_brownianVectorCoordinate i).comp hB
    have hEq {E : Type} [MeasurableSpace E]
        (f : C(ℝ≥0,Fin (n+2) → ℝ) → E) (hf : Measurable f) :
        ν.map (f ∘ B) = (J z₀).map (f ∘ B) := by
      rw [← Measure.map_map hf hB,← Measure.map_map hf hB,hLawB,hρ]
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hF i).aemeasurable)).mpr
    change ν.map F = Measure.pi (fun i => ν.map (fun p => F p i))
    have hAll : ν.map F = (J z₀).map F :=
      hEq (fun p i => D i p) (Measurable.of_eval measurable_brownianVectorCoordinate)
    have hEach (i : Fin (n+2)) : ν.map (fun p => F p i) = (J z₀).map (fun p => F p i) :=
      hEq (D i) (measurable_brownianVectorCoordinate i)
    rw [hAll,funext hEach]
    exact (hInd z₀).map_fun_eq_pi_map (fun i => (hF i).aemeasurable)
  have hCarrier : IsLocallyClosed (Live : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1)) hLoc R.isOpen.isLocallyClosed
  have hS : MeasurableSet (Live : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1)) hLoc R.isOpen.isLocallyClosed
  have hPosMap : Measurable (canonicalReflectedPositions (ι := Fin (n+2)) (κ := Fin (n+1))) :=
    measurable_canonicalReflectedPositions
  have hPhys : ∀ᵐ p ∂ν, ∀ t : ℝ≥0, (p t).1 ∈ Live :=
    Measure.ae_comp_of_ae_ae (hPosMap (measurableSet_continuousPath_all_time_mem hCarrier))
      (ae_of_all _ fun z => (hTotal z).choose_spec.physical)
  let Obs (t : ℝ≥0) (p : Path) := observationIn z₀ id (p t).1
  have hObs (t : ℝ≥0) : Measurable (Obs t) :=
    (measurable_observationIn hS z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hJoint := hasMarkovFiniteDimensionalLaws_initialMixture μ J Kernel.id Obs hObs M
    (hStrict.mono fun z hz => by simpa only [Kernel.id_apply] using (hRows z hz).jointFDD)
  refine ⟨hasCanonicalOneWallReflectedSDER_mixture R w D hLoc μ J hSDER, hVec, hDriver, hLower,
    hPhys, by simpa only [Measure.id_comp] using hJoint, ?_, ?_⟩
  · intro t ht i j
    have hXm : Measurable (fun p : Path => (p t).1.1 i) :=
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).fst.fst
    have hYm : Measurable (fun p : Path => (p t).1.2 j) :=
      (measurable_pi_apply j).comp (ContinuousMap.measurable_eval t).fst.snd
    exact Measure.ae_comp_of_ae_ae (measurableSet_eq_fun hXm hYm).compl
      (ae_of_all _ fun z => (hTotal z).choose_spec.noContact t ht i j)
  · intro t ht i
    have hXm : Measurable (fun p : Path => (p t).1.1 i) :=
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).fst.fst
    exact Measure.ae_comp_of_ae_ae (measurableSet_eq_fun hXm measurable_const).compl
      (ae_of_all _ fun z => (hTotal z).choose_spec.noWall t ht i)

/-- A full-law mixture has the same position law as any genuine position
restart with the same initial distribution and chronological transitions. -/
theorem oneWallUnequal_restartMixture_map_positions_eq
    (R : ScalarDiffusionRegularOn a b I) (hLoc : IsLocallyClosed (insert wall I))
    (z₀ : Live) (M : MarkovTransitionFamily Live) (μ : Measure Live)
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (hν : OneWallUnequalRestartMixture a b isLower z₀ M μ ν)
    (P : Measure C(ℝ≥0,Pair)) [IsProbabilityMeasure P]
    (hPhysical : ∀ᵐ f ∂P, ∀ t : ℝ≥0, f t ∈ Live)
    (hLaw : HasMarkovFiniteDimensionalLaws P (fun t f => observationIn z₀ id (f t)) μ M) :
    ν.map canonicalReflectedPositions = P := by
  let read : Path → C(ℝ≥0,Pair) := canonicalReflectedPositions
  have hRead : Measurable read := measurable_canonicalReflectedPositions
  let Q := ν.map read
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
  let Z (t : ℝ≥0) (f : C(ℝ≥0,Pair)) := observationIn z₀ id (f t)
  have hCarrier : IsLocallyClosed (Live : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1)) hLoc R.isOpen.isLocallyClosed
  have hS : MeasurableSet (Live : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1)) hLoc R.isOpen.isLocallyClosed
  have hZ (t : ℝ≥0) : Measurable (Z t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hO (t : ℝ≥0) : Measurable (fun p : Path => observationIn z₀ id (p t).1) :=
    (measurable_observationIn hS z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hQ : HasMarkovFiniteDimensionalLaws Q Z μ M :=
    hν.jointFDD.map_base read hRead hO hZ (fun _ _ => rfl)
  have hPhysQ : ∀ᵐ f ∂Q, ∀ t : ℝ≥0, f t ∈ Live :=
    (ae_map_iff hRead.aemeasurable (measurableSet_continuousPath_all_time_mem hCarrier)).mpr hν.physical
  exact measure_eq_of_common_markovFDD_readout Q P Z Z hZ hZ Subtype.val measurable_subtype_coe
    (fun t => hPhysQ.mono fun f hf => observationIn_coe_of_mem z₀ id (f t) (hf t))
    (fun t => hPhysical.mono fun f hf => observationIn_coe_of_mem z₀ id (f t) (hf t)) μ M hQ hLaw

/-- The literal normalized-fibre mixture preserves all one-wall equations
and the exact full joint initial distribution. -/
theorem oneWallUnequal_normalizedRestartMixture
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hc : c ∈ I) (hk : 0 < k) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hNorm : ∀ x : Xi, 0 < H R.isOpen h x ∧ H R.isOpen h x < ∞)
    (z₀ : Live) (M : MarkovTransitionFamily Live) (J : Kernel Live Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ oneWallUnequalStrictStates I wall n, OneWallUnequalJointRestartRow a b isLower z₀ z M (J z))
    (hTotal : ∀ z, ∃ q : ↥(oneWallUnequalStrictStates I wall n),
      OneWallUnequalJointRestartRow a b isLower z₀ q.val M (J z)) :
    letI := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hNorm
    ∀ x : Xi, OneWallUnequalRestartMixture a b isLower z₀ M (Λ R.isOpen h x) ((J ∘ₖ Λ R.isOpen h) x) := by
  intro x
  let : IsMarkovKernel (Λ R.isOpen h) := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hNorm
  have hLoc := isLocallyClosed_oneWall_physicalSpace W
    (fun _ hz => W.strict_side_of_mem R.ordConnected D.endpoint_outside hz)
  exact oneWallUnequal_restartMixture_properties R D hLoc z₀ M J hRows hTotal (Λ R.isOpen h x)
    (ae_oneWallUnequalNormalizedLink_strict (W := W) R D hc hk h hh x)

/-- Identification of the actual full restart kernel's position projection
with the existing normalized position restart kernel. -/
theorem oneWallUnequal_normalizedRestartMixture_map_positions
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hc : c ∈ I) (hk : 0 < k) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hNorm : ∀ x : Xi, 0 < H R.isOpen h x ∧ H R.isOpen h x < ∞)
    (z₀ : Live) (M : MarkovTransitionFamily Live) (J : Kernel Live Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ oneWallUnequalStrictStates I wall n, OneWallUnequalJointRestartRow a b isLower z₀ z M (J z))
    (hTotal : ∀ z, ∃ q : ↥(oneWallUnequalStrictStates I wall n),
      OneWallUnequalJointRestartRow a b isLower z₀ q.val M (J z))
    (K : Kernel Xi C(ℝ≥0,Pair)) [IsMarkovKernel K]
    (hK : ∀ x, (∀ᵐ p ∂K x, ∀ t : ℝ≥0, p t ∈ Live) ∧
      HasMarkovFiniteDimensionalLaws (K x) (fun t f => observationIn z₀ id (f t)) (Λ R.isOpen h x) M) :
    (J ∘ₖ Λ R.isOpen h).map canonicalReflectedPositions = K := by
  let : IsMarkovKernel (Λ R.isOpen h) := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hNorm
  have hLoc := isLocallyClosed_oneWall_physicalSpace W
    (fun _ hz => W.strict_side_of_mem R.ordConnected D.endpoint_outside hz)
  have hMix := oneWallUnequal_normalizedRestartMixture W R D hc hk h hh hNorm z₀ M J hRows hTotal
  apply Kernel.ext
  intro x
  rw [Kernel.map_apply _ measurable_canonicalReflectedPositions]
  exact oneWallUnequal_restartMixture_map_positions_eq R hLoc z₀ M (Λ R.isOpen h x)
    ((J ∘ₖ Λ R.isOpen h) x) (hMix x) (K x) (hK x).1 (hK x).2

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
