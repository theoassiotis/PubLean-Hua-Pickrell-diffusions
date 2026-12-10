module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularConfluentContinuousPositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularFullPathKernel
public import InterlacingDiffusions.Stochastic.PositiveTimeEntranceLawUniqueness
public import InterlacingDiffusions.Stochastic.CanonicalBrownianVectorLaw
public import InterlacingDiffusions.Stochastic.CanonicalVectorNoiseMixture
public import InterlacingDiffusions.Stochastic.InitialContactReflectedAttachment
public import InterlacingDiffusions.Stochastic.InitialContactDriverLowerIndependence
public import InterlacingDiffusions.Stochastic.InitialContactCanonicalVectorDrivers

/-! For the actual nonregular determinant entrance, the only missing
input for zero-time canonical attachment is a uniform finite bound
on each individual push. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 2200

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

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

local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Sset" => interlacingLiveSet (unequalInitialWeak (n+1)) I I
local notation "S" => UnequalInitialLive I (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "Tail" => C(PositiveTime,V)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → ↥Y)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xi) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair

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
  (hNorm : ∀ x : interiorStrictChamber I (n+2),
    0 < kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x ∧
    kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x < ∞)

local notation "M" =>
  actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen

local notation "UpperM" =>
  actualNonregularUpperDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper hh hEigen hNorm

local notation "scalarDensity" => actualLifetimeRegularDensity F₀ R hNull hc hk

include hyb hh hPos hEigen hNorm in
/-- Construct the actual nonregular determinant entrance and expose the
same punctured positions, full anchored record and continuous position
extension used by the attachment criterion. -/
theorem exists_nonregularUnequalDoob_coincidencePushCriterion_withAnchoredInputs
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => scalarDensity t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H x)
    (z₀ : S) :
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) scalarDensity g rate x₀
    ∃ (N : Measure Tail) (Q : Kernel Xi Path) (P : Measure C(PositiveTime,Pair))
      (Qpos : Measure C(ℝ≥0,Pair)) (hN : IsProbabilityMeasure N) (hQ : IsMarkovKernel Q)
      (_hP : IsProbabilityMeasure P) (_hQpos : IsProbabilityMeasure Qpos),
      letI := hN
      letI := hQ
      (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
      (letI (d : ℝ≥0) := (UpperM).markov 0 d;
        IsKernelEntranceLaw (fun d => (UpperM).kernel 0 d) ν) ∧
      Qpos.map puncture = P ∧
      (∀ᵐ p ∂Qpos, p 0 = ((fun _ => x₀),(fun _ => x₀))) ∧
      (∀ x, HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1))) ∧
      (∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
        Q ∘ₘ ν (initialContactTime j)) ∧
      N.map (fun p : Tail => canonicalReflectedPair.comp p) = P ∧
      HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ ν t) M ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Sset) ∧
      (∀ᵐ p ∂N, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm
        (𝓝 ((fun _ => x₀),(fun _ => x₀)))) ∧
      ∀ (terminalL terminalU : Fin (n+2) → Tail → ℝ)
        (_ : ∀ i, Measurable (terminalL i)) (_ : ∀ i, Measurable (terminalU i))
        (C : Fin (n+2) → ℝ≥0∞) (_ : ∀ i, C i < ∞),
        (∀ i j, (∫⁻ p, ENNReal.ofReal
          (terminalL i p-(p ⟨initialContactTime j,initialContactTime_pos j⟩).2.1 i) ∂N) ≤ C i) →
        (∀ i j, (∫⁻ p, ENNReal.ofReal
          (terminalU i p-(p ⟨initialContactTime j,initialContactTime_pos j⟩).2.2.1 i) ∂N) ≤ C i) →
        ∃ (F : Tail → Path) (hF : Measurable F),
          let P := N.map F
          letI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
          HasCanonicalReflectedSDER P a b I (InterlacingWallIndices.unequal (n+1)) ∧
          (∀ᵐ p ∂N, F p 0 = (((fun _ => x₀),(fun _ => x₀)),0) ∧
            ∀ t : PositiveTime, (F p t.val).1 = (p t).1) ∧
          iIndepFun (fun (i : Fin (n+2)) (p : Path) => (canonicalReflectedDriver i).comp p) P ∧
          (∀ s t : ℝ≥0, s ≤ t → Indep
            (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
            (canonicalFiltration (E := V) s) P) ∧
          IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
            (fun p : Path => canonicalReflectedLowerRow.comp p) P ∧
          (∀ j, P.map (shiftCentered (initialContactTime j)) = Q ∘ₘ ν (initialContactTime j)) := by
  intro ν
  let H₀ := H
  let H₁ (x : Xi) := ENNReal.ofReal (evaluationDeterminant g x.val)
  have hEq : H₁ = H₀ := funext hDet
  have hgPos (x : Xi) : 0 < evaluationDeterminant g x.val :=
    ENNReal.ofReal_pos.mp ((hDet x).symm ▸ (hNorm x).1)
  let : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite R.isOpen
    (isClosed_unequalInterlacing (n+1)) hfSpeed
  have hHMeas : Measurable H₀ :=
    measurable_kernelNormalizer L (hh.comp measurable_liveYProjection)
  have hgMeas : Measurable (fun x : Xi => evaluationDeterminant g x.val) := by
    have he : (fun x : Xi => evaluationDeterminant g x.val) = ENNReal.toReal ∘ H₀ := by
      funext x
      change evaluationDeterminant g x.val = (H₀ x).toReal
      rw [← congrFun hEq x, show H₁ x = ENNReal.ofReal (evaluationDeterminant g x.val) from rfl,
        ENNReal.toReal_ofReal (hgPos x).le]
    rw [he]
    exact ENNReal.measurable_toReal.comp hHMeas
  have hEig₀ := (actualFellerUnequalUpperNormalizer_semigroup (n := n+1)
    F₀ G₀ R hNull hc hk hv hLower hUpper rate h hh hEigen hNorm).1
  have hgEig (t : ℝ≥0) (x : Xi) :
      (∫⁻ z, H₁ z ∂actualFellerKMKernel F₀ R hNull hc hk t x) = η t * H₁ x := by
    rw [hEq]
    exact hEig₀ t x
  let U := UpperM
  have hK (s t : ℝ≥0) : U.kernel s t = actualFellerKMDoobKernel F₀ R hNull hc hk (t-s) (η (t-s)) H₁ := by
    change actualFellerKMDoobKernel F₀ R hNull hc hk (t-s) (η (t-s)) H₀ = _
    rw [hEq]
  obtain ⟨hν,hEntrance,hWeak⟩ := lifetimeConfluentDoob_entranceLaw_of_actual_eigenfunction
    F₀ R hNull hc hk hb hyb hx₀ g rate hg hW hJet hgMeas hgPos hgEig
  have hUEntrance : IsKernelEntranceLaw (fun t => U.kernel 0 t) ν := by
    intro s t hs ht
    change U.kernel 0 t ∘ₘ ν s = ν (s+t)
    rw [hK,tsub_zero]
    exact hEntrance s t hs ht
  obtain ⟨_,_,Qpos,_,hQpos,hQzero,_,hQphys,_,hQfdd⟩ :=
    exists_nonregularUnequalDoob_continuousPositions_from_coincidence F₀ G₀ R hNull hc hk rate h hv hLower hUpper
      Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm hx₀ g hg hW hJet hDet z₀
  obtain ⟨Q,hQ,P,N,hP,hN,hSDER,hTail,hProject,hFDD,hAnchor,hVec,hCoord,hLowerInd,hPhys⟩ :=
    exists_nonregularUnequalDoob_positiveTime_full_anchored F₀ G₀ R hNull hc hk rate h hv hLower hUpper
      Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm z₀ ν hν hUEntrance
  let : IsMarkovKernel Q := hQ
  let : IsProbabilityMeasure N := hN
  let : IsProbabilityMeasure P := hP
  let : IsProbabilityMeasure Qpos := hQpos
  let : IsProbabilityMeasure (Qpos.map puncture) :=
    (Measure.isProbabilityMeasure_map_iff measurable_puncture.aemeasurable).2 hQpos
  have hS : MeasurableSet Sset := interlacingLiveSet_measurableSet
    (isClosed_unequalInterlacing (n+1)) R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hSame := measure_eq_of_common_positionEntranceFDD hS z₀ initialContactTime
    initialContactTime_tendsto initialContactTime_pos P (Qpos.map puncture) hPhys hQphys
    (fun t => Λ ∘ₘ ν t) M hFDD hQfdd
  let x : Pair := ((fun _ => x₀),(fun _ => x₀))
  let view (p : Tail) : C(PositiveTime,Pair) := canonicalReflectedPair.comp p
  have hvw : Measurable view := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedPair.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have hLimit : ∀ᵐ p ∂N, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 x) := by
    have hl : ∀ᵐ p ∂Qpos, Tendsto (puncture p) zeroGerm (𝓝 x) := by
      filter_upwards [hQzero] with p hp
      rw [← show p 0 = x from hp]
      exact (p.continuous.continuousAt (x := 0)).tendsto.comp tendsto_comap
    have hInj : Injective (puncture (E := Pair)) := by
      intro p q he
      have hAt (t : ℝ≥0) (ht : 0 < t) : p t = q t :=
        congrArg (fun w : C(PositiveTime,Pair) => w ⟨t,ht⟩) he
      apply ContinuousMap.ext
      intro t
      by_cases ht : 0 < t
      · exact hAt t ht
      · have hz : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
        rw [hz]
        exact tendsto_nhds_unique (p.continuous.continuousAt.tendsto.comp initialContactTime_tendsto)
          ((q.continuous.continuousAt.tendsto.comp initialContactTime_tendsto).congr
            (fun j => (hAt _ (initialContactTime_pos j)).symm))
    have hEmb := (measurable_puncture (E := Pair)).measurableEmbedding hInj
    have himage : ∀ᵐ (p : C(PositiveTime,Pair)) ∂Qpos.map puncture, Tendsto p zeroGerm (𝓝 x) :=
      hEmb.ae_map_iff.2 hl
    rw [← hSame,← hProject] at himage
    exact ae_of_ae_map hvw.aemeasurable himage
  let : IsProbabilityMeasure (ν 1) := hν 1 zero_lt_one
  let xRef : Xi := (nonempty_of_isProbabilityMeasure (ν 1)).some
  let W := InterlacingWallIndices.unequal (n+1)
  obtain ⟨μ,hμ,hB₀,hBrown,hRows,hAll,hStationary⟩ :=
    exists_canonicalReflectedDriverVector_mixture_law Q xRef hSDER hCoord
  refine ⟨N,Q,P,Qpos,hN,hQ,hP,hQpos,hν,hUEntrance,hSame.symm,hQzero,hSDER,hTail,
    hProject,hFDD,hPhys,hLimit,?_⟩
  intro terminalL terminalU hTerminalL hTerminalU C hC hL hRight
  let d := initialContactTime
  have hNoise (j : ℕ) :
      (N.map (restrictCentered ⟨d j,initialContactTime_pos j⟩)).map
        (fun p : Path => canonicalReflectedDriverVector.comp p) = μ.map (elapsedAdditive (d j)) := by
    rw [hTail,hStationary]
    exact hAll _ (hν _ (initialContactTime_pos j))
  have hSD (j : ℕ) :
      let J := N.map (restrictCentered ⟨d j,initialContactTime_pos j⟩)
      letI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered ⟨d j,initialContactTime_pos j⟩).aemeasurable).2 inferInstance
      HasCanonicalReflectedSDER J a b I W := by
    let : IsProbabilityMeasure (ν (d j)) := hν _ (initialContactTime_pos j)
    simpa only [d,hTail] using hasCanonicalReflectedSDER_mixture R W (ν (d j)) Q hSDER
  obtain ⟨F,hF,hCanonical,hInit,hDriver,hFR⟩ := exists_canonicalReflectedSDER_of_bounded_restart_pushes
    R W N x (fun _ => hx₀) hLimit d initialContactTime_antitone initialContactTime_pos
    initialContactTime_tendsto hAnchor μ hB₀ hBrown hNoise hSD terminalL terminalU hTerminalL hTerminalU
    C hC hL hRight
  let Pfull := N.map F
  let : IsProbabilityMeasure Pfull := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let B (p : Path) := canonicalReflectedDriverVector.comp p
  have hB : Measurable B := (canonicalReflectedDriverVector.continuous_postcomp (X := ℝ≥0)).measurable
  have hBLaw : Pfull.map B = (Q xRef).map B := hDriver.trans (hRows xRef).symm
  have hDInd : iIndepFun (fun i => brownianVectorCoordinate i ∘ B) Pfull := by
    let join (p : C(ℝ≥0,Fin (n+2) → ℝ)) (i : Fin (n+2)) := brownianVectorCoordinate i p
    have hJoin : Measurable join := Measurable.of_eval measurable_brownianVectorCoordinate
    have hDm (i : Fin (n+2)) := (measurable_brownianVectorCoordinate i).comp hB
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hDm i).aemeasurable)).mpr
    have hQ := (hCoord xRef).map_fun_eq_pi_map (fun i => (hDm i).aemeasurable)
    change Pfull.map (join ∘ B) = _
    change (Q xRef).map (join ∘ B) = _ at hQ
    rw [← Measure.map_map hJoin hB,hBLaw,Measure.map_map hJoin hB,hQ]
    congr 1
    funext i
    rw [← Measure.map_map (measurable_brownianVectorCoordinate i) hB,← hBLaw,
      Measure.map_map (measurable_brownianVectorCoordinate i) hB]
  have hRest (j : ℕ) : Pfull.map (shiftCentered (d j)) = Q ∘ₘ ν (d j) := (hFR j).trans (hTail j)
  have hWholeInit : ∀ᵐ p ∂Pfull, p 0 = (x,0) :=
    (ae_map_iff hF.aemeasurable (measurableSet_eq_fun
      (ContinuousMap.measurable_eval 0) measurable_const)).2 (hInit.mono fun p hp => hp.1)
  have hVector := canonicalReflectedDriverVector_indep_of_centered_restarts Pfull x hWholeInit d
    initialContactTime_antitone initialContactTime_tendsto (by
      intro j
      let : IsProbabilityMeasure (ν (d j)) := hν _ (initialContactTime_pos j)
      rw [hRest j]
      exact (canonicalReflectedVectorNoise_mixture (ν (d j)) Q μ hRows hVec hLowerInd).2.1)
  have hZ : ∀ᵐ p ∂Pfull, (p 0).2.2.2 = 0 := by
    exact hWholeInit.mono fun p hp => congrArg (fun v : V => v.2.2.2) hp
  have hLowerFull := canonicalReflectedDriver_indep_lowerPath_of_centered_restarts Pfull hZ d
    initialContactTime_tendsto (by
      intro j
      let : IsProbabilityMeasure (ν (d j)) := hν _ (initialContactTime_pos j)
      rw [hRest j]
      exact (canonicalReflectedVectorNoise_mixture (ν (d j)) Q μ hRows hVec hLowerInd).2.2)
  exact ⟨F,hF,hCanonical,hInit,hDInd,hVector,hLowerFull,hRest⟩

include hyb hh hPos hEigen hNorm in
/-- Construct the actual full positive-time restart law for the
determinant entrance. A bound on each of its two individual regulator
accumulations gives the original SDER from coincidence, carrying the
same joint positions and independent upper drivers and lower path. -/
theorem exists_nonregularUnequalDoob_coincidencePushCriterion
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => scalarDensity t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H x)
    (z₀ : S) :
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) scalarDensity g rate x₀
    ∃ (N : Measure Tail) (Q : Kernel Xi Path) (hN : IsProbabilityMeasure N) (hQ : IsMarkovKernel Q),
      letI := hN
      letI := hQ
      (∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
        Q ∘ₘ ν (initialContactTime j)) ∧
      HasEntranceFiniteDimensionalLaws (N.map (fun p : Tail => canonicalReflectedPair.comp p))
        (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ ν t) M ∧
      ∀ (terminalL terminalU : Fin (n+2) → Tail → ℝ)
        (_ : ∀ i, Measurable (terminalL i)) (_ : ∀ i, Measurable (terminalU i))
        (C : Fin (n+2) → ℝ≥0∞) (_ : ∀ i, C i < ∞),
        (∀ i j, (∫⁻ p, ENNReal.ofReal
          (terminalL i p-(p ⟨initialContactTime j,initialContactTime_pos j⟩).2.1 i) ∂N) ≤ C i) →
        (∀ i j, (∫⁻ p, ENNReal.ofReal
          (terminalU i p-(p ⟨initialContactTime j,initialContactTime_pos j⟩).2.2.1 i) ∂N) ≤ C i) →
        ∃ (F : Tail → Path) (hF : Measurable F),
          let P := N.map F
          letI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
          HasCanonicalReflectedSDER P a b I (InterlacingWallIndices.unequal (n+1)) ∧
          (∀ᵐ p ∂N, F p 0 = (((fun _ => x₀),(fun _ => x₀)),0) ∧
            ∀ t : PositiveTime, (F p t.val).1 = (p t).1) ∧
          IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
            (fun p : Path => canonicalReflectedLowerRow.comp p) P ∧
          (∀ j, P.map (shiftCentered (initialContactTime j)) = Q ∘ₘ ν (initialContactTime j)) := by
  intro ν
  obtain ⟨N,Q,P,_,hN,hQ,_,_,_,_,_,_,_,hTail,hProject,hFDD,_,_,hAttach⟩ :=
    exists_nonregularUnequalDoob_coincidencePushCriterion_withAnchoredInputs F₀ G₀ R hNull hc hk
      rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm hx₀ g hg hW hJet hDet z₀
  refine ⟨N,Q,hN,hQ,hTail,?_,?_⟩
  · rw [hProject]
    exact hFDD
  · intro terminalL terminalU hL hU C hC hBoundL hBoundU
    obtain ⟨F,hF,hSDER,hInit,_,_,hInd,hRest⟩ :=
      hAttach terminalL terminalU hL hU C hC hBoundL hBoundU
    exact ⟨F,hF,hSDER,hInit,hInd,hRest⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
