module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularPositiveTimeEntrance
public import InterlacingDiffusions.Stochastic.MeasurableCanonicalFullLaw
public import InterlacingDiffusions.Stochastic.PositiveTimeCanonicalSDER

/-! The genuine strict-start nonregular reflected equations form a
Borel kernel on complete canonical paths. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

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
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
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

include hyb hh hPos hEigen hNorm in
/-- Exact full strict-start kernel. Its own projected position kernel
has the checked normalized-fibre joint Markov law. -/
theorem exists_actualNonregularUnequalDoobFullPathKernel
    (z₀ : S) :
    ∃ Q : Kernel Xi C(ℝ≥0,V), ∃ hQ : IsMarkovKernel Q,
      letI := hQ
      ∀ x : Xi,
        HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1)) ∧
        (∀ s t : ℝ≥0, s ≤ t → Indep
          (MeasurableSpace.comap (fun p : C(ℝ≥0,V) => (p t).2.2.2-(p s).2.2.2) inferInstance)
          (canonicalFiltration (E := V) s) (Q x)) ∧
        iIndepFun (fun (i : Fin (n+2)) (p : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp p) (Q x) ∧
        IndepFun (fun p : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp p)
          (fun p => canonicalReflectedLowerRow.comp p) (Q x) ∧
        (∀ᵐ (p : C(ℝ≥0,V)) ∂Q x, ∀ t : ℝ≥0, (p t).1 ∈ Sset) ∧
        (∀ᵐ (p : C(ℝ≥0,V)) ∂Q x, ∀ t : ℝ≥0, (p t).1.1 ∈ Xi) ∧
        HasMarkovFiniteDimensionalLaws (Q x) (fun t p => observationIn z₀ id (p t).1) (Λ x) M ∧
        HasMarkovFiniteDimensionalLaws (Q x) (fun t p => observationIn x Prod.fst (p t).1)
          (Measure.dirac x) UpperM ∧
        (∀ t : ℝ≥0, 0 < t → ∀ i j,
          ∀ᵐ (p : C(ℝ≥0,V)) ∂Q x, (p t).1.1 i ≠ (p t).1.2 j) := by
  choose ν hν hSDER hVec hInd hLowerInd hPhys hTop hJ hX hNo using fun x =>
    exists_actualNonregularUnequalDoobFullLaw F₀ G₀ R hNull hc hk rate h
      hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm z₀ x
  let (x : Xi) : IsProbabilityMeasure (ν x) := hν x
  let obs := canonicalReflectedPositions (ι := Fin (n+2)) (κ := Fin (n+1))
  have hm : Measurable obs := measurable_canonicalReflectedPositions
  let μ (x : Xi) := (ν x).map obs
  let (x : Xi) : IsProbabilityMeasure (μ x) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 (hν x)
  have hS : IsLocallyClosed (Sset : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hSm : MeasurableSet (Sset : Set Pair) := by
    obtain ⟨O,C,hO,hC,hOC⟩ := hS
    exact hOC.symm ▸ hO.measurableSet.inter hC.measurableSet
  have hMuPhys (x : Xi) (t : ℝ≥0) : ∀ᵐ (p : C(ℝ≥0,Pair)) ∂μ x, p t ∈ Sset :=
    (ae_map_iff hm.aemeasurable ((ContinuousMap.measurable_eval t) hSm)).2
      ((hPhys x).mono fun f hf => hf t)
  have hMuLaw (x : Xi) :
      HasMarkovFiniteDimensionalLaws (μ x) (fun t p => observationIn z₀ id (p t)) (Λ x) M :=
    (hJ x).map_base obs hm
      (fun t => (measurable_observationIn hSm z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t))
      (fun t => (measurable_observationIn hSm z₀ measurable_id).comp (ContinuousMap.measurable_eval t))
      (fun _ _ => rfl)
  have hMu : Measurable μ := measurable_continuousPathLaw_of_initialKernel hSm z₀ μ Λ M hMuPhys hMuLaw
  have hMeas : Measurable ν := measurable_canonicalReflectedLaw_of_position_law R
    (InterlacingWallIndices.unequal (n+1)) ν hSDER
    (fun x => (hPhys x).mono fun _ hf t => (hf t).2.1) hNo hMu
  let Q : Kernel Xi C(ℝ≥0,V) := ⟨ν,hMeas⟩
  have hQ : IsMarkovKernel Q := ⟨hν⟩
  exact ⟨Q,hQ,fun x => ⟨hSDER x,hVec x,hInd x,hLowerInd x,hPhys x,hTop x,hJ x,hX x,hNo x⟩⟩

include hyb hh hPos hEigen hNorm in
/-- The actual nonregular Corollary 2.20 process on strictly positive
times has a full canonical realization, with all the literal centered
restart laws, the anchored record, and the strict row noise laws. -/
theorem exists_nonregularUnequalDoob_positiveTime_full_anchored
    (z₀ : S) (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hEnt : letI (d : ℝ≥0) := (UpperM).markov 0 d
      IsKernelEntranceLaw (fun d => (UpperM).kernel 0 d) μ) :
    ∃ (Q : Kernel Xi C(ℝ≥0,V)) (hQ : IsMarkovKernel Q)
      (P : Measure C(PositiveTime,Pair)) (N : Measure C(PositiveTime,V)),
      letI := hQ
      IsProbabilityMeasure P ∧ IsProbabilityMeasure N ∧
      (∀ x, HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1))) ∧
      (∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
        Q ∘ₘ μ (initialContactTime j)) ∧
      N.map (fun p : C(PositiveTime,V) => canonicalReflectedPair.comp p) = P ∧
      HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ μ t) M ∧
      (∀ᵐ (p : C(PositiveTime,V)) ∂N, (p ⟨initialContactTime 0,initialContactTime_pos 0⟩).2 = 0) ∧
      (∀ (x : Xi) (s t : ℝ≥0), s ≤ t → Indep
        (MeasurableSpace.comap (fun p : C(ℝ≥0,V) => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration (E := V) s) (Q x)) ∧
      (∀ x : Xi, iIndepFun (fun (i : Fin (n+2)) (p : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp p) (Q x)) ∧
      (∀ x : Xi, IndepFun (fun p : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp p)
        (fun p => canonicalReflectedLowerRow.comp p) (Q x)) ∧
      (∀ᵐ (p : C(PositiveTime,Pair)) ∂P, ∀ t : PositiveTime, p t ∈ Sset) := by
  obtain ⟨Ppath,P,hPpath,hP,hRows,hG,hTails,hLaw⟩ :=
    exists_nonregularUnequalDoob_positiveTime_positions
      F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm z₀ μ hμ hEnt
  let : IsMarkovKernel Ppath := hPpath
  obtain ⟨Q,hQ,hFull⟩ := exists_actualNonregularUnequalDoobFullPathKernel
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm z₀
  let : IsMarkovKernel Q := hQ
  let obs := canonicalReflectedPositions (ι := Fin (n+2)) (κ := Fin (n+1))
  have hm : Measurable obs := measurable_canonicalReflectedPositions
  have hS : IsLocallyClosed (Sset : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hSm : MeasurableSet (Sset : Set Pair) := by
    obtain ⟨O,C,hO,hC,hOC⟩ := hS
    exact hOC.symm ▸ hO.measurableSet.inter hC.measurableSet
  have hProj : Q.map obs = Ppath := by
    apply Kernel.ext
    intro x
    rw [Kernel.map_apply Q hm]
    let ν := (Q x).map obs
    let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    obtain ⟨_,_,_,_,hCar,_,hFDD,_,_⟩ := hFull x
    have hP (t : ℝ≥0) : ∀ᵐ (p : C(ℝ≥0,Pair)) ∂ν, p t ∈ Sset :=
      (ae_map_iff hm.aemeasurable ((ContinuousMap.measurable_eval t) hSm)).2 (hCar.mono fun _ hp => hp t)
    let J (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
    have hJm (t : ℝ≥0) : Measurable (J t) :=
      (measurable_observationIn hSm z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
    have hνLaw : HasMarkovFiniteDimensionalLaws ν J (Λ x) M :=
      hFDD.map_base obs hm
        (fun t => (measurable_observationIn hSm z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t))
        hJm (fun _ _ => rfl)
    exact measure_eq_of_common_markovFDD_readout ν (Ppath x) J J hJm hJm Subtype.val measurable_subtype_coe
      (fun t => (hP t).mono fun p hp => observationIn_coe_of_mem z₀ id _ hp)
      (fun t => (hRows x).1.mono fun p hp => observationIn_coe_of_mem z₀ id _ (hp t))
      (Λ x) M hνLaw (hRows x).2.1
  obtain ⟨N,hN,hAnchor,hFullTails,hProject⟩ := exists_positiveTime_canonicalReflectedLaw_of_fullPathKernel
    R (InterlacingWallIndices.unequal (n+1)) initialContactTime initialContactTime_antitone
    initialContactTime_pos initialContactTime_tendsto P Q μ hμ
    (fun x => (hFull x).1)
    (fun x => (hFull x).2.2.2.2.1.mono fun p hp t => (hp t).2.1)
    (fun x => (hFull x).2.2.2.2.2.2.2.2)
    (fun t => by rw [hProj]; exact hTails t)
  exact ⟨Q,hQ,P,N,hP,hN,fun x => (hFull x).1,hFullTails,hProject,hLaw,hAnchor,
    fun x => (hFull x).2.1,fun x => (hFull x).2.2.1,fun x => (hFull x).2.2.2.1,hG⟩

include hyb hh hPos hEigen hNorm in
/-- The actual nonregular Corollary 2.20 process on strictly positive
times has a full canonical realization, with all the literal centered
restart laws and the already identified continuous position law. -/
theorem exists_nonregularUnequalDoob_positiveTime_full
    (z₀ : S) (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hEnt : letI (d : ℝ≥0) := (UpperM).markov 0 d
      IsKernelEntranceLaw (fun d => (UpperM).kernel 0 d) μ) :
    ∃ (Q : Kernel Xi C(ℝ≥0,V)) (hQ : IsMarkovKernel Q)
      (P : Measure C(PositiveTime,Pair)) (N : Measure C(PositiveTime,V)),
      letI := hQ
      IsProbabilityMeasure P ∧ IsProbabilityMeasure N ∧
      (∀ x, HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1))) ∧
      (∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
        Q ∘ₘ μ (initialContactTime j)) ∧
      N.map (fun p : C(PositiveTime,V) => canonicalReflectedPair.comp p) = P ∧
      HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ μ t) M := by
  obtain ⟨Q,hQ,P,N,hP,hN,hSDER,hTails,hProjection,hFDD,_,_,_,_,_⟩ :=
    exists_nonregularUnequalDoob_positiveTime_full_anchored F₀ G₀ R hNull hc hk rate h
      hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm z₀ μ hμ hEnt
  exact ⟨Q,hQ,P,N,hP,hN,hSDER,hTails,hProjection,hFDD⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
