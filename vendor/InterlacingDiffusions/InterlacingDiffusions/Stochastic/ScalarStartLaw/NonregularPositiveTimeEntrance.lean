module

public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularContactNull
public import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalNonregularFamilies
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueTransport
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageMarkovTransport
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! The nonregular unequal coupling gives a Borel path kernel indexed
by the strict upper start, with its actual normalized initial fibre.
Its mixtures give the continuous positive-time entrance process. -/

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

private theorem elapsedFamilies_eq_of_kernels
    {A : Type*} [MeasurableSpace A] {U W : MarkovTransitionFamily A}
    (hUW : ∀ s t, U.kernel s t = W.kernel s t) : U = W := by
  cases U with | mk k _ _ _ =>
  cases W with | mk p _ _ _ =>
  have he : k = p := funext fun s => funext fun t => hUW s t
  cases he
  rfl

include hyb hh hPos hEigen hNorm in
/-- The actual strict-start law on joint positions, drivers and both
individual pushes, with the normalized initial fibre and the exact
joint and upper Markov finite-dimensional laws. -/
theorem exists_actualNonregularUnequalDoobFullLaw
    (z₀ : S) (x : Xi) :
    ∃ ν : Measure C(ℝ≥0,V), ∃ hν : IsProbabilityMeasure ν,
      letI := hν
      HasCanonicalReflectedSDER ν a b I (InterlacingWallIndices.unequal (n+1)) ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : C(ℝ≥0,V) => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration (E := V) s) ν) ∧
      iIndepFun (fun (i : Fin (n+2)) (p : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp p) ν ∧
      IndepFun (fun p : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp p)
        (fun p => canonicalReflectedLowerRow.comp p) ν ∧
      (∀ᵐ (p : C(ℝ≥0,V)) ∂ν, ∀ t : ℝ≥0, (p t).1 ∈ Sset) ∧
      (∀ᵐ (p : C(ℝ≥0,V)) ∂ν, ∀ t : ℝ≥0, (p t).1.1 ∈ Xi) ∧
      HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn z₀ id (p t).1) (Λ x) M ∧
      HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn x Prod.fst (p t).1) (Measure.dirac x) UpperM ∧
      (∀ t : ℝ≥0, 0 < t → ∀ i j,
        ∀ᵐ (p : C(ℝ≥0,V)) ∂ν, (p t).1.1 i ≠ (p t).1.2 j) := by
  let Ix := Fin (n+2) ⊕ Fin (n+1)
  let P := constructedBrownianDriverMeasure Ix
  let D := constructedBrownianDriver Ix
  let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability Ix
  obtain ⟨_,ν,_,hν,hSDER,hVInd,hiInd,hIndY,_,_,_,_,hXPhys,hPhys,hXInit,_,hInit,
    ⟨U,hUm,hU,hULaw⟩,⟨Uₓ,hUₓm,hUₓ,hUₓLaw⟩,_⟩ :=
    actualFellerUnequalContinuousCoupling_nonregular_BC F₀ G₀ R hNull hc hk P D
      (constructedBrownianDrivers_contract Ix).1 (constructedCouplingDriver_measurable Ix)
      (constructedBrownianDrivers_iIndepFun_paths Ix)
      x rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm
  let : IsProbabilityMeasure ν := hν
  let zₓ := StrictUnequalInitialFibre.pair R.ordConnected (StrictUnequalInitialFibre.midpoint x)
  let Obs (z : S) (t : ℝ≥0) (p : C(ℝ≥0,V)) := observationIn z (fun f : V => f.1) (p t)
  have hCar : IsLocallyClosed (Sset : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hSm : MeasurableSet (Sset : Set Pair) := by
    obtain ⟨O,C,hO,hC,hOC⟩ := hCar
    exact hOC.symm ▸ hO.measurableSet.inter hC.measurableSet
  have hAb : (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Sset) :=
    hPhys.mono fun _ hf t => (hf t).2 ▸ (Obs zₓ t _).property
  have hObs (t : ℝ≥0) : Obs zₓ t =ᵐ[ν] Obs z₀ t := hAb.mono fun p hp => by
    apply Subtype.ext
    exact (observationIn_coe_of_mem zₓ _ _ (hp t)).trans
      (observationIn_coe_of_mem z₀ _ _ (hp t)).symm
  have hFDD := hasMarkovFiniteDimensionalLaws_of_natural_markov ν (Obs zₓ) hUm U hULaw
  have hI : ν.map (Obs zₓ 0) = Λ x := by
    rw [show ν.map (Obs zₓ 0) = Λ ∘ₘ Measure.dirac x from hInit]
    exact Measure.dirac_bind (Λ).measurable x
  have hEq : U = M := elapsedFamilies_eq_of_kernels fun s t => hU s t
  rw [hI,hEq] at hFDD
  have hXInside : ∀ᵐ (p : C(ℝ≥0,V)) ∂ν, ∀ t : ℝ≥0, (p t).1.1 ∈ Xi :=
    hXPhys.mono fun p hp t => (hp t) ▸ (observationIn x (fun z : V => z.1.1) (p t)).property
  let X (t : ℝ≥0) (p : C(ℝ≥0,V)) := observationIn x (fun z : V => z.1.1) (p t)
  have hX := hasMarkovFiniteDimensionalLaws_of_natural_markov ν X hUₓm Uₓ hUₓLaw
  have hUX : Uₓ = UpperM := elapsedFamilies_eq_of_kernels hUₓ
  rw [show ν.map (X 0) = Measure.dirac x from hXInit,hUX] at hX
  have hJoint := hFDD.congr_observations hObs
  refine ⟨ν,hν,hSDER,hVInd,hiInd,hIndY,hAb,hXInside,hJoint,hX,?_⟩
  intro t ht i j
  have hOm : Measurable (Obs z₀ t) :=
    (measurable_observationIn hSm z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hLaw := hJoint [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
  have hEval : ν.map (Obs z₀ t) = (M).kernel 0 t ∘ₘ Λ x := by
    simpa [markovCylinder, markovFiniteObservationKernel, markovTimePairs, markovLastTime, observedChain]
      using hLaw
  have he : (M).kernel 0 t =
      actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper t (η t) h := by
    simp only [actualNonregularJointDoobTransitionFamily, OneWallRegularTwoLevelStage.elapsedTransitionFamily,
      tsub_zero]
  have ha := actualUnequalFellerYDoobKernel_mixture_ae_unequalCrossCoordinates
    F₀ G₀ R hNull hc hk hv hLower hUpper ht rate h hh (Λ x) i j
  rw [he] at hEval
  filter_upwards [ae_of_ae_map hOm.aemeasurable (hEval.symm ▸ ha),hAb] with p hp hg
  rw [observationIn_coe_of_mem z₀ (fun f : V => f.1) (p t) (hg t)] at hp
  exact hp

include hyb hh hPos hEigen hNorm in
/-- The strict-start position law after drawing the lower row from its
actual normalized fibre. The full SDER is constructed by the existing
nonregular coupling and pushed to continuous positions. -/
theorem exists_actualNonregularUnequalDoobPositionLaw
    (z₀ : S) (x : Xi) :
    ∃ P : Measure C(ℝ≥0,Pair), IsProbabilityMeasure P ∧
      (∀ᵐ p ∂P, ∀ t : ℝ≥0, p t ∈ Sset) ∧
      HasMarkovFiniteDimensionalLaws P (fun t p => observationIn z₀ id (p t)) (Λ x) M ∧
      (∀ᵐ p ∂P, ∀ t : ℝ≥0, (p t).1 ∈ Xi) ∧
      HasMarkovFiniteDimensionalLaws P (fun t p => observationIn x Prod.fst (p t))
        (Measure.dirac x) UpperM := by
  obtain ⟨ν,hν,_,_,_,_,hAb,hXInside,hFDD,hX,_⟩ := exists_actualNonregularUnequalDoobFullLaw
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm z₀ x
  let : IsProbabilityMeasure ν := hν
  let Obs (z : S) (t : ℝ≥0) (p : C(ℝ≥0,V)) := observationIn z (fun f : V => f.1) (p t)
  have hCar : IsLocallyClosed (Sset : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hSm : MeasurableSet (Sset : Set Pair) := by
    obtain ⟨O,C,hO,hC,hOC⟩ := hCar
    exact hOC.symm ▸ hO.measurableSet.inter hC.measurableSet
  let proj : C(V,Pair) := ⟨Prod.fst,continuous_fst⟩
  let T (p : C(ℝ≥0,V)) : C(ℝ≥0,Pair) := proj.comp p
  have hT : Measurable T := (proj.continuous_postcomp (X := ℝ≥0)).measurable
  let Q := ν.map T
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hν
  have hQCar : ∀ᵐ p ∂Q, ∀ t : ℝ≥0, p t ∈ Sset := by
    rw [ae_map_iff hT.aemeasurable
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hCar)]
    exact hAb
  let W (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hOm (t : ℝ≥0) : Measurable (Obs z₀ t) :=
    (measurable_observationIn hSm z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hWm (t : ℝ≥0) : Measurable (W t) :=
    (measurable_observationIn hSm z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  refine ⟨Q,hQ,hQCar,hFDD.map_base T hT hOm hWm (fun _ _ => rfl),?_,?_⟩
  · have hOpen : IsOpen (Prod.fst ⁻¹' Xi : Set Pair) :=
      (isOpen_interiorStrictChamber R.isOpen (n+2)).preimage continuous_fst
    change ∀ᵐ p ∂Q, ∀ t : ℝ≥0, p t ∈ Prod.fst ⁻¹' Xi
    rw [ae_map_iff hT.aemeasurable
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hOpen.isLocallyClosed)]
    exact hXInside
  · exact hX.map_base T hT
      (fun t => (measurable_observationIn (isOpen_interiorStrictChamber R.isOpen _).measurableSet x
        (continuous_fst.comp continuous_fst).measurable).comp (ContinuousMap.measurable_eval t))
      (fun t => (measurable_observationIn (isOpen_interiorStrictChamber R.isOpen _).measurableSet x
        continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)) (fun _ _ => rfl)

include hyb hh hPos hEigen hNorm in
/-- The actual continuous strict-start laws form a Borel path kernel
indexed by the initial upper row. -/
theorem exists_actualNonregularUnequalDoobPositionKernel
    (z₀ : S) :
    ∃ P : Kernel Xi C(ℝ≥0,Pair), IsMarkovKernel P ∧
      ∀ x, (∀ᵐ p ∂P x, ∀ t : ℝ≥0, p t ∈ Sset) ∧
        HasMarkovFiniteDimensionalLaws (P x) (fun t p => observationIn z₀ id (p t)) (Λ x) M ∧
        (∀ᵐ p ∂P x, ∀ t : ℝ≥0, (p t).1 ∈ Xi) ∧
        HasMarkovFiniteDimensionalLaws (P x) (fun t p => observationIn x Prod.fst (p t))
          (Measure.dirac x) UpperM := by
  choose P hProb hCar hLaw hUpperCar hUpperLaw using fun x => exists_actualNonregularUnequalDoobPositionLaw
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm z₀ x
  let (x : Xi) : IsProbabilityMeasure (P x) := hProb x
  have hCarrier : IsLocallyClosed (Sset : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hSm : MeasurableSet (Sset : Set Pair) := by
    obtain ⟨O,C,hO,hC,hOC⟩ := hCarrier
    exact hOC.symm ▸ hO.measurableSet.inter hC.measurableSet
  obtain ⟨Ppath,hPpath,hEq⟩ := exists_continuousPathKernel_of_initialKernel hSm z₀ P Λ M
    (fun x t => (hCar x).mono fun p hp => hp t) hLaw
  refine ⟨Ppath,hPpath,fun x => ?_⟩
  rw [hEq]
  exact ⟨hCar x,hLaw x,hUpperCar x,hUpperLaw x⟩

include hyb hh hPos hEigen hNorm in
/-- The actual Corollary 2.20 positive-time pair for nonregular
endpoints. Each elapsed continuous tail is a mixture of the actual
strict-start reflected-system position laws. -/
theorem exists_nonregularUnequalDoob_positiveTime_positions
    (z₀ : S) (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hEnt : letI (d : ℝ≥0) := (UpperM).markov 0 d
      IsKernelEntranceLaw (fun d => (UpperM).kernel 0 d) μ) :
    ∃ (Ppath : Kernel Xi C(ℝ≥0,Pair)) (joint : Measure C(PositiveTime,Pair)),
      IsMarkovKernel Ppath ∧ IsProbabilityMeasure joint ∧
      (∀ x, (∀ᵐ p ∂Ppath x, ∀ t : ℝ≥0, p t ∈ Sset) ∧
        HasMarkovFiniteDimensionalLaws (Ppath x) (fun t p => observationIn z₀ id (p t)) (Λ x) M ∧
        (∀ᵐ p ∂Ppath x, ∀ t : ℝ≥0, (p t).1 ∈ Xi) ∧
        HasMarkovFiniteDimensionalLaws (Ppath x) (fun t p => observationIn x Prod.fst (p t))
          (Measure.dirac x) UpperM) ∧
      (∀ᵐ p ∂joint, ∀ t : PositiveTime, p t ∈ Sset) ∧
      (∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = Ppath ∘ₘ μ t.val) ∧
      HasEntranceFiniteDimensionalLaws joint (observe (observationIn z₀ id) z₀)
        (fun t => Λ ∘ₘ μ t) M := by
  let J (d : ℝ≥0) := (M).kernel 0 d
  let (d : ℝ≥0) := (M).markov 0 d
  let (d : ℝ≥0) := (UpperM).markov 0 d
  have hM (s t : ℝ≥0) : (M).kernel s t = J (t-s) := by
    simp only [J,actualNonregularJointDoobTransitionFamily,
      OneWallRegularTwoLevelStage.elapsedTransitionFamily,tsub_zero]
  have hInt (t : ℝ≥0) := actualFellerUnequalWeightedDoob_intertwining (n := n+1)
    F₀ G₀ R hNull hc hk hv hLower hUpper t rate h hh hPos (hEigen t) hNorm
  let : IsMarkovKernel Λ := (hInt 0).1
  have hJoint : IsKernelEntranceLaw J (fun t => Λ ∘ₘ μ t) :=
    hEnt.comp_intertwining Λ (fun t _ => by
      simpa only [J,actualNonregularUpperDoobTransitionFamily,actualNonregularJointDoobTransitionFamily,
        OneWallRegularTwoLevelStage.elapsedTransitionFamily,tsub_zero] using (hInt t).2.2.2)
  have hη (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (Λ ∘ₘ μ t) := by
    let : IsProbabilityMeasure (μ t) := hμ t ht
    exact inferInstanceAs (IsProbabilityMeasure (Λ ∘ₘ μ t))
  have hShift (t : ℝ≥0) : entranceShiftTransitions M t = M :=
    entranceShiftTransitions_eq_of_elapsed_family M J hM t
  have hCons (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t) :
      (M).kernel s t ∘ₘ (Λ ∘ₘ μ s) = Λ ∘ₘ μ t :=
    hJoint.consistency_of_elapsed_family M (fun u v _ => hM u v) hs hst
  obtain ⟨Ppath,hPpath,hFDD⟩ := exists_actualNonregularUnequalDoobPositionKernel
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm z₀
  let : IsMarkovKernel Ppath := hPpath
  have hS : IsLocallyClosed (Sset : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  obtain ⟨joint,hjoint,hPhys,hTails,hLaw⟩ := exists_entrance_of_mixed_continuous_positionKernel hS z₀
    Ppath Λ M hShift (fun x => ⟨(hFDD x).1,(hFDD x).2.1⟩) μ hμ hη hCons
    initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
  exact ⟨Ppath,joint,hPpath,hjoint,hFDD,hPhys,hTails,hLaw⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
