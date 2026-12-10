module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointStateRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularContactNull
public import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalNonregularFamilies
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel
public import InterlacingDiffusions.Stochastic.MeasurableCanonicalFullLaw
public import InterlacingDiffusions.Stochastic.CanonicalReflectedLawReadout

/-! Borel reflected Doob restart laws indexed by the full strict joint state. -/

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

open ContinuousPathHorizon

/-- Live unequal states with all adjacent cross-inequalities strict. -/
def nonregularUnequalStrictStates (I : Set ℝ) (n : ℕ) : Set (UnequalInitialLive I n) :=
  {z | StrictMono z.val.1 ∧ z.val.2 ∈ strictFibre z.val.1}

abbrev NonregularUnequalStrictState (I : Set ℝ) (n : ℕ) :=
  ↥(nonregularUnequalStrictStates I n)

theorem measurableSet_nonregularUnequalStrictStates (I : Set ℝ) (n : ℕ) :
    MeasurableSet (nonregularUnequalStrictStates I n) := by
  have hX (i : Fin (n+1)) : Measurable (fun z : UnequalInitialLive I n => z.val.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_subtype_coe)
  have hY (i : Fin n) : Measurable (fun z : UnequalInitialLive I n => z.val.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe)
  suffices he : nonregularUnequalStrictStates I n =
      ⋂ i : Fin n, {z | z.val.1 i.castSucc < z.val.2 i ∧ z.val.2 i < z.val.1 i.succ} by
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_lt (hX i.castSucc) (hY i)).inter (measurableSet_lt (hY i) (hX i.succ))
  ext z
  change (StrictMono z.val.1 ∧ z.val.2 ∈ strictFibre z.val.1) ↔ _
  rw [Set.mem_iInter]
  exact ⟨fun h => h.2, fun h => ⟨Fin.strictMono_iff_lt_succ.mpr
    (fun i => (h i).1.trans (h i).2),h⟩⟩

/-- Within the live carrier, absence of cross-contacts forces a strict state. -/
theorem mem_nonregularUnequalStrictStates_of_noContact {I : Set ℝ} {n : ℕ}
    (z : UnequalInitialLive I n) (h : ∀ i j, z.val.1 i ≠ z.val.2 j) :
    z ∈ nonregularUnequalStrictStates I n := by
  have hStrict : z.val.2 ∈ strictFibre z.val.1 := fun i =>
    ⟨lt_of_le_of_ne (z.property.1 i).1 (h i.castSucc i),
      lt_of_le_of_ne (z.property.1 i).2 (h i.succ i).symm⟩
  exact ⟨Fin.strictMono_iff_lt_succ.mpr
    (fun i => (hStrict i).1.trans (hStrict i).2),hStrict⟩

/-- A strict restart state has no cross-contact, including between
nonadjacent particles. -/
theorem noContact_of_mem_nonregularUnequalStrictStates {I : Set ℝ} {n : ℕ}
    {z : UnequalInitialLive I n} (hz : z ∈ nonregularUnequalStrictStates I n)
    (i : Fin (n+1)) (j : Fin n) : z.val.1 i ≠ z.val.2 j := by
  have hX : StrictMono z.val.1 := hz.1
  have hY : z.val.2 ∈ strictFibre z.val.1 := hz.2
  by_cases hij : i ≤ j.castSucc
  · exact ((hX.monotone hij).trans_lt (hY j).1).ne
  · have hji : j.succ ≤ i := by
      simp only [Fin.le_def,Fin.val_castSucc,Fin.val_succ] at hij ⊢
      omega
    exact ((hY j).2.trans_le (hX.monotone hji)).ne'

namespace NonregularUnequalStrictState

/-- A strict fallback state formed by placing the lower particles in the
midpoints of the gaps of one strict upper row. -/
def ofUpper {I : Set ℝ} {n : ℕ} (hI : OrdConnected I)
    (x : interiorStrictChamber I (n+1)) : NonregularUnequalStrictState I n :=
  ⟨StrictUnequalInitialFibre.pair hI (StrictUnequalInitialFibre.midpoint x),
    x.property.1,(StrictUnequalInitialFibre.midpoint x).property⟩

end NonregularUnequalStrictState

/-- The physical readout, equations and exact deterministic joint Markov law
of a full reflected Doob row. -/
structure NonregularJointRestartRow {n : ℕ} {I : Set ℝ} (a b : ℝ → ℝ)
    (z₀ z : UnequalInitialLive I n) (M : MarkovTransitionFamily (UnequalInitialLive I n))
    (ν : Measure C(ℝ≥0,ReflectedPathValues (Fin (n+1)) (Fin n))) : Prop where
  probability : IsProbabilityMeasure ν
  sder : letI := probability
    HasCanonicalReflectedSDER ν a b I (InterlacingWallIndices.unequal n)
  vectorIncrementIndependent : ∀ s t : ℝ≥0, s ≤ t → Indep
    (MeasurableSpace.comap (fun p : C(ℝ≥0,ReflectedPathValues (Fin (n+1)) (Fin n)) =>
      (p t).2.2.2-(p s).2.2.2) inferInstance)
    (canonicalFiltration (E := ReflectedPathValues (Fin (n+1)) (Fin n)) s) ν
  driversIndependent : iIndepFun (fun (i : Fin (n+1))
    (p : C(ℝ≥0,ReflectedPathValues (Fin (n+1)) (Fin n))) => (canonicalReflectedDriver i).comp p) ν
  lowerIndependent : IndepFun
    (fun p : C(ℝ≥0,ReflectedPathValues (Fin (n+1)) (Fin n)) => canonicalReflectedDriverVector.comp p)
    (fun p => canonicalReflectedLowerRow.comp p) ν
  physical : ∀ᵐ p ∂ν, ∀ t : ℝ≥0, (p t).1 ∈ interlacingLiveSet (unequalInitialWeak n) I I
  initial : ∀ᵐ p ∂ν, (p 0).1 = z.val
  jointFDD : HasMarkovFiniteDimensionalLaws ν
    (fun t p => observationIn z₀ id (p t).1) (Measure.dirac z) M
  noContact : ∀ t : ℝ≥0, 0 < t → ∀ (i : Fin (n+1)) (j : Fin n),
    ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j

/-- A positive-time readout lies in the strict joint subcarrier. -/
theorem NonregularJointRestartRow.ae_strict {I : Set ℝ} {n : ℕ} {a b : ℝ → ℝ}
    {z₀ z : UnequalInitialLive I n} {M : MarkovTransitionFamily (UnequalInitialLive I n)}
    {ν : Measure C(ℝ≥0,ReflectedPathValues (Fin (n+1)) (Fin n))}
    (H : NonregularJointRestartRow a b z₀ z M ν) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ p ∂ν, observationIn z₀ id (p t).1 ∈ nonregularUnequalStrictStates I n := by
  have hNo : ∀ᵐ p ∂ν, ∀ (i : Fin (n+1)) (j : Fin n), (p t).1.1 i ≠ (p t).1.2 j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => H.noContact t ht i j
  filter_upwards [hNo,H.physical] with p hp hPhys
  apply mem_nonregularUnequalStrictStates_of_noContact
  rw [observationIn_coe_of_mem z₀ id (p t).1 (hPhys t)]
  exact hp

/-- Starts in the completed initial product have the actual law of the
strict-fibre pairs under the initial factor. -/
theorem unequalLiveCarrierPath_initial_map_of_product
    {I : Set ℝ} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hI : IsOpen I) (hConn : OrdConnected I)
    (x : interiorStrictChamber I (n+1)) (s₀ : UnequalInitialLive I n)
    (μ : Measure (StrictUnequalInitialFibre x)) (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ≥0 → InitialProductSpace μ P → (Fin (n+1) → ℝ) × (Fin n → ℝ))
    (hInit : ∀ p, Z 0 p = (x.val,p.1.val)) :
    (μ.prod P).completion.map (liveCarrierPath s₀ Z 0) =
      μ.map (StrictUnequalInitialFibre.pair hConn) := by
  let pair : StrictUnequalInitialFibre x → UnequalInitialLive I n := StrictUnequalInitialFibre.pair hConn
  have hPath : liveCarrierPath s₀ Z 0 = fun p => pair p.1 := by
    funext p
    apply Subtype.ext
    have hp : Z (0 : ℝ).toNNReal p ∈ interlacingLiveSet (unequalInitialWeak n) I I := by
      rw [Real.toNNReal_zero,hInit p]
      exact (pair p.1).property
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hp,Real.toNNReal_zero,hInit p]
    rfl
  have hMeas : Measurable pair := (StrictUnequalInitialFibre.pair_embedding hI hConn).measurable
  have hPair : HasLaw pair (μ.map pair) μ := ⟨hMeas.aemeasurable,rfl⟩
  rw [hPath]
  exact (hPair.fun_comp (initialProductCompleteFiltration_initial_hasLaw μ P)).map_eq

/-- Exact joint FDD and the original reflected equations identify the law of the
full restart, including the two individual pushes and the upper drivers. -/
theorem NonregularJointRestartRow.law_eq {I : Set ℝ} {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b I)
    {z₀ z : UnequalInitialLive I n} {M : MarkovTransitionFamily (UnequalInitialLive I n)}
    {ν ν' : Measure C(ℝ≥0,ReflectedPathValues (Fin (n+1)) (Fin n))}
    (H : NonregularJointRestartRow a b z₀ z M ν)
    (H' : NonregularJointRestartRow a b z₀ z M ν') : ν = ν' := by
  let : IsProbabilityMeasure ν := H.probability
  let : IsProbabilityMeasure ν' := H'.probability
  let Pair := (Fin (n+1) → ℝ) × (Fin n → ℝ)
  let V := ReflectedPathValues (Fin (n+1)) (Fin n)
  let S := interlacingLiveSet (unequalInitialWeak n) I I
  let obs := canonicalReflectedPositions (ι := Fin (n+1)) (κ := Fin n)
  have hm : Measurable obs := measurable_canonicalReflectedPositions
  have hS : MeasurableSet (S : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_unequalInterlacing n)
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let O (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hO' (t : ℝ≥0) : Measurable (fun p : C(ℝ≥0,V) => observationIn z₀ id (p t).1) :=
    (measurable_observationIn hS z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hSupport {ν₁ : Measure C(ℝ≥0,V)} (h : NonregularJointRestartRow a b z₀ z M ν₁)
      (t : ℝ≥0) : ∀ᵐ p ∂ν₁.map obs, (O t p).val = p t := by
    have he : MeasurableSet {p | (O t p).val = p t} :=
      measurableSet_eq_fun (measurable_subtype_coe.comp (hO t)) (ContinuousMap.measurable_eval t)
    exact (ae_map_iff hm.aemeasurable he).2
      (h.physical.mono fun p hp => observationIn_coe_of_mem z₀ id _ (hp t))
  have hFDD {ν₁ : Measure C(ℝ≥0,V)} (h : NonregularJointRestartRow a b z₀ z M ν₁) :
      HasMarkovFiniteDimensionalLaws (ν₁.map obs) O (Measure.dirac z) M := by
    let : IsProbabilityMeasure ν₁ := h.probability
    exact h.jointFDD.map_base obs hm hO' hO (fun _ _ => rfl)
  let : IsProbabilityMeasure (ν.map obs) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν'.map obs) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have he : ν.map obs = ν'.map obs :=
    measure_eq_of_common_markovFDD_readout _ _ O O hO hO Subtype.val measurable_subtype_coe
      (hSupport H) (hSupport H') (Measure.dirac z) M (hFDD H) (hFDD H')
  exact canonicalReflectedSDER_law_eq_of_position_law R (InterlacingWallIndices.unequal n)
    ν ν' H.sder H'.sder (H.physical.mono fun p hp t => (hp t).2.1)
    (H'.physical.mono fun p hp t => (hp t).2.1) H.noContact H'.noContact he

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

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "η" => fellerDoobEigenvalue rate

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
local notation "M" =>
  actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen

/-- Positive elapsed time puts all actual joint Doob mass in the strict
restart carrier, for any initial distribution on the live state space. -/
theorem actualNonregularJointDoobTransitionFamily_mixture_ae_strict
    {s t : ℝ≥0} (hst : s < t) (μ : Measure S) :
    ∀ᵐ z ∂((M).kernel s t ∘ₘ μ), z ∈ nonregularUnequalStrictStates I (n+1) := by
  have he : (M).kernel s t =
      actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper (t-s) (η (t-s)) h :=
    rfl
  rw [he]
  have hNo := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    actualUnequalFellerYDoobKernel_mixture_ae_unequalCrossCoordinates
      F₀ G₀ R hNull hc hk hv hLower hUpper (tsub_pos_iff_lt.mpr hst) rate h hh μ i j
  exact hNo.mono mem_nonregularUnequalStrictStates_of_noContact

/-- At every deterministic positive cut the distribution of the joint state is
supported on the strict restart carrier. -/
theorem ae_strict_of_actualNonregularJointMarkovFiniteDimensionalLaws
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (Z : ℝ≥0 → Ω → S) (hZ : ∀ t, Measurable (Z t)) (μ : Measure S)
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z μ M) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ p ∂ν, Z t p ∈ nonregularUnequalStrictStates I (n+1) := by
  have hEval : ν.map (Z t) = (M).kernel 0 t ∘ₘ μ := by
    simpa [markovCylinder, markovFiniteObservationKernel, markovTimePairs, markovLastTime, observedChain]
      using hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
  exact ae_of_ae_map (hZ t).aemeasurable (hEval.symm ▸
    actualNonregularJointDoobTransitionFamily_mixture_ae_strict F₀ G₀ R hNull hc hk rate h
      hv hLower hUpper Lb K hb hρ hNoise hh hPos hEigen ht μ)

private theorem jointTransitionFamilies_eq_of_kernels
    {A : Type*} [MeasurableSpace A] {U W : MarkovTransitionFamily A}
    (h : ∀ s t, U.kernel s t = W.kernel s t) : U = W := by
  cases U with | mk k _ _ _ =>
  cases W with | mk p _ _ _ =>
  have he : k = p := funext fun s => funext fun t => h s t
  cases he
  rfl

include hyb hh hPos hEigen in
/-- The deterministic strict joint restart retains its original killed law,
the common compact prefixes, and the exact Dirac-normalized likelihood at
every horizon. The canonical path segments read the original separated
pushes and upper Brownian drivers. -/
theorem exists_actualNonregularUnequalJointStartFullLaw_withPrefixes
    (z₀ : S) (z : NonregularUnequalStrictState I (n+1)) :
    let x : Xi := ⟨z.val.val.1,z.property.1,z.val.property.2.2.1⟩
    let y : StrictUnequalInitialFibre x := ⟨z.val.val.2,z.property.2⟩
    let μ := Measure.dirac y
    let Ix := Fin (n+2) ⊕ Fin (n+1)
    let P := constructedBrownianDriverMeasure Ix
    let D := constructedBrownianDriver Ix
    letI : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability Ix
    letI : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
    let Ξ := InitialProductSpace μ P
    let Pj := (μ.prod P).completion
    letI : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    let ℱj := initialProductCompleteFiltration μ P
      (driverVectorNaturalFiltration D (constructedCouplingDriver_measurable Ix))
    let ℱL := initialProductCompleteFiltration μ P
      (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => constructedCouplingDriver_measurable Ix (.inr i)))
    let B (i : Ix) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
    let X (i : Fin (n+2)) := B (.inl i)
    let Killed := actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
    ∃ (C : UnequalCouplingBasis Pj ℱj ℱL X a b x (fun ω => ω.1.val) Killed)
      (ν : Measure C(ℝ≥0,V)) (F : ∀ m : ℕ, Ξ → ContinuousPathHorizon.Segment V m),
      let Z := C.observation
      let W := reflectedPathValues Z C.lowerPush C.upperPush X
      let τ := C.lifetime
      let Q (t : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ (h ∘ liveYProjection) η t
      NonregularJointRestartRow a b z₀ z.val M ν ∧
      (∀ᵐ ω ∂Pj, Z 0 ω = z.val.val) ∧
      (∀ᵐ ω ∂Pj, liveCarrierPath z₀ Z 0 ω = z.val) ∧
      (∀ t : ℝ≥0, Q t = Pj.withDensity ({ω | (t : WithTop ℝ≥0) < τ ω}.indicator fun ω =>
        ((η t)⁻¹ / h (liveYProjection z.val)) * h (liveYProjection (liveCarrierPath z₀ Z t ω)))) ∧
      (∀ m : ℕ, Measurable[ℱj (m : ℝ≥0)] (F m)) ∧
      (∀ᵐ ω ∂Pj, ∀ m : ℕ, ((m : ℝ≥0) : WithTop ℝ≥0) < τ ω →
        ∀ t : Iic (m : ℝ≥0), F m ω t = W t ω) ∧
      (∀ m, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (F m)) ∧
      (∀ m : ℕ, IsProbabilityMeasure (Q m) ∧
        BrownianVectorTilt Pj (Q m) X (initialDriverInput (D ∘ Sum.inr)) ℱj ∧
        (∀ᵐ ω ∂Q m, ((m : ℝ≥0) : WithTop ℝ≥0) < τ ω)) ∧
      ∃ (hB : ∀ i, IsBrownianReal (B i) Pj)
        (hBa : ∀ i, StronglyAdapted ℱj (B i))
        (hInd : ∀ i s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱj s) Pj),
        Nonempty (TwoLevelInteriorPrefixData Pj ℱj
          (fun i => B (.inl i)) (fun i => hB (.inl i)) (fun i => hBa (.inl i)) (fun i => hInd (.inl i))
          (fun i => B (.inr i)) (fun i => hB (.inr i)) (fun i => hBa (.inr i)) (fun i => hInd (.inr i))
          a b I c (InterlacingWallIndices.unequal (n+1)) Z C.lowerPush C.upperPush τ) := by
  intro x y μ Ix P D Ξ Pj ℱj ℱL B X Killed
  let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability Ix
  let : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  obtain ⟨C,ν,F,hν,hSDER,hVInd,hBB,hBY,hInterlacing,hF,hFPath,hLaw,hHorizon,hJPhys,hInitJ,
    ⟨U,hUm,hUK,hULaw⟩,hPrefix⟩ :=
    actualFellerUnequalJointContinuousCoupling_nonregular_BC F₀ G₀ R hNull hc hk P D
      (constructedBrownianDrivers_contract Ix).1 (constructedCouplingDriver_measurable Ix)
      (constructedBrownianDrivers_iIndepFun_paths Ix)
      x rate h μ z₀ hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen
  let : IsProbabilityMeasure ν := hν
  let Obs (t : ℝ≥0) (p : C(ℝ≥0,V)) := observationIn z₀ id (p t).1
  have hSm : MeasurableSet (Sset : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hPhysical : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Sset :=
    hJPhys.mono fun f hf t => hf t ▸ (Obs t f).property
  have hInit : ν.map (Obs 0) = Measure.dirac z.val := by
    change ν.map (fun p : C(ℝ≥0,V) => observationIn z₀ (fun v : V => v.1) (p 0)) = _
    rw [hInitJ,unequalLiveCarrierPath_initial_map_of_product R.isOpen R.ordConnected x z₀ μ P
      C.observation C.initial]
    let pair : StrictUnequalInitialFibre x → S := StrictUnequalInitialFibre.pair R.ordConnected
    have hMap : μ.map pair = Measure.dirac (pair y) := Measure.map_dirac y
    exact hMap.trans (congrArg Measure.dirac (show pair y = z.val from Subtype.ext rfl))
  have hU : U = M := jointTransitionFamilies_eq_of_kernels fun s t => hUK s t
  have hJoint := hasMarkovFiniteDimensionalLaws_of_natural_markov ν (Obs) hUm U hULaw
  rw [hInit,hU] at hJoint
  have hAtZero : ∀ᵐ p ∂ν, (p 0).1 = z.val.val := by
    have hz : ∀ᵐ q ∂(Measure.dirac z.val : Measure S), q = z.val := by simp [ae_dirac_eq]
    filter_upwards [ae_of_ae_map (hUm 0).aemeasurable (hInit.symm ▸ hz),hJPhys] with p hp hphys
    exact (hphys 0).symm.trans (congrArg Subtype.val hp)
  have hInitFactor : ∀ᵐ ω : Ξ ∂Pj, ω.1 = y := by
    have hDirac : ∀ᵐ p ∂μ, p = y := by simp [μ,ae_dirac_eq]
    have hLaw := initialProductCompleteFiltration_initial_hasLaw μ P
    exact ae_of_ae_map hLaw.aemeasurable (hLaw.map_eq.symm ▸ hDirac)
  have hUntransformedInit : ∀ᵐ ω ∂Pj, C.observation 0 ω = z.val.val :=
    hInitFactor.mono fun ω hω => by rw [C.initial ω,hω]
  have hInitCarrier : ∀ᵐ ω ∂Pj, liveCarrierPath z₀ C.observation 0 ω = z.val := by
    filter_upwards [hUntransformedInit] with ω hω
    have hMem : C.observation (0 : ℝ).toNNReal ω ∈ Sset := by
      rw [Real.toNNReal_zero,hω]
      exact z.val.property
    apply Subtype.ext
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hMem,Real.toNNReal_zero,hω]
  have hDensity (t : ℝ≥0) :
      nnrealKilledRandomInitialDoobMeasure Pj z₀ C.observation C.lifetime (h ∘ liveYProjection) η t =
      Pj.withDensity ({ω | (t : WithTop ℝ≥0) < C.lifetime ω}.indicator fun ω =>
        ((η t)⁻¹ / h (liveYProjection z.val)) * h (liveYProjection (liveCarrierPath z₀ C.observation t ω))) := by
    unfold nnrealKilledRandomInitialDoobMeasure
    apply withDensity_congr_ae
    filter_upwards [hInitCarrier] with ω hω
    by_cases hs : ω ∈ {ω | (t : WithTop ℝ≥0) < C.lifetime ω}
    · simp only [indicator_of_mem hs,Function.comp_apply,hω]
    · simp only [indicator_of_notMem hs]
  refine ⟨C,ν,F,⟨hν,hSDER,hVInd,hBB,hBY,hPhysical,hAtZero,hJoint,?_⟩,
    hUntransformedInit,hInitCarrier,hDensity,hF,hFPath,hLaw,hHorizon,hPrefix⟩
  intro t ht i j
  have hEval : ν.map (Obs t) = (M).kernel 0 t ∘ₘ Measure.dirac z.val := by
    simpa [markovCylinder, markovFiniteObservationKernel, markovTimePairs, markovLastTime, observedChain]
      using hJoint [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
  have he : (M).kernel 0 t =
      actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper t (η t) h := by
    simp only [actualNonregularJointDoobTransitionFamily, OneWallRegularTwoLevelStage.elapsedTransitionFamily,
      tsub_zero]
  have ha := actualUnequalFellerYDoobKernel_mixture_ae_unequalCrossCoordinates
    F₀ G₀ R hNull hc hk hv hLower hUpper ht rate h hh (Measure.dirac z.val) i j
  rw [he] at hEval
  filter_upwards [ae_of_ae_map (hUm t).aemeasurable (hEval.symm ▸ ha),hJPhys] with p hp hpJ
  change (observationIn z₀ (fun v : V => v.1) (p t)).val.1 i ≠
    (observationIn z₀ (fun v : V => v.1) (p t)).val.2 j at hp
  rw [hpJ t] at hp
  exact hp

include hyb hh hPos hEigen in
/-- At a deterministic strict joint start, the original reflected equations
give a continuous row of the actual joint Doob transition family. -/
theorem exists_actualNonregularUnequalJointStartFullLaw
    (z₀ : S) (z : NonregularUnequalStrictState I (n+1)) :
    ∃ ν : Measure C(ℝ≥0,V), NonregularJointRestartRow a b z₀ z.val M ν := by
  obtain ⟨_,ν,_,hRow,_⟩ := exists_actualNonregularUnequalJointStartFullLaw_withPrefixes
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen z₀ z
  exact ⟨ν,hRow⟩

include hyb hh hPos hEigen in
/-- The deterministic strict joint-start laws form a Markov kernel of the full
path with the original upper drivers and both regulators. -/
theorem exists_actualNonregularUnequalJointStartFullKernel
    (z₀ : S) :
    ∃ Q : Kernel (NonregularUnequalStrictState I (n+1)) C(ℝ≥0,V), IsMarkovKernel Q ∧
      ∀ z, NonregularJointRestartRow a b z₀ z.val M (Q z) := by
  let A := NonregularUnequalStrictState I (n+1)
  choose ν hν using fun z : A =>
    exists_actualNonregularUnequalJointStartFullLaw F₀ G₀ R hNull hc hk rate h
      hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen z₀ z
  let (z : A) : IsProbabilityMeasure (ν z) := (hν z).probability
  let obs := canonicalReflectedPositions (ι := Fin (n+2)) (κ := Fin (n+1))
  have hm : Measurable obs := measurable_canonicalReflectedPositions
  let μ (z : A) := (ν z).map obs
  let (z : A) : IsProbabilityMeasure (μ z) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 (hν z).probability
  let Λ := Kernel.deterministic (Subtype.val : A → S) measurable_subtype_coe
  have hSm : MeasurableSet (Sset : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hMuPhys (z : A) (t : ℝ≥0) : ∀ᵐ (p : C(ℝ≥0,Pair)) ∂μ z, p t ∈ Sset :=
    (ae_map_iff hm.aemeasurable ((ContinuousMap.measurable_eval t) hSm)).2
      ((hν z).physical.mono fun p hp => hp t)
  have hMuLaw (z : A) :
      HasMarkovFiniteDimensionalLaws (μ z) (fun t p => observationIn z₀ id (p t)) (Λ z) M :=
    (hν z).jointFDD.map_base obs hm
      (fun t => (measurable_observationIn hSm z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t))
      (fun t => (measurable_observationIn hSm z₀ measurable_id).comp (ContinuousMap.measurable_eval t))
      (fun _ _ => rfl)
  have hMu : Measurable μ := measurable_continuousPathLaw_of_initialKernel hSm z₀ μ Λ M hMuPhys hMuLaw
  have hMeas : Measurable ν := measurable_canonicalReflectedLaw_of_position_law R
    (InterlacingWallIndices.unequal (n+1)) ν (fun z => (hν z).sder)
    (fun z => (hν z).physical.mono fun _ hf t => (hf t).2.1) (fun z => (hν z).noContact) hMu
  let Q : Kernel A C(ℝ≥0,V) := ⟨ν,hMeas⟩
  exact ⟨Q,⟨fun z => (hν z).probability⟩,hν⟩

include hyb hh hPos hEigen in
/-- Extend the strict joint-start kernel to all live states. The rows
indexed by strict states retain their actual deterministic initial value.
All other rows use the genuine law of a fixed strict fallback state. -/
theorem exists_actualNonregularUnequalJointStartFullKernel_total
    (z₀ : S) (zFallback : NonregularUnequalStrictState I (n+1)) :
    ∃ Q : Kernel S C(ℝ≥0,V), IsMarkovKernel Q ∧
      (∀ z ∈ nonregularUnequalStrictStates I (n+1), NonregularJointRestartRow a b z₀ z M (Q z)) ∧
      (∀ z, ∃ w : NonregularUnequalStrictState I (n+1), NonregularJointRestartRow a b z₀ w.val M (Q z)) := by
  classical
  let A := NonregularUnequalStrictState I (n+1)
  obtain ⟨Q,hQ,hRow⟩ := exists_actualNonregularUnequalJointStartFullKernel F₀ G₀ R hNull hc hk rate h
    hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen z₀
  let : IsMarkovKernel Q := hQ
  let pick (z : S) : A :=
    if hz : z ∈ nonregularUnequalStrictStates I (n+1) then ⟨z,hz⟩ else zFallback
  have hPick : Measurable pick :=
    (measurable_id : Measurable (id : A → A)).dite measurable_const
      (measurableSet_nonregularUnequalStrictStates I (n+1))
  let Q' := Q.comap pick hPick
  refine ⟨Q',inferInstance,?_,fun z => ⟨pick z,hRow (pick z)⟩⟩
  intro z hz
  rw [show Q' z = Q (pick z) from rfl, show pick z = ⟨z,hz⟩ by exact dite_eq_left hz]
  exact hRow ⟨z,hz⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
