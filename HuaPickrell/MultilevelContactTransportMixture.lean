module

public import HuaPickrell.MultilevelContactTransportRestart
public import HuaPickrell.MultilevelRawContactMixture
public import HuaPickrell.MultilevelContactLawCanonical
public import InterlacingDiffusions.Stochastic.CanonicalSDERMixture
import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictSupport

/-! Transfer strict joint-start occupation identities to any canonical law
of the same Hua–Pickrell joint transitions with strict initial support. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open HuaPickrell.ContactLocalTime

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)
local notation "State" n => UnequalInitialLive whole (n+1)
local notation "StrictState" n => NonregularUnequalStrictState whole (n+1)
local notation "Values" n => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" n => C(Time, Values n)
local notation "Pair" n => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Phys" n => interlacingLiveSet (unequalInitialWeak (n+1)) whole whole

private theorem measurableSet_allTime_strictLower (n : ℕ) :
    MeasurableSet {p : Path n | ∀ t : Time, StrictMono (p t).1.2} := by
  let S : Set (Fin (n+1) → ℝ) := {x | StrictMono x}
  have hS : IsOpen S := InterlacingDiffusions.isOpen_strictChamber (n+1)
  have hM (m : ℕ) : MeasurableSet {p : Path n | ∀ t : Iic (m : Time), StrictMono (p t).1.2} := by
    let X : Iic (m : Time) → (Path n) → Fin (n+1) → ℝ := fun t p => (p t).1.2
    have hX (t : Iic (m : Time)) : Measurable (X t) :=
      measurable_snd.comp (measurable_fst.comp (ContinuousMap.measurable_eval (t : Time)))
    have hC (p : Path n) : Continuous (fun t => X t p) :=
      continuous_snd.comp (continuous_fst.comp (p.continuous.comp continuous_subtype_val))
    let _ : CompactSpace (Iic (m : Time)) := isCompact_iff_compactSpace.mp (isCompact_horizon m)
    let _ : Nonempty (Iic (m : Time)) := ⟨⟨0, show (0 : Time) ≤ (m : Time) from bot_le⟩⟩
    exact measurableSet_forall_mem_open_of_continuous_paths X hX hC hS
  have he : {p : Path n | ∀ t : Time, StrictMono (p t).1.2} =
      ⋂ m : ℕ, {p : Path n | ∀ t : Iic (m : Time), StrictMono (p t).1.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h m t => h t, fun h t => h (⌈t⌉₊) ⟨t, Nat.le_ceil _⟩⟩
  rw [he]
  exact MeasurableSet.iInter hM

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time m}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B r ω) inferInstance) (ℱ r) P}
  {E : ScalarInteriorExhaustion whole 0}

/-- Construct the exact Markov kernel of the joint-start reflected laws
for the literal Hua–Pickrell joint transition family. -/
theorem exists_hpJointRestartKernel
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (s : ℂ) (n : ℕ)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB ℱ hBa hind)
    (z₀ : State n) :
    ∃ Q : Kernel (StrictState n) (Path n), IsMarkovKernel Q ∧ ∀ z,
      NonregularJointRestartRow a (drift s (n+2)) z₀ z.val (hpJointTransitions hNull s n F G) (Q z) := by
  let r := rowRegularity s n
  let C := rowCoefficients s n
  let H := hpNonregularSourceData hNull s n E F G
  exact exists_actualNonregularUnequalJointStartFullKernel F G (hp_fibre_regular s (n+2))
    hNull r.c_mem r.k_pos (eigenvalue s (n+2)) (physicalLowerWeight s (n+1)) r.v_mem
    (r.lower_inaccessible rfl) (r.upper_inaccessible rfl) C.L H.dualL C.K
    C.drift_lipschitz H.dual_drift_lipschitz C.modulus C.noise_le
    H.lower_weight_measurable H.lower_weight_pos_fin H.lower_eigen z₀

/-- The joint finite-dimensional laws and the original reflected equations
identify the whole canonical law as the mixture of strict restart rows. -/
theorem hpJointFDD_eq_restartMixture
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (s : ℂ) (n : ℕ)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB ℱ hBa hind)
    (z₀ : State n) (η₀ : Measure (State n)) [IsProbabilityMeasure η₀]
    (hInit : ∀ᵐ z ∂η₀, z ∈ nonregularUnequalStrictStates whole (n+1))
    (ν : Measure (Path n)) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalReflectedSDER ν a (drift s (n+2)) whole (InterlacingWallIndices.unequal (n+1)))
    (hPhysical : ∀ᵐ p ∂ν, ∀ t : Time, (p t).1 ∈ Phys n)
    (hFDD : HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn z₀ id (p t).1)
      η₀ (hpJointTransitions hNull s n F G))
    : ∃ (ξ : Measure (StrictState n)) (Q : Kernel (StrictState n) (Path n)),
        IsProbabilityMeasure ξ ∧ IsMarkovKernel Q ∧ ν = Q ∘ₘ ξ ∧
        ∀ z, NonregularJointRestartRow a (drift s (n+2)) z₀ z.val
          (hpJointTransitions hNull s n F G) (Q z) := by
  let R := hp_fibre_regular s (n+2)
  let M := hpJointTransitions hNull s n F G
  let inc : (StrictState n) → State n := Subtype.val
  let ξ := η₀.comap inc
  have hξ : ξ.map inc = η₀ :=
    (map_comap_subtype_coe (measurableSet_nonregularUnequalStrictStates whole (n+1)) η₀).trans
      (Measure.restrict_eq_self_of_ae_mem hInit)
  let _ : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 (hξ.symm ▸ inferInstance)
  obtain ⟨Q, hQ, hRow⟩ := exists_hpJointRestartKernel hNull s n F G z₀
  let _ : IsMarkovKernel Q := hQ
  let μ := Q ∘ₘ ξ
  have hMixSDER : HasCanonicalReflectedSDER μ a (drift s (n+2)) whole (InterlacingWallIndices.unequal (n+1)) :=
    hasCanonicalReflectedSDER_mixture R _ ξ Q (fun z => (hRow z).sder)
  have hS : MeasurableSet (Phys n : Set (Pair n)) :=
    interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let pos := canonicalReflectedPositions (ι := Fin (n+2)) (κ := Fin (n+1))
  have hm : Measurable pos := measurable_canonicalReflectedPositions
  let obs (t : Time) (p : C(Time, Pair n)) := observationIn z₀ id (p t)
  have hObs (t : Time) : Measurable (obs t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hObs' (t : Time) : Measurable (fun p : Path n => observationIn z₀ id (p t).1) :=
    (measurable_observationIn hS z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hPhysMix (t : Time) : ∀ᵐ p ∂μ, (p t).1 ∈ Phys n :=
    Measure.ae_comp_of_ae_ae
      ((measurable_fst.comp (ContinuousMap.measurable_eval t)) hS)
      (Eventually.of_forall fun z => (hRow z).physical.mono fun p hp => hp t)
  have hPhysPos {η : Measure (Path n)} (t : Time) (hη : ∀ᵐ p ∂η, (p t).1 ∈ Phys n) :
      (fun p => (obs t p).val) =ᵐ[η.map pos] fun p => p t := by
    have he : MeasurableSet {p : C(Time, Pair n) | (obs t p).val = p t} :=
      measurableSet_eq_fun (measurable_subtype_coe.comp (hObs t)) (ContinuousMap.measurable_eval t)
    exact (ae_map_iff hm.aemeasurable he).2 (hη.mono fun p hp => observationIn_coe_of_mem z₀ id _ hp)
  let Qpos := Q.map pos
  let (z : StrictState n) : IsProbabilityMeasure (Qpos z) := by
    rw [show Qpos z = (Q z).map pos from Kernel.map_apply Q hm z]
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hRowsFDD (z : StrictState n) :
      HasMarkovFiniteDimensionalLaws (Qpos z) obs (Measure.dirac (inc z)) M := by
    rw [show Qpos z = (Q z).map pos from Kernel.map_apply Q hm z]
    exact (hRow z).jointFDD.map_base pos hm hObs' hObs (fun _ _ => rfl)
  have hMixFDD : HasMarkovFiniteDimensionalLaws (μ.map pos) obs η₀ M := by
    rw [Measure.map_comp _ _ hm, ← hξ]
    exact continuousPath_mixture_markovFDD hS z₀ Qpos inc measurable_subtype_coe M Qpos.measurable hRowsFDD ξ
  let _ : IsProbabilityMeasure (ν.map pos) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (μ.map pos) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hPos : ν.map pos = μ.map pos :=
    measure_eq_of_common_markovFDD_readout _ _ obs obs hObs hObs Subtype.val measurable_subtype_coe
      (fun t => hPhysPos t (hPhysical.mono fun p hp => hp t)) (fun t => hPhysPos t (hPhysMix t))
      η₀ M (hFDD.map_base pos hm hObs' hObs (fun _ _ => rfl)) hMixFDD
  have hMixStrict : ∀ᵐ p ∂μ, ∀ t : Time, StrictMono (p t).1.2 :=
    Measure.ae_comp_of_ae_ae (measurableSet_allTime_strictLower n)
      (Eventually.of_forall fun z => (hRow z).physical.mono fun p hp t => (hp t).2.1)
  have hNoMix (t : Time) (ht : 0 < t) (i : Fin (n+2)) (k : Fin (n+1)) :
      ∀ᵐ p ∂μ, (p t).1.1 i ≠ (p t).1.2 k :=
    Measure.ae_comp_of_ae_ae ((measurableSet_eq_fun
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))))
      ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))))).compl)
      (Eventually.of_forall fun z => (hRow z).noContact t ht i k)
  have hNo (t : Time) (ht : 0 < t) (i : Fin (n+2)) (k : Fin (n+1)) :
      ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 k := by
    have hs : MeasurableSet {p : C(Time, Pair n) | (p t).1 i ≠ (p t).2 k} :=
      (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))
        ((measurable_pi_apply k).comp (measurable_snd.comp (ContinuousMap.measurable_eval t)))).compl
    apply (ae_map_iff hm.aemeasurable hs).mp
    rw [hPos]
    exact (ae_map_iff hm.aemeasurable hs).mpr (hNoMix t ht i k)
  have he : ν = μ := canonicalReflectedSDER_law_eq_of_position_law R _ ν μ hSDER hMixSDER
    (hPhysical.mono fun p hp t => (hp t).2.1) hMixStrict hNo hNoMix hPos
  exact ⟨ξ, Q, inferInstance, hQ, he, hRow⟩

/-- The exact smooth contact limit on a canonical law with the same initial
joint distribution and finite-dimensional laws. -/
theorem canonicalContactOccupation_limit_of_hpJointFDD
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (s : ℂ) (n : ℕ)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB ℱ hBa hind)
    (z₀ : State n) (η₀ : Measure (State n)) [IsProbabilityMeasure η₀]
    (hInit : ∀ᵐ z ∂η₀, z ∈ nonregularUnequalStrictStates whole (n+1))
    (ν : Measure (Path n)) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalReflectedSDER ν a (drift s (n+2)) whole (InterlacingWallIndices.unequal (n+1)))
    (hPhysical : ∀ᵐ p ∂ν, ∀ t : Time, (p t).1 ∈ Phys n)
    (hFDD : HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn z₀ id (p t).1)
      η₀ (hpJointTransitions hNull s n F G))
    (T : Time) (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = some k) :
    TendstoInMeasure ν (canonicalContactOccupation a (fun _ => T) i k) atTop
      (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) := by
  obtain ⟨ξ, Q, hξ, hQ, he, hRow⟩ := hpJointFDD_eq_restartMixture hNull s n F G z₀ η₀ hInit ν
    hSDER hPhysical hFDD
  let _ : IsProbabilityMeasure ξ := hξ
  let _ : IsMarkovKernel Q := hQ
  rw [he]
  exact canonicalContactOccupation_limit_of_markovKernel_comp ξ Q a (by unfold a; fun_prop)
    (fun _ => T) measurable_const i k lower
    (Eventually.of_forall fun z => hpJointRestart_contactOccupation hNull s n F G z₀ z (Q z)
      (hRow z) T i k lower hw)

/-- The exact normalized one-sided occupation window on a canonical law
with the same initial joint distribution and finite-dimensional laws. -/
theorem canonicalRightOccupation_limit_of_hpJointFDD
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (s : ℂ) (n : ℕ)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB ℱ hBa hind)
    (z₀ : State n) (η₀ : Measure (State n)) [IsProbabilityMeasure η₀]
    (hInit : ∀ᵐ z ∂η₀, z ∈ nonregularUnequalStrictStates whole (n+1))
    (ν : Measure (Path n)) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalReflectedSDER ν a (drift s (n+2)) whole (InterlacingWallIndices.unequal (n+1)))
    (hPhysical : ∀ᵐ p ∂ν, ∀ t : Time, (p t).1 ∈ Phys n)
    (hFDD : HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn z₀ id (p t).1)
      η₀ (hpJointTransitions hNull s n F G))
    (T : Time) (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = some k) :
    TendstoInMeasure ν (fun m => canonicalRightOccupation a (fun _ => T) i k lower (width m)) atTop
      (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) := by
  obtain ⟨ξ, Q, hξ, hQ, he, hRow⟩ := hpJointFDD_eq_restartMixture hNull s n F G z₀ η₀ hInit ν
    hSDER hPhysical hFDD
  let _ : IsProbabilityMeasure ξ := hξ
  let _ : IsMarkovKernel Q := hQ
  rw [he]
  exact tendstoInMeasure_markovKernel_comp ξ Q
    (fun m => canonicalRightOccupation a (fun _ => T) i k lower (width m))
    (fun m => measurable_canonicalRightOccupation a (by unfold a; fun_prop) _ measurable_const i k lower (width m))
    (fun p => 2 * canonicalContactPush lower (fun _ => T) i p)
    (measurable_const.mul (measurable_canonicalContactPush lower _ measurable_const i))
    (Eventually.of_forall fun z => hpJointRestart_rightOccupation hNull s n F G z₀ z (Q z)
      (hRow z) T i k lower hw)

end HuaPickrell.Multilevel
