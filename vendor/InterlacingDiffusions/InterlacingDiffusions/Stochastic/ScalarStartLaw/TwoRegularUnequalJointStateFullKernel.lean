module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalJointStateRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobPositionKernel
public import InterlacingDiffusions.Stochastic.TwoRegularCanonicalPushReadout

/-! The strict joint starts of the actual two-wall Doob process form a
Borel kernel of full reflected equations, including the original noise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw ContinuousPathHorizon ScalarTwoRegularSiegmundFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (rate : ℝ)
  (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞)

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "η" => fellerDoobEigenvalue rate
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := E)) hNull₀ hc
  (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Qh" => F₀.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull₀ Lb hb R G hc

/-- A strict joint restart row carries the exact physical equations and
the full joint finite-dimensional laws with its original initial pair. -/
structure TwoRegularUnequalJointRestartRow {l u : ℝ} {n : ℕ}
    (a b : ℝ → ℝ) (z₀ z : twoRegularUnequalBlockLiveSet l u (n+1))
    (M : MarkovTransitionFamily (twoRegularUnequalBlockLiveSet l u (n+1)))
    (ν : Measure C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))) : Prop where
  probability : IsProbabilityMeasure ν
  sder : letI := probability
    HasCanonicalTwoRegularReflectedSDER ν a b l u (InterlacingWallIndices.unequal (n+1))
  vectorIndependent : ∀ s t : ℝ≥0, s ≤ t → Indep
    (MeasurableSpace.comap (fun p : C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1))) =>
      (p t).2.2.2-(p s).2.2.2) inferInstance) (canonicalFiltration s) ν
  driversIndependent : iIndepFun (fun (i : Fin (n+2))
    (p : C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))) => (canonicalReflectedDriver i).comp p) ν
  lowerIndependent : IndepFun (fun p : C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1))) =>
    canonicalReflectedDriverVector.comp p) (fun p => canonicalReflectedLowerRow.comp p) ν
  physical : ∀ᵐ p ∂ν, ∀ t : ℝ≥0, (p t).1 ∈ twoRegularUnequalBlockLiveSet l u (n+1)
  initial : ∀ᵐ p ∂ν, (p 0).1 = z.val
  jointFDD : HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn z₀ id (p t).1) (Measure.dirac z) M
  noContact : ∀ t : ℝ≥0, 0 < t → ∀ (i : Fin (n+2)) (j : Fin (n+1)),
    ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j
  noWall : ∀ t : ℝ≥0, 0 < t → ∀ (i : Fin (n+2)),
    ∀ᵐ p ∂ν, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u

include hB hBm hBi Dₗ Dᵤ hρ hNoise in
/-- Lift the actual Borel position kernel on the strict starting states
to the original two-wall paths, with both pushes and every upper driver. -/
theorem exists_actualTwoRegularUnequalJointStartFullKernel
    (z₀ : Live) (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    ∃ (M : MarkovTransitionFamily Live)
      (Q : Kernel ↥(twoRegularUnequalStrictStates l u n) Path), IsMarkovKernel Q ∧
      (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
      ∀ z, TwoRegularUnequalJointRestartRow a b z₀ z.val M (Q z) := by
  classical
  let A := ↥(twoRegularUnequalStrictStates l u n)
  obtain ⟨K,M,hK,hMK,hKRows⟩ := TwoRegularJointStage.exists_actualTwoRegularUnequalDoobPositionKernel
    F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc z₀ h hh hPos η (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate) hEigen
  let : IsMarkovKernel K := hK
  have hM (s t : ℝ≥0) : M.kernel s t = Qh (t-s) (η (t-s)) h := hMK s t
  have hS : MeasurableSet (Live : Set Pair) :=
    measurableSet_twoRegularBlockLiveCarrier (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  have hRow (z : A) : ∃ ν : Measure Path, TwoRegularUnequalJointRestartRow a b z₀ z.val M ν := by
    obtain ⟨x,y,hz⟩ := exists_twoRegularStrictFibrePair_eq_of_mem z.property
    obtain ⟨_,ν,_,hν,hSDER,hVector,hDrivers,hLower,hLive,hInit,hNoContact,hNoWall,_,_,_,_,_,_,_,
      _,N,hN,hFDD⟩ := exists_actualTwoRegularUnequalJointStartFullLaw F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
        P B hB hBm hBi x rate h hρ hNoise y z₀ Ly hyb hh hPos hEigen
    have hNM : N = M := by
      have he : N.kernel = M.kernel := funext fun s => funext fun t => (hN s t).trans (hM s t).symm
      cases N
      generalize M = N₀ at *
      cases N₀
      cases he
      rfl
    rw [hNM,hz] at hFDD
    exact ⟨ν,hν,hSDER,hVector,hDrivers,hLower,hLive,
      hInit.mono (fun p hp => hp.trans (congrArg Subtype.val hz)),hFDD,hNoContact,hNoWall⟩
  choose ν hν using hRow
  let (z : A) : IsProbabilityMeasure (ν z) := (hν z).probability
  let read : Path → C(ℝ≥0,Pair) := canonicalReflectedPositions
  have hRead : Measurable read := measurable_canonicalReflectedPositions
  let O (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hMeasFull (t : ℝ≥0) : Measurable (fun p : Path => observationIn z₀ id (p t).1) :=
    (measurable_observationIn hS z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hPosition (z : A) : (ν z).map read = K z.val := by
    let Q := (ν z).map read
    let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
    have hQFDD : HasMarkovFiniteDimensionalLaws Q O (Measure.dirac z.val) M :=
      (hν z).jointFDD.map_base read hRead hMeasFull hO (fun _ _ => rfl)
    have hPphys (t : ℝ≥0) : ∀ᵐ p ∂Q, p t ∈ Live :=
      (ae_map_iff hRead.aemeasurable ((ContinuousMap.measurable_eval t) hS)).2
        ((hν z).physical.mono fun p hp => hp t)
    exact measure_eq_of_common_markovFDD_readout Q (K z.val) O O hO hO Subtype.val measurable_subtype_coe
      (fun t => (hPphys t).mono fun p hp => observationIn_coe_of_mem z₀ id (p t) hp)
      (fun t => (hKRows z.val).1.mono fun p hp => observationIn_coe_of_mem z₀ id (p t) (hp t))
      (Measure.dirac z.val) M hQFDD (hKRows z.val).2
  have hPos : Measurable (fun z : A => (ν z).map read) := by
    rw [funext hPosition]
    exact K.measurable.comp measurable_subtype_coe
  have hBorel : Measurable ν := measurable_twoRegularCanonicalReflectedLaw_of_position_law E hlu w ν
    (fun z => (hν z).sder) (fun z => (hν z).physical.mono fun _ hp t => ⟨(hp t).2.1,(hp t).2.2.2⟩)
    (fun z => (hν z).noContact) (fun z => (hν z).noWall) hPos
  let Q : Kernel A Path := ⟨ν,hBorel⟩
  exact ⟨M,Q,⟨fun z => (hν z).probability⟩,hM,hν⟩

include hB hBm hBi Dₗ Dᵤ hρ hNoise in
/-- Extend the genuine strict-start kernel over the entire live carrier
using a single actual strict row off the strict starting set. -/
theorem exists_actualTwoRegularUnequalJointStartFullKernel_total
    (z₀ : Live) (zRef : ↥(twoRegularUnequalStrictStates l u n))
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    ∃ (M : MarkovTransitionFamily Live) (Q : Kernel Live Path), IsMarkovKernel Q ∧
      (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
      (∀ z ∈ twoRegularUnequalStrictStates l u n, TwoRegularUnequalJointRestartRow a b z₀ z M (Q z)) ∧
      (∀ z, ∃ q : ↥(twoRegularUnequalStrictStates l u n),
        TwoRegularUnequalJointRestartRow a b z₀ q.val M (Q z)) := by
  classical
  let A := ↥(twoRegularUnequalStrictStates l u n)
  obtain ⟨M,Q,hQ,hM,hRow⟩ := exists_actualTwoRegularUnequalJointStartFullKernel
    F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc P B hB hBm hBi rate h hρ hNoise z₀ Ly hyb hh hPos hEigen
  let : IsMarkovKernel Q := hQ
  let pick (z : Live) : A := if hz : z ∈ twoRegularUnequalStrictStates l u n then ⟨z,hz⟩ else zRef
  have hPick : Measurable pick :=
    (measurable_id : Measurable (id : A → A)).dite measurable_const
      (measurableSet_twoRegularUnequalStrictStates l u n)
  let Q' := Q.comap pick hPick
  refine ⟨M,Q',inferInstance,hM,?_,fun z => ⟨pick z,hRow (pick z)⟩⟩
  intro z hz
  rw [show Q' z = Q (pick z) from rfl,show pick z = ⟨z,hz⟩ by exact dite_eq_left hz]
  exact hRow ⟨z,hz⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
