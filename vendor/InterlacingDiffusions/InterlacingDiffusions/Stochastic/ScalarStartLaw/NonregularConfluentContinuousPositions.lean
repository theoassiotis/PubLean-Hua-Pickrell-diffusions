module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularPositiveTimeEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeConfluentActualDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobRestartLocalization
public import InterlacingDiffusions.Stochastic.PositiveTimeRestartExit
public import InterlacingDiffusions.Stochastic.UnequalPositiveTimeCoincidence

/-! The actual nonregular unequal coupling has continuous positions
from an interior coincidence configuration. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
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

local notation "scalarDensity" => actualLifetimeRegularDensity F₀ R hNull hc hk

include hyb hh hPos hEigen hNorm in
/-- The positive-time joint law of Corollary 2.20, with the Appendix 6.2
determinant entrance, has an actual continuous position realization from
coincidence. Every positive-time tail retains the original reflected
restart law. The source fibre normalizer is assumed finite and positive. -/
theorem exists_nonregularUnequalDoob_continuousPositions_from_coincidence
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => scalarDensity t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H x)
    (z₀ : S) :
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) scalarDensity g rate x₀
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
    ∃ (κ : Kernel Xi C(ℝ≥0,Pair)) (Q : Measure C(ℝ≥0,Pair)),
      IsMarkovKernel κ ∧ IsProbabilityMeasure Q ∧
      (∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀))) ∧
      (∀ x, (∀ᵐ p ∂κ x, ∀ t : ℝ≥0, p t ∈ Sset) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn z₀ id (p t)) (Λ x) M) ∧
      (∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Sset) ∧
      (∀ t : PositiveTime, (Q.map puncture).map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val) ∧
      HasEntranceFiniteDimensionalLaws (Q.map puncture) (observe (observationIn z₀ id) z₀)
        (fun t => Λ ∘ₘ ν t) M := by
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
  obtain ⟨κ,joint,hκ,hJoint,hFDD,hGeom,hTails,hLaw⟩ :=
    exists_nonregularUnequalDoob_positiveTime_positions F₀ G₀ R hNull hc hk rate h hv hLower hUpper
      Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm z₀ ν hν hUEntrance
  let : IsMarkovKernel κ := hκ
  let : IsProbabilityMeasure joint := hJoint
  let read : C(Pair,Fin (n+2) → ℝ) := ⟨Prod.fst,continuous_fst⟩
  let Yobs (x : Xi) (t : ℝ≥0) (p : C(ℝ≥0,Pair)) : Xi := observationIn x Prod.fst (p t)
  have hYobs (x : Xi) (t : ℝ≥0) : StronglyMeasurable (Yobs x t) :=
    ((measurable_observationIn (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet
      x continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hRead (x : Xi) (t : ℝ≥0) : (fun p => (Yobs x t p).val) =ᵐ[κ x] fun p => read (p t) :=
    ((hFDD x).2.2.1).mono fun p hp => observationIn_coe_of_mem x Prod.fst (p t) (hp t)
  have hExit := lifetimeDoob_restartKernel_uniform_exit F₀ R hNull hc hk hb hyb hx₀
    g rate hg hW hgMeas hgPos hgEig κ read Yobs hYobs hRead U hK (fun x => (hFDD x).2.2.2)
  have hMap (t : ℝ≥0) (ht : 0 < t) :
      (ambientConfluentEntranceProbability ν x₀ hν t : Measure (Fin (n+2) → ℝ)) = (ν t).map Subtype.val := by
    ext A hA
    rw [ambientConfluentEntranceProbability_apply_pos ν x₀ hν ht hA,
      Measure.map_apply measurable_subtype_coe hA]
    rfl
  have hLim := ae_tendsto_zero_of_weak_concentration_and_kernel_exit joint κ ν hν
    (Subtype.val : Xi → Fin (n+2) → ℝ) measurable_subtype_coe read (fun _ => x₀)
    (ambientConfluentEntranceProbability ν x₀ hν) hMap hWeak hExit
    initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
    (fun j => hTails ⟨initialContactTime j,initialContactTime_pos j⟩)
  obtain ⟨Q,hQ,hQpos,hInit⟩ := exists_attach_unequal_coincidence x₀ joint
    (hGeom.mono fun p hp t => (hp t).1) hLim
  refine ⟨hν,κ,Q,hκ,hQ,hInit,fun x => ⟨(hFDD x).1,(hFDD x).2.1⟩,?_⟩
  rw [hQpos]
  exact ⟨hGeom,hTails,hLaw⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
