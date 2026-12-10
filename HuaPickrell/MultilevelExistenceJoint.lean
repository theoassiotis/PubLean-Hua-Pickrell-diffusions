module

public import HuaPickrell.MultilevelExistenceJointLink
public import HuaPickrell.MultilevelContactTransportJoint
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalNonregularOnBasis

/-! Retain the full canonical adjacent-pair law of the original
Hua–Pickrell rows, including each original push and driver. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Multilevel
  InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

/-- The actual path law of a consecutive pair, with the genuine joint
Markov transition family and both individual reflection regulators. -/
structure HPAdjacentCanonicalLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℂ) (n : ℕ)
    (B : Fin (n+2) → Time → Ω → ℝ)
    (X : Time → Ω → GTPhysicalRow (n+1)) (Y : Time → Ω → GTPhysicalRow n)
    (LP UP : Time → Ω → GTPhysicalRow (n+1))
    (ν : Measure (GTInteriorRow whole (n+1))) (z₀ : UnequalInitialLive whole (n+1))
    (J : MarkovTransitionFamily (UnequalInitialLive whole (n+1))) where
  bundle : Ω → GTAdjacentBundle n
  measurable_bundle : Measurable bundle
  readout : ∀ᵐ ω ∂μ, ∀ t,
    bundle ω t = reflectedPathValues (fun r v => (X r v, Y r v)) LP UP B t ω
  sder :
    letI : IsProbabilityMeasure (μ.map bundle) :=
      (Measure.isProbabilityMeasure_map_iff measurable_bundle.aemeasurable).mpr inferInstance
    HasCanonicalReflectedSDER (μ.map bundle) a (drift s (n+2)) whole
      (InterlacingWallIndices.unequal (n+1))
  jointFDD : HasMarkovFiniteDimensionalLaws (μ.map bundle)
    (fun t p => observationIn z₀ id (p t).1) (hpJointFibreLink s n ∘ₘ ν) J
  physical : ∀ᵐ p ∂μ.map bundle, ∀ t,
    (p t).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) whole whole
  rows_strict : ∀ᵐ p ∂μ.map bundle, ∀ t, StrictMono (p t).1.1 ∧ StrictMono (p t).1.2

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : Time → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration Time m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ r ω) inferInstance) (ℱ₀ r) P₀}
  {E : ScalarInteriorExhaustion whole 0}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {n : ℕ}
  {B : Fin (n+2) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) μ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i r ω) inferInstance) (ℱ r) μ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- The original upper equation on the original continuous lower path
has the exact nonregular joint Doob law, retaining its two original pushes. -/
theorem hp_constructed_upper_canonical_joint
    (hNull : ∀ A : Set Ω₀, P₀ A = 0 → MeasurableSet[ℱ₀ 0] A)
    (s : ℂ)
    (F₀ : LifetimeScalarKernelFamily a (drift s (n+2)) E hB₀ ℱ₀ hBa₀ hind₀)
    (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB₀ ℱ₀ hBa₀ hind₀)
    (z : ∀ j, GTInteriorRow whole j) (ξ : ∀ j, Ω → GTInteriorRow whole j)
    (noise : ∀ j, Ω → GTPhysicalPath j) (L : GTLiveReferenceRow μ ℱ n)
    (hInput : GTAdjacentInput isOpen_univ z ξ (hpPhysicalTransitions s)
      (fun j => hpLowerLink s (j+1)) noise n L)
    (U : GTConstructedUpper (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      (rowCoefficients s n) (ξ (n+1)) L)
    (hLower : ∀ᵐ ω ∂μ, ∀ t, L.path t ω ∈ (interiorStrictChamber whole (n+1) : Set _))
    (hDrivers : iIndepFun (fun i ω t => B i t ω) μ)
    (hDriverRead : ∀ᵐ ω ∂μ, ∀ t i, noise (n+1) ω t i = B i t ω)
    (z₀ : UnequalInitialLive whole (n+1)) :
    Nonempty (HPAdjacentCanonicalLaw μ s n B U.ref.path L.path U.ref.lowerPush U.ref.upperPush
      (μ.map (ξ (n+1))) z₀ (hpJointTransitions hNull s n F₀ G₀)) := by
  classical
  let R := hp_fibre_regular s (n+2)
  let C := rowCoefficients s n
  let r := rowRegularity s n
  let K := hpPhysicalTransitions s
  let Link := fun j => hpLowerLink s (j+1)
  let h := physicalLowerWeight s (n+1)
  let D := hpNonregularSourceData hNull s n E F₀ G₀
  let J := hpJointTransitions hNull s n F₀ G₀
  let w := InterlacingWallIndices.unequal (n+1)
  have hS (T : Time) : Nonempty (MultilevelOriginalRowPrefix μ B hB ℱ hBa hind
      sigma (drift s (n+2)) w none none U.ref.path L.path U.ref.lowerPush U.ref.upperPush
      (fun _ => T)) := U.equation (fun _ => T)
  obtain ⟨F, hF, hRead, hSDER⟩ := exists_canonicalReflectedSDER_of_originalRow R hS
    U.ref.adapted L.adapted U.lowerPush_adapted U.upperPush_adapted U.ref.continuous L.continuous
    U.lowerPush_continuous U.upperPush_continuous U.domain
  let : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hCI := gtCanonicalAdjacentInput_of_original isOpen_univ z ξ K Link noise L hInput
    U.ref.path U.ref.lowerPush U.ref.upperPush B F hF hRead U.initial
    (hDriverRead.mono fun _ he t => funext (he t)) hDrivers
  have hInit := ae_canonicalOriginalRow_initial_interior hF hRead isOpen_univ
    (U.initial.mono fun ω he => he.symm ▸ (ξ (n+1) ω).property)
  have hY := ae_canonicalOriginalRow_lower_interior hF hRead isOpen_univ hLower
  have hInc := ae_canonicalOriginalRow_incidence hF hRead (ae_originalRow_unequalInterlaces hS)
  have hfwd := hCI.forward
  change HasCondDistrib _ _ (hpLowerLink s (n+1)) _ at hfwd
  rw [← hpJointFibreLink_map_lower] at hfwd
  have hWeight := measurable_physicalLowerWeight s (n+1)
  have hNormal := hpFibreNormalizer_pos_finite s (n+1)
  obtain ⟨κ, hκ, hPath, hLowerFDD⟩ := normalizedUnequal_lowerPath_markovFDD_of_gibbs R r.c_mem h
    (μ.map F) gtCanonicalLowerPath measurable_gtCanonicalLowerPath (gtCanonicalUpperInitial (z (n+1)))
    (z n) (K n) hWeight hNormal hCI.lower_markov
    (gtAdjacentReverse (μ := μ) isOpen_univ z ξ Link n) hfwd hCI.reverse
  let _ := hκ
  obtain ⟨hFD, hXi⟩ := canonicalUnequalDoob_randomUpper_markovFDD_of_nonregular_BC
    F₀ G₀ R hNull r.c_mem r.k_pos (eigenvalue s (n+2)) h r.v_mem
    (r.lower_inaccessible rfl) (r.upper_inaccessible rfl) C.L D.dualL C.K C.drift_lipschitz
    D.dual_drift_lipschitz C.modulus C.noise_le hWeight D.lower_weight_pos_fin D.lower_eigen hNormal
    (μ.map F) hSDER (z (n+1)) (z n) z₀ hInit hY hInc κ hPath hCI.fresh hCI.independent
    (K n) J D.lower_kernel (fun _ _ => rfl) hLowerFDD
  have hInitialLaw : (μ.map F).map (gtCanonicalUpperInitial (z (n+1))) = μ.map (ξ (n+1)) := by
    rw [Measure.map_map (measurable_gtCanonicalUpperInitial isOpen_univ _) hF]
    exact Measure.map_congr hCI.label
  refine ⟨⟨F, hF, hRead, hSDER, ?_, ?_, ?_⟩⟩
  · rw [← hInitialLaw]
    exact hFD
  · filter_upwards [hXi, hY, hInc] with f hx hy hi t
    exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _ (hi t).1 (hi t).2,
      (hy t).1, (hx t).2, (hy t).2⟩
  · filter_upwards [hXi, hY] with f hx hy t
    exact ⟨(hx t).1, (hy t).1⟩

end HuaPickrell.Multilevel
