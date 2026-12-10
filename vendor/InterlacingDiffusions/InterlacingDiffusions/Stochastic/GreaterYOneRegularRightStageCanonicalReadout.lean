module

public import InterlacingDiffusions.Stochastic.CanonicalGreaterYInteriorCoupling

/-! Recover all canonical coupling laws, including the upper-history
posterior, from genuine joint chronological laws and kernel algebra. This
consumer is independent of the original SDE orientation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic
open ScalarStartLaw ContinuousPathHorizon

variable {I : Set ℝ} {m : ℕ} (hI : IsOpen I)
local notation "Row" => Fin m → ℝ
local notation "Pair" => (Fin m → ℝ) × (Fin (m+1) → ℝ)
local notation "Weak" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet Weak I I
local notation "Chamber" => interiorStrictChamber I m
local notation "Lower" => interiorStrictChamber I (m+1)
local notation "V" => ReflectedPathValues (Fin m) (Fin (m+1))
local notation "Path" => C(ℝ≥0,V)

include hI in
/-- Kernel conjugation plus transported joint FDD need no separate assumed
posterior: the complete upper-history conditional law follows afresh from
the actual link, intertwining and projection identities. -/
theorem hasCanonicalGreaterYInteriorCouplingLaws_of_jointFDD
    (ν : Measure Path) [IsProbabilityMeasure ν] (z₀ : Live) (x : Chamber)
    (Λ : Kernel Chamber Live) [IsMarkovKernel Λ]
    (M : MarkovTransitionFamily Live) (U : MarkovTransitionFamily Chamber) (L : MarkovTransitionFamily Lower)
    (joint : ℝ≥0 → Kernel Live Live) (upper : ℝ≥0 → Kernel Chamber Chamber)
    (lower : ℝ≥0 → Kernel Lower Lower)
    (hM : ∀ s t, M.kernel s t = joint (t-s))
    (hU : ∀ s t, U.kernel s t = upper (t-s)) (hL : ∀ s t, L.kernel s t = lower (t-s))
    (hSupport : ∀ a, ∀ᵐ z ∂Λ a, physicalUpperProjection x z = a)
    (hInter : ∀ s t, s ≤ t → Λ ∘ₖ U.kernel s t = M.kernel s t ∘ₖ Λ)
    (hProjection : ∀ s t, s ≤ t → liveYProjectionKernel Weak I I ∘ₖ M.kernel s t =
      L.kernel s t ∘ₖ liveYProjectionKernel Weak I I)
    (hFDD : HasMarkovFiniteDimensionalLaws ν
      (fun t f => observationIn z₀ (fun z : V => z.1) (f t)) (Λ x) M)
    (hPair : ∀ t, (fun f : Path => (observationIn z₀ (fun z : V => z.1) (f t)).val) =ᵐ[ν]
      fun f => (f t).1)
    (hPhysical : ∀ t, ∀ᵐ f ∂ν, (f t).1.1 ∈ Chamber) :
    HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x Λ joint upper lower := by
  let raw (t : ℝ≥0) (f : Path) := (f t).1
  let J (t : ℝ≥0) (f : Path) := observationIn z₀ (fun z : V => z.1) (f t)
  have hS := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing m)
    hI.isLocallyClosed hI.isLocallyClosed
  have hJ (t : ℝ≥0) : StronglyMeasurable (J t) :=
    ((measurable_observationIn hS z₀ measurable_fst).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hInterior (t : ℝ≥0) : ∀ᵐ f ∂ν, (J t f).val.1 ∈ Chamber := by
    filter_upwards [hPair t,hPhysical t] with f hp hx
    exact (congrArg Prod.fst hp).symm ▸ hx
  obtain ⟨hPairY,hFixedX,hInitX,hInitY,⟨hY,hMarkovY⟩,hMarkovX,hPost⟩ :=
    greaterYInteriorCoupling_readout ν hI x Λ hSupport M U L hInter hProjection
      raw (fun t => measurable_fst.comp (ContinuousMap.measurable_eval t)) J hJ hFDD hPair hInterior
  let φ : Live → Chamber := physicalUpperProjection x
  have hφ : Measurable φ := measurable_physicalUpperProjection hI x
  have hObs (t : ℝ≥0) : StronglyMeasurable (φ ∘ J t) :=
    (hφ.comp (hJ t).measurable).stronglyMeasurable
  have hFDD' : HasMarkovFiniteDimensionalLaws ν J (Λ ∘ₘ Measure.dirac x) M := by
    rw [Measure.dirac_bind Λ.measurable]
    exact hFDD
  obtain ⟨hInitTyped,hMarkovTyped⟩ := markovFunctions_process ν (Measure.dirac x) U M Λ φ
    hφ hSupport hInter J (fun t => (hJ t).measurable) hObs hFDD'
  have hLiteral (t : ℝ≥0) : ∀ᵐ f ∂ν, (φ (J t f)).val = (f t).1.1 := by
    filter_upwards [hPair t,hInterior t] with f hp hi
    exact (physicalUpperProjection_eq_of_mem x (J t f) hi).trans (congrArg Prod.fst hp)
  exact ⟨hPairY,hFixedX,hInitX,hInitY,⟨M,hM,hFDD⟩,
    ⟨L,hY,hL,hMarkovY⟩,⟨U,hObs,hU,hInitTyped,hMarkovTyped,hLiteral⟩,
    by simpa only [hU] using hMarkovX, hPost⟩

end InterlacingDiffusions.Stochastic
