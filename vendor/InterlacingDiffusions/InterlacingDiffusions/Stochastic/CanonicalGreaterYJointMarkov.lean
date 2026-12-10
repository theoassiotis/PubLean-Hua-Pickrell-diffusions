module

public import InterlacingDiffusions.Stochastic.CanonicalGreaterYInteriorCoupling

/-! The joint canonical observation has its Doob transition family in
its entire natural filtration. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic
open ScalarStartLaw ContinuousPathHorizon

variable {I : Set ℝ} {m : ℕ}
local notation "Pair" => (Fin m → ℝ) × (Fin (m+1) → ℝ)
local notation "Weak" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet Weak I I
local notation "Upper" => interiorStrictChamber I m
local notation "Lower" => interiorStrictChamber I (m+1)
local notation "V" => ReflectedPathValues (Fin m) (Fin (m+1))
local notation "Path" => C(ℝ≥0,V)

/-- Read the exact joint initial law and conditional Doob transitions in
the full natural filtration of the pair observation. -/
theorem HasCanonicalGreaterYInteriorCouplingLaws.joint_natural_markov
    {ν : Measure Path} [IsProbabilityMeasure ν]
    {z₀ : Live} {x : Upper} {Λ : Kernel Upper Live}
    {joint : ℝ≥0 → Kernel Live Live} {upper : ℝ≥0 → Kernel Upper Upper}
    {lower : ℝ≥0 → Kernel Lower Lower}
    (h : HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x Λ joint upper lower) (hI : IsOpen I) :
    let Z (t : ℝ≥0) (f : Path) := observationIn z₀ (fun z : V => z.1) (f t)
    ν.map (Z 0) = Λ x ∧
    ∃ (M : MarkovTransitionFamily Live) (hZ : ∀ t, StronglyMeasurable (Z t)),
      (∀ s t, M.kernel s t = joint (t-s)) ∧ HasNaturalMarkovProperty ν Z hZ M := by
  intro Z
  have hLive : MeasurableSet (Live : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing m) hI.isLocallyClosed hI.isLocallyClosed
  have hZ (t : ℝ≥0) : StronglyMeasurable (Z t) :=
    ((measurable_observationIn hLive z₀ measurable_fst).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  obtain ⟨M,hM,hFDD⟩ := h.joint_markov
  have hInitial : ν.map (Z 0) = Λ x := hFDD.initial
  let _ : IsProbabilityMeasure (Λ x) := hInitial ▸
    (Measure.isProbabilityMeasure_map_iff (hZ 0).measurable.aemeasurable).2 inferInstance
  exact ⟨hInitial,M,hZ,hM,hasNaturalMarkovProperty_of_markovFDD ν (Λ x) M Z hZ hFDD⟩

end InterlacingDiffusions.Stochastic
