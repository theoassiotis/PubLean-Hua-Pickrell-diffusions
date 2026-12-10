module

public import InterlacingDiffusions.Stochastic.CanonicalCoincidenceStoppedRestartTransport
public import InterlacingDiffusions.Stochastic.OneWallPositiveTimeCanonicalLaw

/-! History-restricted transport of the actual one-wall position and
individual regulator paths. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 500000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon PositiveTimePathLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Path" => C(ℝ≥0,V)
local notation "PP" => C(ℝ≥0,Pair)
local notation "PushPath" => C(ℝ≥0,(ι → ℝ) × (ι → ℝ))
local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "hObs" => measurable_canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)

/-- A positive history event selects the exact distribution of the
restart state. The continuing positions and both separately centered
physical regulators then have the law of the corresponding mixture. -/
theorem map_oneWallCanonicalPositionPushPaths_restrict_of_entranceFDD
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    {a b : ℝ → ℝ} {I : Set ℝ} (reg : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (Dwall : ScalarRegularEndpointLimits a b I wall)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (η : ℝ≥0 → Measure A) (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (M : MarkovTransitionFamily A) (hFDD : HasEntranceFiniteDimensionalLaws μ Z η M)
    (s : ℝ≥0) (hs : 0 < s) (C : Set Ω) (hC : MeasurableSet[entranceHistorySpace Z s] C)
    (F : Ω → Path) (hF : Measurable F)
    (J : Kernel A Path) [IsMarkovKernel J]
    [IsProbabilityMeasure (μ.map F)] [IsProbabilityMeasure (μ.map (Z s))]
    (obs : ℝ≥0 → PP → A) (hObsMeas : ∀ t, Measurable (obs t))
    (read : A → Pair) (hDecode : Measurable read)
    (hReconstruct : ∀ t, Z (s+t) =ᵐ[μ] obs t ∘ Obs ∘ F)
    (hReadF : ∀ t, (fun p => read (obs t (Obs (F p)))) =ᵐ[μ] fun p => (F p t).1)
    (hRows : ∀ᵐ z ∂μ.map (Z s), HasMarkovFiniteDimensionalLaws (J z)
      (fun t => obs t ∘ Obs) (Measure.dirac z) (entranceShiftTransitions M s))
    (hReadJ : ∀ᵐ z ∂μ.map (Z s), ∀ t,
      (fun p => read (obs t (Obs p))) =ᵐ[J z] fun p => (p t).1)
    (hL : OneWallCanonicalContinuation (μ.map F) a b I w isLower wall)
    (hR : OneWallCanonicalContinuation (J ∘ₘ (μ.map (Z s))) a b I w isLower wall) :
    ((μ.restrict C).map F).map Read = (J ∘ₘ ((μ.restrict C).map (Z s))).map Read :=
  map_canonicalPositionPushPaths_restrict_of_entranceFDD μ Z hZ η hη M hFDD s hs C hC F hF J
    obs hObsMeas read hDecode hReconstruct hReadF hRows hReadJ
    (exists_common_measurable_oneWallCanonicalPushPaths_readout reg w Dwall (μ.map F) (J ∘ₘ (μ.map (Z s)))
      hL.sder hR.sder hL.strictLower hR.strictLower hL.noContact hR.noContact hL.noWall hR.noWall)

end InterlacingDiffusions.Stochastic
