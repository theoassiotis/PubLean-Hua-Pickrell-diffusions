module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedCanonicalFamilies
public import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings

/-! The regular-wall case of Theorem 2.19 on constructed Brownian
spaces, with the actual scalar, joint, and collision-killed kernels. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis

attribute [local instance] gaussianSequenceMeasure_probability completion_probability
  constructedBrownianDriverMeasure_probability

variable {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (hWall : wall ∈ closure I)
  (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)

local notation "F" =>
  OneWallKernelFamilies.primal (canonicalOneWallKernelFamilies R D hc hWall hSide L hb hρ hNoise)
local notation "G" =>
  OneWallKernelFamilies.dual (canonicalOneWallKernelFamilies R D hc hWall hSide L hb hρ hNoise)
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "J" => Fin (n+2) ⊕ Fin (n+1)

include huv hSigma in
/-- The unequal Theorem 2.19 coupling with one regular reflecting primal
wall, using constructed Brownian drivers for the actual scalar kernels
and for the canonical continuous reflected law. The positive finite
upper normalizer and all-time killed lower eigenrelation are explicit. -/
theorem actualOneWallUnequalConstructedBrownianCoupling
    (x : interiorStrictChamber I (n+2)) (rate : ℝ)
    (h : interiorStrictChamber I (n+1) → ℝ≥0∞) :
    type_of% (OneWallRegularTwoLevelStage.actualOneWallUnequalContinuousCoupling
      F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma
      (constructedBrownianDriverMeasure J) (constructedBrownianDriver J)
      (constructedBrownianDrivers_contract J).1 (constructedCouplingDriver_measurable J)
      (constructedBrownianDrivers_iIndepFun_paths J) x rate h) :=
  OneWallRegularTwoLevelStage.actualOneWallUnequalContinuousCoupling
    F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma
    (constructedBrownianDriverMeasure J) (constructedBrownianDriver J)
    (constructedBrownianDrivers_contract J).1 (constructedCouplingDriver_measurable J)
    (constructedBrownianDrivers_iIndepFun_paths J) x rate h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
