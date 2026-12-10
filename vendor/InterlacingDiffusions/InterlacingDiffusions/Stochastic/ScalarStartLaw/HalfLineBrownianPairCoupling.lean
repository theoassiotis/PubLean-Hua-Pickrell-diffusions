module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairKernel
import Mathlib.Tactic

/-! The positive-first-coordinate branch of Proposition 3.6.
No claim at the physical upper start x₁=0 is made by this module. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "X" => halfLineBrownianCanonicalKilled
local notation "Y" => halfLineBrownianCanonicalFamilies.primal
local notation "G" => halfLineBrownianCanonicalFamilies.dual
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := 0) (c := 1) (k := 1) R (fun _ => 1)
local notation "Q" => actualAbsorbingLeftEqualJointDoobKernel (n := 0) X Y G R R D hNull hc₁ hk₁
  0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v 0 (fun _ => 1)

local notation "hk₂" => (by norm_num : (0 : ℝ) < 2)
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hHb" => (((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal :
  Measurable halfLineBrownianH)

attribute [local instance] constructedBrownianDriverMeasure_probability

theorem halfLineBrownianPair_dualLipschitz :
    LipschitzOnWith 0 (fun r => deriv halfLineBrownianA r-halfLineBrownianB r) (Ioi 0) := by
  rw [halfLineBrownian_dualDrift]
  exact halfLineBrownian_lipschitz

local notation "hPosFin" => (fun y : HalfLineBrownianState =>
  (show 0 < halfLineBrownianH y ∧ halfLineBrownianH y < ∞ from
    ⟨ENNReal.ofReal_pos.mpr (y.property.2 0), ENNReal.ofReal_lt_top⟩))

/-- Proposition 3.6 for strictly positive first upper coordinate. All
source eigenrelations and normalizers are discharged. The resulting
continuous law retains the physical reflecting wall at all later times. -/
theorem proposition36_positiveFirst (x : HalfLineBrownianPairState) :
    type_of% (OneWallRegularTwoLevelStage.actualOneWallUnequalContinuousCoupling (n := 0)
      Y G R D hNull hc₁ hk₁ 0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv
      halfLineBrownian_upperSigma
      (constructedBrownianDriverMeasure (Fin 2 ⊕ Fin 1)) (constructedBrownianDriver (Fin 2 ⊕ Fin 1))
      (constructedBrownianDrivers_contract (Fin 2 ⊕ Fin 1)).1
      (constructedCouplingDriver_measurable (Fin 2 ⊕ Fin 1))
      (constructedBrownianDrivers_iIndepFun_paths (Fin 2 ⊕ Fin 1)) x 0 halfLineBrownianH
      0 halfLineBrownianPair_dualLipschitz hHb hPosFin halfLineBrownianPair_lowerEigen
      halfLineBrownianPair_normalizer_pos_finite) :=
  OneWallRegularTwoLevelStage.actualOneWallUnequalContinuousCoupling (n := 0)
      Y G R D hNull hc₁ hk₁ 0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv
      halfLineBrownian_upperSigma
      (constructedBrownianDriverMeasure (Fin 2 ⊕ Fin 1)) (constructedBrownianDriver (Fin 2 ⊕ Fin 1))
      (constructedBrownianDrivers_contract (Fin 2 ⊕ Fin 1)).1
      (constructedCouplingDriver_measurable (Fin 2 ⊕ Fin 1))
      (constructedBrownianDrivers_iIndepFun_paths (Fin 2 ⊕ Fin 1)) x 0 halfLineBrownianH
      0 halfLineBrownianPair_dualLipschitz hHb hPosFin halfLineBrownianPair_lowerEigen
      halfLineBrownianPair_normalizer_pos_finite

end InterlacingDiffusions.Stochastic.ScalarStartLaw
