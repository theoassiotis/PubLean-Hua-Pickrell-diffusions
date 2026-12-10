module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallFibre
import Mathlib.Tactic

/-! Actual physical-chamber kernels and normalization at the reflecting
start (0,b). This module proves kernel laws, not yet a regulator-bearing
continuous coupling at that start. -/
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

/-- The actual reflecting Brownian pair, killed at collision, including wall starts. -/
def halfLineBrownianPairWallKilledKernel (t : ℝ≥0) : Kernel HalfLineBrownianPairWallState HalfLineBrownianPairWallState :=
  (Y).actualOneWallUpperKernel (m := 2) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v t

instance halfLineBrownianPairWallKilledKernel_isFinite (t : ℝ≥0) :
    IsFiniteKernel (halfLineBrownianPairWallKilledKernel t) :=
  (Y).actualOneWallUnequalUpperKernel_isFinite (n := 0) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma t

/-- The actual original reflected block transition on the physical joint carrier. -/
def halfLineBrownianPairWallJointBase (t : ℝ≥0) : Kernel HalfLineBrownianPairLive HalfLineBrownianPairLive :=
  OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel (n := 0) Y G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v t

instance halfLineBrownianPairWallJointBase_isFinite (t : ℝ≥0) : IsFiniteKernel (halfLineBrownianPairWallJointBase t) :=
  (Y).actualOneWallUnequalSemigroupKernel_isFinite (n := 0) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma t

private theorem halfLineBrownianPairWall_weight_measurable :
    Measurable (halfLineBrownianH ∘ (liveYProjection : HalfLineBrownianPairLive → HalfLineBrownianState)) :=
  (hHb).comp measurable_liveYProjection

/-- Equation (25) is already valid at a physical regular-wall upper start. -/
theorem halfLineBrownianPairWall_weightedIntertwining (t : ℝ≥0) :
    halfLineBrownianPairWallFibreKernel ∘ₖ halfLineBrownianPairWallKilledKernel t =
      halfLineBrownianPairWallJointBase t ∘ₖ halfLineBrownianPairWallFibreKernel := by
  exact (Y).actualOneWallUnequalWeightedKernel_intertwining (m := 0) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
    halfLineBrownianPairWallKilledKernel
    ((Y).actualOneWallUpperKernel_zero G R D hNull hc₁ hk₁ 0 halfLineBrownian_lipschitz
      scalarLinearYWModulus hN q v)
    (fun _ ht x => (Y).map_actualOneWallUpperKernel_pos G R D hNull hc₁ hk₁ 0 halfLineBrownian_lipschitz
      scalarLinearYWModulus hN q v q huv (Or.inl halfLineBrownian_upperSigma) ht x) t

/-- The actual physical normalizer is harmonic, including its nonzero value at (0,b). -/
theorem halfLineBrownianPairWall_normalizer_eigen (t : ℝ≥0) (x : HalfLineBrownianPairWallState) :
    ∫⁻ y, halfLineBrownianPairWallNormalizer y ∂halfLineBrownianPairWallKilledKernel t x =
      halfLineBrownianPairWallNormalizer x := by
  have hLower : ∀ y, ∫⁻ z, halfLineBrownianH z ∂actualFellerKMKernel (n := 1) G halfLineBrownianR.dual
      hNull hc₁ (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁)) t y = 1*halfLineBrownianH y := by
    intro y
    simpa [fellerDoobEigenvalue] using halfLineBrownianPair_lowerEigen t y
  have hQ := eigen_comp_projection measurable_liveYProjection (halfLineBrownianPairWallJointBase t)
    (actualFellerKMKernel (n := 1) G halfLineBrownianR.dual hNull hc₁
      (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁)) t)
    ((Y).actualOneWallUnequalSemigroupKernel_project_y (m := 0) G R D hNull hc₁ hk₁
      0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v q huv halfLineBrownian_upperSigma t)
    hHb hLower
  have he := kernelNormalizer_eigen_of_intertwining (halfLineBrownianPairWallKilledKernel t)
    (halfLineBrownianPairWallJointBase t) halfLineBrownianPairWallFibreKernel
    halfLineBrownianPairWall_weight_measurable 1 hQ (halfLineBrownianPairWall_weightedIntertwining t) x
  simpa only [one_mul,halfLineBrownianPairWallNormalizer] using he

/-- The conditioned upper kernel on the physical chamber, with the actual integral. -/
def halfLineBrownianPairWallKernel (t : ℝ≥0) : Kernel HalfLineBrownianPairWallState HalfLineBrownianPairWallState :=
  hTransform (halfLineBrownianPairWallKilledKernel t) 1 halfLineBrownianPairWallNormalizer

/-- The actual lower-coordinate Doob block law, with physical upper wall starts. -/
def halfLineBrownianPairWallJoint (t : ℝ≥0) : Kernel HalfLineBrownianPairLive HalfLineBrownianPairLive :=
  hTransform (halfLineBrownianPairWallJointBase t) 1 (halfLineBrownianH ∘ liveYProjection)

/-- The wall-inclusive upper h-transform is a genuine Markov semigroup. -/
theorem halfLineBrownianPairWallKernel_semigroup :
    halfLineBrownianPairWallKernel 0 = Kernel.id ∧
    (∀ t, IsMarkovKernel (halfLineBrownianPairWallKernel t)) ∧
    ∀ s t, halfLineBrownianPairWallKernel (s+t) = halfLineBrownianPairWallKernel t ∘ₖ halfLineBrownianPairWallKernel s := by
  exact hTransform_semigroup halfLineBrownianPairWallKilledKernel (fun _ => 1)
    (measurable_kernelNormalizer _ halfLineBrownianPairWall_weight_measurable)
    halfLineBrownianPairWall_normalizer_pos_finite (fun _ => by norm_num) rfl (by intros; simp)
    ((Y).actualOneWallUpperKernel_zero G R D hNull hc₁ hk₁ 0 halfLineBrownian_lipschitz
      scalarLinearYWModulus hN q v)
    ((Y).actualOneWallUpperKernel_add G R D hNull hc₁ hk₁ 0 halfLineBrownian_lipschitz
      scalarLinearYWModulus hN q v q huv (Or.inl halfLineBrownian_upperSigma))
    (fun t x => by simpa only [one_mul] using halfLineBrownianPairWall_normalizer_eigen t x)

/-- The normalized intertwining on the full physical upper chamber. -/
theorem halfLineBrownianPairWall_normalizedIntertwining (t : ℝ≥0) :
    halfLineBrownianPairWallLink ∘ₖ halfLineBrownianPairWallKernel t =
      halfLineBrownianPairWallJoint t ∘ₖ halfLineBrownianPairWallLink := by
  exact normalizedLink_hTransform_intertwining (halfLineBrownianPairWallKilledKernel t)
    (halfLineBrownianPairWallJointBase t) halfLineBrownianPairWallFibreKernel
    halfLineBrownianPairWall_weight_measurable
    (fun z => ⟨ENNReal.ofReal_pos.mpr ((liveYProjection z).property.2 0),ENNReal.ofReal_lt_top⟩)
    halfLineBrownianPairWall_normalizer_pos_finite 1 (halfLineBrownianPairWall_weightedIntertwining t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
