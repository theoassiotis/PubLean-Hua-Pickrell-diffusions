module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallReadout
import Mathlib.Tactic

/-! The literal initial fibre and the upper and lower natural-filtration
Markov laws on the physical-wall carriers. -/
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

open ContinuousPathHorizon

/-- The source's literal initial joint law, on the full physical chamber. -/
theorem halfLineBrownianPairWallLink_initialPair (x : HalfLineBrownianPairWallState) :
    Measure.map (fun z : HalfLineBrownianPairLive => (z.val.1,z.val.2 0)) (halfLineBrownianPairWallLink x) =
      Measure.map (Prod.mk x.val) (halfLineBrownianPairInitialMeasure (x.val 0) (x.val 1)) := by
  have he : Measurable (fun z : HalfLineBrownianPairLive => z.val.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp measurable_subtype_coe)
  rw [← halfLineBrownianPairWallLink_map x,
    Measure.map_map (show Measurable (Prod.mk x.val : ℝ → (Fin 2 → ℝ) × ℝ) from
      measurable_const.prodMk measurable_id) he]
  apply Measure.map_congr
  filter_upwards [halfLineBrownianPairWallLink_upper x] with z hz
  exact Prod.ext hz rfl

/-- The actual BES(3) transition family. -/
def halfLineBrownianPairWallLowerTransitions : MarkovTransitionFamily HalfLineBrownianState :=
  OneWallRegularTwoLevelStage.elapsedTransitionFamily besselThree besselThree_semigroup

/-- The joint wall-start law has the genuine lower BES(3) natural-filtration law. -/
theorem halfLineBrownianPairWall_lowerMarkov
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x : HalfLineBrownianPairWallState)
    (Z : ℝ≥0 → Ω → HalfLineBrownianPairLive) (hZ : ∀ t, Measurable (Z t))
    (M : MarkovTransitionFamily HalfLineBrownianPairLive)
    (hMK : ∀ s t, M.kernel s t=halfLineBrownianPairWallJoint (t-s))
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z (halfLineBrownianPairWallLink x) M) :
    HasNaturalMarkovProperty ν (fun t => liveYProjection ∘ Z t)
      (fun t => (measurable_liveYProjection.comp (hZ t)).stronglyMeasurable)
      halfLineBrownianPairWallLowerTransitions := by
  let _ : IsMarkovKernel halfLineBrownianPairWallLink := halfLineBrownianPairWallLink_isMarkov
  have hJoint := hasNaturalMarkovProperty_of_markovFDD ν (halfLineBrownianPairWallLink x) M Z
    (fun t => (hZ t).stronglyMeasurable) hFDD
  apply hJoint.project ν Z (fun t => (hZ t).stronglyMeasurable) M liveYProjection
    measurable_liveYProjection (fun t => (measurable_liveYProjection.comp (hZ t)).stronglyMeasurable)
    halfLineBrownianPairWallLowerTransitions
  intro s t hst
  rw [hMK]
  change Kernel.deterministic liveYProjection measurable_liveYProjection ∘ₖ halfLineBrownianPairWallJoint (t-s) =
    besselThree (t-s) ∘ₖ Kernel.deterministic liveYProjection measurable_liveYProjection
  rw [← halfLineBrownianPair_lowerDoob_eq_bessel]
  have hp := ((Y).actualOneWallUnequalYDoobKernel_projection (n := 0) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
    (t-s) 0 halfLineBrownianH hHb
    (fun y => ⟨ENNReal.ofReal_pos.mpr (y.property.2 0),ENNReal.ofReal_lt_top⟩)
    (halfLineBrownianPair_lowerEigen (t-s))).2.2
  simpa only [halfLineBrownianPairWallJoint,halfLineBrownianPairWallJointBase,
    OneWallLifetimeKernelFamily.actualOneWallUnequalYDoobKernel,fellerDoobEigenvalue,
    zero_mul,Real.exp_zero,ENNReal.ofReal_one,liveYProjectionKernel] using hp

/-- The physical strict source start (0,b), without dropping the reflecting endpoint. -/
def halfLineBrownianPairWallZeroStart (b : ℝ) (hb : 0 < b) : HalfLineBrownianPairWallState := by
  refine ⟨![0,b],?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact mem_insert 0 _
    · exact mem_insert_of_mem 0 hb

theorem halfLineBrownianPairWallZeroStart_normalizer (b : ℝ) (hb : 0 < b) :
    halfLineBrownianPairWallNormalizer (halfLineBrownianPairWallZeroStart b hb) = ENNReal.ofReal (b^2/2) := by
  rw [halfLineBrownianPairWall_normalizer_eq]
  simp [halfLineBrownianPairWallH,halfLineBrownianPairWallZeroStart]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
