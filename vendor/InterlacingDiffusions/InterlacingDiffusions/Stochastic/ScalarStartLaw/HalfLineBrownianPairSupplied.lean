module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedTransformedLaw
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

open OneWallRegularTwoLevelStage

variable {Ωₛ : Type*} {mΩₛ : MeasurableSpace Ωₛ} {Pₛ : Measure Ωₛ} [IsProbabilityMeasure Pₛ]
  {Bₛ : Fin 2 → ℝ≥0 → Ωₛ → ℝ} {hBₛ : ∀ i, IsBrownianReal (Bₛ i) Pₛ}
  {ℱₛ : Filtration ℝ≥0 mΩₛ} {hBₛa : ∀ i, StronglyAdapted ℱₛ (Bₛ i)}
  {hindₛ : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => Bₛ i t ω-Bₛ i s ω) inferInstance) (ℱₛ s) Pₛ}

/-- The positive-first-coordinate branch of Proposition 3.6 for a supplied
physical pair above/below an independent BES(3) path, with the literal
source initial density. No upper conditioned law is assumed. -/
theorem proposition36_supplied_positiveFirst (x : HalfLineBrownianPairState)
    (S : SuppliedOneWallTransformedSystem Pₛ Bₛ hBₛ ℱₛ hBₛa hindₛ
      halfLineBrownianA halfLineBrownianB (Ioi 0)
      (InterlacingWallIndices.unequal 1) true 0 x.val)
    (M : MarkovTransitionFamily HalfLineBrownianState)
    (hLower : HasNaturalMarkovProperty Pₛ S.lower
      (fun t => (S.lower_adapted t).mono (ℱₛ.le t)) M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = besselThree (t-s))
    (hLowerInit : Pₛ.map (fun ω => (S.lower 0 ω).val 0) =
      halfLineBrownianPairInitialMeasure (x.val 0) (x.val 1)) :
    HasSuppliedOneWallUnequalDoobLaw Y G R D hNull hc₁ hk₁
      0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
      x 0 halfLineBrownianH S := by
  let link := actualOneWallUnequalNormalizedLink (wall := 0) (a := halfLineBrownianA) (b := halfLineBrownianB)
    (c := 1) (k := 1) (n := 0) halfLineBrownianR.isOpen halfLineBrownianH
  have hInit : Pₛ.map (S.lower 0) = (link x).map liveYProjection := by
    let e := (scalarBottomRowEquiv (Ioi (0 : ℝ))).symm
    have hEval : MeasurableEmbedding (fun y : HalfLineBrownianState => y.val 0) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp e.measurableEmbedding
    apply hEval.map_injective
    rw [Measure.map_map hEval.measurable ((S.lower_adapted 0).mono (ℱₛ.le 0)).measurable,
      Measure.map_map hEval.measurable measurable_liveYProjection]
    change Pₛ.map (fun ω => (S.lower 0 ω).val 0) =
      Measure.map (fun z : HalfLineBrownianPairLive => z.val.2 0) (link x)
    rw [halfLineBrownianPair_normalizedLink_map]
    exact hLowerInit
  have hKernel : ∀ s t, s ≤ t → M.kernel s t = actualFellerKMDoobKernel (n := 1) G
      halfLineBrownianR.dual hNull hc₁ (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁))
      (t-s) (fellerDoobEigenvalue 0 (t-s)) halfLineBrownianH := by
    intro s t hst
    rw [hLowerK s t hst]
    exact (halfLineBrownianPair_lowerDoob_eq_bessel (t-s)).symm
  exact suppliedOneWallUnequalDoob_markov (n := 0) Y G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
    x 0 halfLineBrownianH 0 halfLineBrownianPair_dualLipschitz hHb
    (fun y => ⟨ENNReal.ofReal_pos.mpr (y.property.2 0),ENNReal.ofReal_lt_top⟩)
    halfLineBrownianPair_lowerEigen halfLineBrownianPair_normalizer_pos_finite
    S M (fun t => (S.lower_adapted t).mono (ℱₛ.le t)) hLower hKernel hInit

end InterlacingDiffusions.Stochastic.ScalarStartLaw
