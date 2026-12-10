module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
import Mathlib.Tactic

/-! Actual continuous joint position laws at physical reflecting-wall starts.
This module does not yet identify a Brownian-driver/regulator lift. -/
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

abbrev HalfLineBrownianPairWallPositionPath := C(ℝ≥0,(Fin 2 → ℝ) × (Fin 1 → ℝ))

/-- A valid physical fallback state at the midpoint of the strict upper fibre. -/
def halfLineBrownianPairWallStart (x : HalfLineBrownianPairWallState) : HalfLineBrownianPairLive := by
  let y : Fin 1 → ℝ := fun _ => (x.val 0+x.val 1)/2
  have h0 := halfLineBrownianPairWall_nonneg x 0
  have h01 := x.property.1 (by decide : (0 : Fin 2) < 1)
  refine ⟨(x.val,y),?_,?_,x.property.2,?_⟩
  · intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change x.val 0 ≤ (x.val 0+x.val 1)/2 ∧ (x.val 0+x.val 1)/2 ≤ x.val 1
    constructor <;> linarith
  · intro i j hij
    have he : i = j := by omega
    exact (not_lt_of_ge he.ge hij).elim
  · intro i
    change 0 < (x.val 0+x.val 1)/2
    linarith

/-- An actual continuous Markov position law with the normalized source
fibre, valid also at (0,b). The actual tilted block kernel is its transition. -/
theorem exists_halfLineBrownianPairWall_positionLaw (x : HalfLineBrownianPairWallState) :
    ∃ (ν : Measure HalfLineBrownianPairWallPositionPath) (M : MarkovTransitionFamily HalfLineBrownianPairLive),
      IsProbabilityMeasure ν ∧
      (∀ s t, M.kernel s t = halfLineBrownianPairWallJoint (t-s)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, f t ∈ HalfLineBrownianPairLive) ∧
      HasMarkovFiniteDimensionalLaws ν
        (fun t f => observationIn (halfLineBrownianPairWallStart x) id (f t))
        (halfLineBrownianPairWallLink x) M := by
  let _ : IsMarkovKernel halfLineBrownianPairWallLink := halfLineBrownianPairWallLink_isMarkov
  let _ : IsProbabilityMeasure (halfLineBrownianPairWallLink x) := inferInstance
  obtain ⟨ν,M,hProb,hMK,hPhysical,hFDD⟩ :=
    OneWallRegularTwoLevelStage.exists_actualOneWallUnequalDoobPositionMixture (n := 0)
      Y G R D hNull hc₁ hk₁ 0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv
      halfLineBrownian_upperSigma (halfLineBrownianPairWallStart x) halfLineBrownianH hHb
      (fun y => ⟨ENNReal.ofReal_pos.mpr (y.property.2 0),ENNReal.ofReal_lt_top⟩)
      (fun _ => 1) rfl (fun _ => by norm_num) (by intros; simp)
      (fun t y => by simpa [fellerDoobEigenvalue] using halfLineBrownianPair_lowerEigen t y)
      (halfLineBrownianPairWallLink x)
  exact ⟨ν,M,hProb,hMK,hPhysical,hFDD⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
