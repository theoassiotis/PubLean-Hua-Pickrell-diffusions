module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BesselThree
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomSuppliedTransformedLaw
import Mathlib.Tactic

/-! Proposition 3.5 for a supplied physical reflected system. The lower
Brownian Markov law and uniform start are inputs; upper BES(3) is the conclusion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis ContinuousPathHorizon OneWallRegularTwoLevelStage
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

local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hd" => (fun x (_hx : x ∈ Ioi (0 : ℝ)) => (congrFun halfLineBrownian_dualDrift x).symm)

variable {Ωₛ : Type*} {mΩₛ : MeasurableSpace Ωₛ} {Pₛ : Measure Ωₛ} [IsProbabilityMeasure Pₛ]
  {Bₛ : Fin 1 → ℝ≥0 → Ωₛ → ℝ} {hBₛ : ∀ i, IsBrownianReal (Bₛ i) Pₛ}
  {ℱₛ : Filtration ℝ≥0 mΩₛ} {hBₛa : ∀ i, StronglyAdapted ℱₛ (Bₛ i)}
  {hindₛ : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => Bₛ i t ω-Bₛ i s ω) inferInstance) (ℱₛ s) Pₛ}

/-- A supplied upper Brownian path reflected upwards off an independent
reflecting Brownian lower path with uniform [0,x] start has the actual
BES(3) upper Markov law. Physical lower boundary visits are retained. -/
theorem proposition35_supplied (x : ℝ) (hx : 0 < x)
    (S : SuppliedOneWallTransformedSystem Pₛ Bₛ hBₛ ℱₛ hBₛa hindₛ
      halfLineBrownianA halfLineBrownianB (insert 0 (Ioi 0))
      (InterlacingWallIndices.equal 1) true 0 (fun _ : Fin 1 => x))
    (YS : ℝ≥0 → Ωₛ → HalfLineBrownianState) (hYS : ∀ t, StronglyMeasurable (YS t))
    (hYSEq : ∀ t, (fun ω => (YS t ω).val) =ᵐ[Pₛ] fun ω => (S.lower t ω).val)
    (M : MarkovTransitionFamily HalfLineBrownianState)
    (hLower : HasNaturalMarkovProperty Pₛ YS hYS M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = halfLineReflectedBrownian (t-s))
    (hLowerInit : Pₛ.map (fun ω => (S.lower 0 ω).val 0) =
      (ENNReal.ofReal x)⁻¹ • (volume : Measure ℝ).restrict (Icc 0 x)) :
    ∃ z₀ : HalfLineBrownianLive,
      HasSuppliedEqualInteriorCouplingLaws (P := Pₛ) (IX := insert 0 (Ioi 0)) (IY := insert 0 (Ioi 0))
        (halfLineBrownianPoint x hx) z₀ Λ besselThree Q S.observation S.observation_measurable YS ∧
      (∀ᵐ ω ∂Pₛ, ∀ t : ℝ≥0, S.upper t ω ∈ HalfLineBrownianState) := by
  have hInit : Pₛ.map (YS 0) = (Λ (halfLineBrownianPoint x hx)).map liveYProjection := by
    let e := (scalarBottomRowEquiv (Ioi (0 : ℝ))).symm
    have hEval : MeasurableEmbedding (fun y : HalfLineBrownianState => y.val 0) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp e.measurableEmbedding
    apply hEval.map_injective
    rw [Measure.map_map hEval.measurable (hYS 0).measurable,
      Measure.map_map hEval.measurable measurable_liveYProjection]
    change Pₛ.map (fun ω => (YS 0 ω).val 0) =
      Measure.map (fun z : HalfLineBrownianLive => z.val.2 0) (Λ (halfLineBrownianPoint x hx))
    rw [halfLineBrownian_normalizedLink_map]
    have he : (fun ω => (YS 0 ω).val 0) =ᵐ[Pₛ] (fun ω => (S.lower 0 ω).val 0) :=
      (hYSEq 0).mono (fun ω hω => congrFun hω 0)
    rw [Measure.map_congr he,hLowerInit]
    rfl
  have hKernel : ∀ s t, s ≤ t → M.kernel s t =
      actualAbsorbingLeftEqualLowerDoobKernel (n := 0) Y G R R D hd hNull hc₁ hk₁
        0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
        0 (fun _ => 1) (t-s) := by
    intro s t hst
    rw [hLowerK s t hst]
    exact (halfLineBrownianReflectedKernel_eq_source Y G hNull (t-s)).symm
  obtain ⟨z₀,hLaws,hStrict⟩ := suppliedAbsorbingLeftEqualDoob_markov (n := 0)
    X Y G R R D D hd hNull hc₁ hk₁ 0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv
    halfLineBrownian_upperSigma 0 halfLineBrownian_lipschitz (halfLineBrownianPoint x hx)
    0 (fun _ => 1) measurable_const (fun _ => by norm_num)
    (halfLineBrownian_unitEigen_for_coupling Y G hNull) halfLineBrownian_normalizer_pos_finite
    S YS hYS hYSEq M hLower hKernel hInit
  refine ⟨z₀,?_,hStrict⟩
  have hUpper : besselThree =
      actualAbsorbingLeftEqualUpperDoobKernel (n := 0) X R hNull hc₁ hk₁ 0 (fun _ => 1) :=
    funext (besselThreeKernel_eq_source X hNull)
  rw [← hUpper] at hLaws
  exact hLaws

end InterlacingDiffusions.Stochastic.ScalarStartLaw
