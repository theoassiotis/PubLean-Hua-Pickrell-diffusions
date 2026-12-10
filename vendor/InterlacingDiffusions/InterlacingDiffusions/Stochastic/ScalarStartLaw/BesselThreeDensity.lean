module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BesselThree
import Mathlib.Tactic

/-! Actual BES(3) density and its unit normalization from the proved
killed-Brownian h(x)=x eigenintegral. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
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

local notation "p" => actualLifetimeRegularDensity X R hNull hc₁ hk₁

/-- The ordinary h-transform density (y/x)pᵏⁱˡˡᵉᵈ(t,x,y), extended by zero. -/
def besselThreeDensity (t : ℝ≥0) (x : HalfLineBrownianState) (y : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun y => p t (x.val 0) y * (y / x.val 0)) y

private theorem measurable_halfLineBrownianH : Measurable halfLineBrownianH :=
  ((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal

/-- The actual one-particle killed row is precisely the scalar lifetime-killed law. -/
theorem halfLineBrownianKilled_map (t : ℝ≥0) (x : HalfLineBrownianState) :
    Measure.map (fun y : HalfLineBrownianState => y.val 0)
      (halfLineBrownianKilledKernel X hNull t x) =
      (X).kernel R (⟨x.val 0,x.property.2 0⟩,t) := by
  let e := scalarBottomRowEquiv (Ioi (0 : ℝ))
  have hm : Measurable (fun y : HalfLineBrownianState => y.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  rw [halfLineBrownianKilledKernel,actualFellerKMKernel_rankOne X R hNull hc₁ hk₁ t,
    scalarBottomRowKernel,Kernel.map_apply _ e.measurable,Kernel.comap_apply,
    Measure.map_map hm e.measurable]
  exact (X).interiorTransition_map R (e.symm x) t

/-- The source transform is an actual density change of the killed row. -/
theorem besselThree_row (t : ℝ≥0) (x : HalfLineBrownianState) :
    besselThree t x = (halfLineBrownianKilledKernel X hNull t x).withDensity
      (fun y => halfLineBrownianH y / halfLineBrownianH x) := by
  let _ : IsFiniteKernel (halfLineBrownianKilledKernel X hNull t) :=
    actualFellerKMKernel_isFinite X R hNull hc₁ hk₁ t
  rw [besselThree,besselThreeKernel,hTransform,weightedKernel,
    Kernel.withDensity_apply _ (measurable_weight measurable_halfLineBrownianH measurable_halfLineBrownianH (1 : ℝ≥0∞)⁻¹)]
  simp only [inv_one,one_mul]

/-- Lebesgue density of the canonical BES(3) row, using the actual killed
Brownian density rather than an assumed Gaussian reflection formula. -/
theorem besselThree_map_eq_withDensity {t : ℝ≥0} (ht : 0 < t) (x : HalfLineBrownianState) :
    Measure.map (fun y : HalfLineBrownianState => y.val 0) (besselThree t x) =
      volume.withDensity (fun y => ENNReal.ofReal (besselThreeDensity t x y)) := by
  let eval0 : HalfLineBrownianState → ℝ := fun y => y.val 0
  have hm : Measurable eval0 := (measurable_pi_apply 0).comp measurable_subtype_coe
  let w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal y / halfLineBrownianH x
  have hw : Measurable w := measurable_id.ennreal_ofReal.div_const _
  have hW : (fun y => halfLineBrownianH y / halfLineBrownianH x) = w ∘ eval0 := rfl
  rw [besselThree_row,hW,map_withDensity_observable _ eval0 w hm hw,halfLineBrownianKilled_map]
  rw [((actualLifetimeRegularDensity_properties X R hNull hc₁ hk₁ ht).1
    ⟨x.val 0,x.property.2 0⟩).2]
  have he : Measurable (fun y : ℝ =>
      (((⟨x.val 0,x.property.2 0⟩ : Ioi (0 : ℝ)),(⟨t,ht⟩ : ScalarPositiveTime)),y)) :=
    measurable_const.prodMk measurable_id
  have hp : Measurable (fun y => ENNReal.ofReal (p t (x.val 0) y)) :=
    ((actualLifetimeRegularDensity_measurable X R hNull hc₁ hk₁).comp he).ennreal_ofReal
  rw [← withDensity_mul _ hp hw]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  have hp0 : 0 ≤ p t (x.val 0) y :=
    (actualLifetimeRegularDensity_properties X R hNull hc₁ hk₁ ht).2.1 ⟨x.val 0,x.property.2 0⟩ y
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · dsimp only [besselThreeDensity]
    rw [indicator_of_mem hy]
    simp only [Pi.mul_apply,w,halfLineBrownianH,ENNReal.ofReal_mul hp0,
      ENNReal.ofReal_div_of_pos (x.property.2 0)]
  · have hy0 : y ≤ 0 := le_of_not_gt hy
    simp [besselThreeDensity,hy,w,ENNReal.ofReal_eq_zero.mpr hy0]

/-- The displayed actual density integrates to one. -/
theorem lintegral_besselThreeDensity {t : ℝ≥0} (ht : 0 < t) (x : HalfLineBrownianState) :
    ∫⁻ y, ENNReal.ofReal (besselThreeDensity t x y) = 1 := by
  have hm : Measurable (fun y : HalfLineBrownianState => y.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have he := congrArg (fun μ : Measure ℝ => μ univ) (besselThree_map_eq_withDensity ht x)
  let _ : IsMarkovKernel (besselThree t) := besselThree_semigroup.2.1 t
  rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ,
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at he
  exact he.symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
