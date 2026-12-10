module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallLaw
import Mathlib.Tactic

/-! The strict interior lower fibre representation at a physical upper
start and its pushforward to the literal physical link. -/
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

/-- Strict source sample fibre at a physical upper start. -/
abbrev HalfLineBrownianPairWallInitialFibre (x : HalfLineBrownianPairWallState) := ↥(strictFibre x.val)

/-- Literal pair map from the strict fibre, retaining the physical endpoint in X. -/
def halfLineBrownianPairWallInitialPair (x : HalfLineBrownianPairWallState)
    (y : HalfLineBrownianPairWallInitialFibre x) : HalfLineBrownianPairLive := by
  refine ⟨(x.val,y.val),?_,?_,x.property.2,?_⟩
  · intro i; exact ⟨(y.property i).1.le,(y.property i).2.le⟩
  · intro i j hij
    have he : i=j := by omega
    exact (not_lt_of_ge he.ge hij).elim
  · intro i
    exact (halfLineBrownianPairWall_nonneg x _).trans_lt (y.property i).1

theorem measurableEmbedding_halfLineBrownianPairWallInitialPair (x : HalfLineBrownianPairWallState) :
    MeasurableEmbedding (halfLineBrownianPairWallInitialPair x) := by
  let e := halfLineBrownianPairWallInitialPair x
  have hCar : MeasurableSet (HalfLineBrownianPairLive : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))) :=
    measurableSet_regularWeightedLiveCarrier measurableSet_Ioi (measurableSet_Ioi.insert 0)
      (isClosed_unequalInterlacing 1).measurableSet
  let hEmb := MeasurableEmbedding.subtype_coe hCar
  have he : MeasurableEmbedding (Subtype.val ∘ e) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_strictFibre x.val)).prodMk_left x.val
  refine ⟨fun _ _ hz => he.injective (congrArg Subtype.val hz),hEmb.measurable_comp_iff.mp he.measurable,?_⟩
  intro U hU
  exact hEmb.measurableSet_image.mp (by rw [← image_comp]; exact he.measurableSet_image.mpr hU)

/-- The actual normalized source law on a strict sample fibre at the wall. -/
def halfLineBrownianPairWallInitialFibreMeasure (x : HalfLineBrownianPairWallState) :
    Measure (HalfLineBrownianPairWallInitialFibre x) :=
  Measure.comap (halfLineBrownianPairWallInitialPair x) (halfLineBrownianPairWallLink x)

theorem map_halfLineBrownianPairWallInitialFibreMeasure (x : HalfLineBrownianPairWallState) :
    (halfLineBrownianPairWallInitialFibreMeasure x).map (halfLineBrownianPairWallInitialPair x) =
      halfLineBrownianPairWallLink x := by
  unfold halfLineBrownianPairWallInitialFibreMeasure
  rw [(measurableEmbedding_halfLineBrownianPairWallInitialPair x).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  have hStrict : ∀ᵐ y ∂halfLineBrownianPairInitialMeasure (x.val 0) (x.val 1),
      y ∈ Ioo (x.val 0) (x.val 1) := by
    have hBase : ∀ᵐ y ∂volume.restrict (Icc (x.val 0) (x.val 1)), y ∈ Ioo (x.val 0) (x.val 1) := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    exact hBase.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have he : Measurable (fun z : HalfLineBrownianPairLive => z.val.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp measurable_subtype_coe)
  rw [← halfLineBrownianPairWallLink_map x] at hStrict
  have hStrict' := (ae_map_iff he.aemeasurable measurableSet_Ioo).mp hStrict
  filter_upwards [halfLineBrownianPairWallLink_upper x,hStrict'] with z hx hz
  have hF : z.val.2 ∈ strictFibre x.val := by
    intro i
    have hi : i=0 := Fin.eq_zero i
    subst i
    exact hz
  exact ⟨⟨z.val.2,hF⟩,Subtype.ext (Prod.ext hx.symm rfl)⟩

theorem isProbabilityMeasure_halfLineBrownianPairWallInitialFibreMeasure (x : HalfLineBrownianPairWallState) :
    IsProbabilityMeasure (halfLineBrownianPairWallInitialFibreMeasure x) := by
  let _ : IsMarkovKernel halfLineBrownianPairWallLink := halfLineBrownianPairWallLink_isMarkov
  have hm := congrArg (fun ν : Measure HalfLineBrownianPairLive => ν univ)
    (map_halfLineBrownianPairWallInitialFibreMeasure x)
  rw [Measure.map_apply (measurableEmbedding_halfLineBrownianPairWallInitialPair x).measurable
    MeasurableSet.univ,preimage_univ] at hm
  exact ⟨hm.trans measure_univ⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
