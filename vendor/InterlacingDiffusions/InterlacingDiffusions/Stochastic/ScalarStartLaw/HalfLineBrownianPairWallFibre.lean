module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairSupplied
import Mathlib.Tactic

/-! The actual source fibre and its strictly positive normalizer on the
full physical upper chamber, including the start (0,b), b>0. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

abbrev HalfLineBrownianPairWallState := interiorStrictChamber (insert 0 (Ioi (0 : ℝ))) 2

def halfLineBrownianPairWallFibreKernel : Kernel HalfLineBrownianPairWallState HalfLineBrownianPairLive :=
  regularWeightedFibreKernel halfLineBrownianR.isOpen (measurableSet_Ioi.insert 0)
    (isClosed_unequalInterlacing 1) (actualPhysicalDualSpeed (Ioi 0) halfLineBrownianA halfLineBrownianB 1 1)

instance halfLineBrownianPairWallFibreKernel_isSFinite : IsSFiniteKernel halfLineBrownianPairWallFibreKernel :=
  regularWeightedFibreKernel_isSFinite halfLineBrownianR.isOpen (measurableSet_Ioi.insert 0)
    (isClosed_unequalInterlacing 1) actualPhysicalDualSpeed_ne_top

def halfLineBrownianPairWallNormalizer : HalfLineBrownianPairWallState → ℝ≥0∞ :=
  kernelNormalizer halfLineBrownianPairWallFibreKernel (halfLineBrownianH ∘ liveYProjection)

def halfLineBrownianPairWallH (x : HalfLineBrownianPairWallState) : ℝ≥0∞ :=
  ENNReal.ofReal (((x.val 1)^2-(x.val 0)^2)/2)

def halfLineBrownianPairWallLink : Kernel HalfLineBrownianPairWallState HalfLineBrownianPairLive :=
  normalizedLink halfLineBrownianPairWallFibreKernel (halfLineBrownianH ∘ liveYProjection)

theorem halfLineBrownianPairWall_nonneg (x : HalfLineBrownianPairWallState) (i : Fin 2) : 0 ≤ x.val i := by
  rcases x.property.2 i with h | h
  · rw [h]
  · exact h.le

private theorem halfLineBrownianPairWall_eval_volume :
    Measure.map (fun y : Fin 1 → ℝ => y 0) volume = (volume : Measure ℝ) := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).map_eq
  change Measure.map (fun z : Fin 1 → ℝ => z default) _ = _ at h
  rw [show (default : Fin 1) = 0 by omega] at h
  exact h

/-- The actual unnormalized physical link has the correct Lebesgue fibre
also when its first upper coordinate is the reflecting endpoint. -/
theorem halfLineBrownianPairWall_fibre_map (x : HalfLineBrownianPairWallState) :
    Measure.map (fun z : HalfLineBrownianPairLive => z.val.2 0) (halfLineBrownianPairWallFibreKernel x) =
      (volume : Measure ℝ).restrict (Icc (x.val 0) (x.val 1)) := by
  let eval0 : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → ℝ := fun z => z.2 0
  have hmEval : Measurable eval0 := (measurable_pi_apply 0).comp measurable_snd
  change Measure.map (eval0 ∘ Subtype.val) _ = _
  unfold halfLineBrownianPairWallFibreKernel
  rw [← Measure.map_map hmEval measurable_subtype_coe,
    map_regularWeightedFibreKernel halfLineBrownianR.isOpen (measurableSet_Ioi.insert 0)
      (isClosed_unequalInterlacing 1)
      (measurable_actualPhysicalDualSpeed halfLineBrownianR (by norm_num : (1 : ℝ) ∈ Ioi 0) 1)
      actualPhysicalDualSpeed_ne_top x,
    Measure.map_map hmEval (show Measurable (Prod.mk x.val : (Fin 1 → ℝ) → _) from
      measurable_const.prodMk measurable_id),
    OneWallLifetimeKernelFamily.restrict_regularLiveYFibre_unequal_eq
      (W := halfLineBrownianCanonicalFamilies.reflecting) halfLineBrownianR halfLineBrownianD x]
  have hd : (fun y : Fin 1 → ℝ => ∏ i,
      actualPhysicalDualSpeed (Ioi 0) halfLineBrownianA halfLineBrownianB 1 1 (y i))
      =ᵐ[volume.restrict (fibre x.val)] (fun _ => 1) := by
    filter_upwards [OneWallLifetimeKernelFamily.ae_strictInterior_oneWall_fibre
      (W := halfLineBrownianCanonicalFamilies.reflecting) halfLineBrownianR halfLineBrownianD
      x.val x.property.2 x.property.1.monotone] with y hy
    simp [actualPhysicalDualSpeed,indicator_of_mem (hy.2 0)]
  rw [withDensity_congr_ae hd,withDensity_const,one_smul,halfLineBrownianPair_fibre]
  change Measure.map (fun y : Fin 1 → ℝ => y 0)
    (volume.restrict ((fun y : Fin 1 → ℝ => y 0) ⁻¹' Icc (x.val 0) (x.val 1))) = _
  rw [← Measure.restrict_map (measurable_pi_apply 0) measurableSet_Icc,halfLineBrownianPairWall_eval_volume]

/-- The actual integral equals the printed h even at x₁=0. -/
theorem halfLineBrownianPairWall_normalizer_eq (x : HalfLineBrownianPairWallState) :
    halfLineBrownianPairWallNormalizer x = halfLineBrownianPairWallH x := by
  have hm : Measurable (fun z : HalfLineBrownianPairLive => z.val.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp measurable_subtype_coe)
  change (∫⁻ z, ENNReal.ofReal (z.val.2 0) ∂halfLineBrownianPairWallFibreKernel x) = _
  rw [← lintegral_map (show Measurable (fun y : ℝ => ENNReal.ofReal y) from measurable_id.ennreal_ofReal) hm,halfLineBrownianPairWall_fibre_map,
    halfLineBrownianPair_integral (halfLineBrownianPairWall_nonneg x 0)
      ((x.property.1 (by decide : (0 : Fin 2) < 1)).le)]
  rfl

theorem halfLineBrownianPairWall_normalizer_pos_finite (x : HalfLineBrownianPairWallState) :
    0 < halfLineBrownianPairWallNormalizer x ∧ halfLineBrownianPairWallNormalizer x < ∞ := by
  rw [halfLineBrownianPairWall_normalizer_eq]
  have h0 := halfLineBrownianPairWall_nonneg x 0
  have h01 := x.property.1 (by decide : (0 : Fin 2) < 1)
  have hp : 0 < ((x.val 1)^2-(x.val 0)^2)/2 := by nlinarith
  exact ⟨ENNReal.ofReal_pos.mpr hp,ENNReal.ofReal_lt_top⟩

/-- Probability of the actual normalized link on the full physical chamber. -/
theorem halfLineBrownianPairWallLink_isMarkov : IsMarkovKernel halfLineBrownianPairWallLink := by
  apply isMarkovKernel_normalizedLink halfLineBrownianPairWallFibreKernel
  · exact (((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal).comp measurable_liveYProjection
  · exact halfLineBrownianPairWall_normalizer_pos_finite

/-- The actual lower fibre is the literal source density at every physical
strict start, including (0,b). -/
theorem halfLineBrownianPairWallLink_map (x : HalfLineBrownianPairWallState) :
    Measure.map (fun z : HalfLineBrownianPairLive => z.val.2 0) (halfLineBrownianPairWallLink x) =
      halfLineBrownianPairInitialMeasure (x.val 0) (x.val 1) := by
  have hEval : Measurable (fun z : HalfLineBrownianPairLive => z.val.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp measurable_subtype_coe)
  have hh : Measurable (halfLineBrownianH ∘ (liveYProjection : HalfLineBrownianPairLive → HalfLineBrownianState)) :=
    (((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal).comp measurable_liveYProjection
  rw [halfLineBrownianPairWallLink,normalizedLink_apply _ hh]
  let w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal y / halfLineBrownianPairWallNormalizer x
  have hw : Measurable w := measurable_id.ennreal_ofReal.div_const _
  change Measure.map _ ((halfLineBrownianPairWallFibreKernel x).withDensity
    (w ∘ (fun z : HalfLineBrownianPairLive => z.val.2 0))) = _
  rw [map_withDensity_observable _ _ w hEval hw,halfLineBrownianPairWall_fibre_map]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  change ENNReal.ofReal y / halfLineBrownianPairWallNormalizer x = _
  rw [halfLineBrownianPairWall_normalizer_eq]
  have h0 := halfLineBrownianPairWall_nonneg x 0
  have h01 := x.property.1 (by decide : (0 : Fin 2) < 1)
  have hp : 0 < ((x.val 1)^2-(x.val 0)^2)/2 := by nlinarith
  change ENNReal.ofReal y / ENNReal.ofReal (((x.val 1)^2-(x.val 0)^2)/2) = _
  rw [← ENNReal.ofReal_div_of_pos hp]
  congr 1
  field_simp

end InterlacingDiffusions.Stochastic.ScalarStartLaw
