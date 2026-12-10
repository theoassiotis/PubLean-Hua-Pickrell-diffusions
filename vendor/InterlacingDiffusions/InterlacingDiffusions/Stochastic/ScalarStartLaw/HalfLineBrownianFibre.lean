module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianKernel
import Mathlib.Tactic

/-! The literal unit-speed fibre in Proposition 3.5 is uniform on [0,x]. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

abbrev HalfLineBrownianState := interiorStrictChamber (Ioi (0 : ℝ)) 1
abbrev HalfLineBrownianLive := interlacingLiveSet
  {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | equalInterlaces z.1 z.2} (Ioi 0) (Ioi 0)

/-- Source rank-one normalizer. -/
def halfLineBrownianH (x : HalfLineBrownianState) : ℝ≥0∞ := ENNReal.ofReal (x.val 0)

private theorem halfLineBrownian_strictMono (y : Fin 1 → ℝ) : StrictMono y := by
  intro i j hij
  have he : i = j := by omega
  exact (not_lt_of_ge he.ge hij).elim

theorem halfLineBrownian_equalInitialFibre (x : Fin 1 → ℝ) :
    equalInitialFibre (Ioi 0) x = (fun y : Fin 1 → ℝ => y 0) ⁻¹' Ioc 0 (x 0) := by
  ext y
  constructor
  · intro h
    exact ⟨h.2 0,h.1.1 0⟩
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      have he : i = 0 := Fin.eq_zero i
      simpa only [he] using h.2
    · intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      omega
    · intro i
      have he : i = 0 := Fin.eq_zero i
      change 0 < y i
      simpa only [he] using h.1

private theorem halfLineBrownian_eval_volume :
    Measure.map (fun y : Fin 1 → ℝ => y 0) volume = (volume : Measure ℝ) := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).map_eq
  change Measure.map (fun z : Fin 1 → ℝ => z default) _ = _ at h
  rw [show (default : Fin 1) = 0 by omega] at h
  exact h

/-- The actual initial-fibre integral is x, without a supplied harmonicity premise. -/
theorem halfLineBrownian_normalizer (x : HalfLineBrownianState) :
    actualAbsorbingLeftEqualNormalizer (n := 0) (c := 1) (k := 1)
      halfLineBrownianR (fun _ => 1) x = halfLineBrownianH x := by
  obtain ⟨hbar,hm,hb,hform⟩ := actualAbsorbingLeftEqualNormalizer_eq_lintegral
    (n := 0) halfLineBrownianR (by norm_num : (1 : ℝ) ∈ Ioi 0) (fun _ => 1) measurable_const
  rw [hform x]
  have hInt : (fun y : Fin 1 → ℝ =>
      (∏ i, actualPhysicalDualSpeed (Ioi 0) halfLineBrownianA halfLineBrownianB 1 1 (y i)) * hbar y)
      =ᵐ[volume.restrict (equalInitialFibre (Ioi 0) x.val)] (fun _ => 1) := by
    filter_upwards [ae_restrict_mem (measurableSet_equalInitialFibre measurableSet_Ioi x.val)] with y hy
    have hybar : hbar y = 1 := hb ⟨y,halfLineBrownian_strictMono y,hy.2⟩
    simp only [hybar,Fin.prod_univ_one]
    simp [actualPhysicalDualSpeed,indicator_of_mem (hy.2 0)]
  rw [lintegral_congr_ae hInt]
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]
  rw [halfLineBrownian_equalInitialFibre]
  rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioc,halfLineBrownian_eval_volume]
  simp [halfLineBrownianH,Real.volume_Ioc]

/-- Strict finite positivity of the actual source fibre integral. -/
theorem halfLineBrownian_normalizer_pos_finite (x : HalfLineBrownianState) :
    0 < actualAbsorbingLeftEqualNormalizer (n := 0) (c := 1) (k := 1)
      halfLineBrownianR (fun _ => 1) x ∧
    actualAbsorbingLeftEqualNormalizer (n := 0) (c := 1) (k := 1)
      halfLineBrownianR (fun _ => 1) x < ∞ := by
  rw [halfLineBrownian_normalizer]
  exact ⟨ENNReal.ofReal_pos.mpr (x.property.2 0), ENNReal.ofReal_lt_top⟩

/-- The unnormalized physical fibre has literal Lebesgue lower marginal. -/
theorem halfLineBrownian_fibre_map (x : HalfLineBrownianState) :
    Measure.map (fun z : HalfLineBrownianLive => z.val.2 0)
      (physicalWeightedFibreKernel halfLineBrownianR.isOpen (isClosed_equalInterlacing 1)
        (actualPhysicalDualSpeed (Ioi 0) halfLineBrownianA halfLineBrownianB 1 1) x) =
      (volume : Measure ℝ).restrict (Ioc 0 (x.val 0)) := by
  let eval0 : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → ℝ := fun z => z.2 0
  have hmEval : Measurable eval0 := (measurable_pi_apply 0).comp measurable_snd
  change Measure.map (eval0 ∘ Subtype.val) _ = _
  rw [← Measure.map_map hmEval measurable_subtype_coe,
    map_physicalWeightedFibreKernel halfLineBrownianR.isOpen (isClosed_equalInterlacing 1)
      (measurable_actualPhysicalDualSpeed halfLineBrownianR (by norm_num : (1 : ℝ) ∈ Ioi 0) 1)
      (actualPhysicalDualSpeed_ne_top) x,
    Measure.map_map hmEval (show Measurable (Prod.mk x.val : (Fin 1 → ℝ) → _) from
      measurable_const.prodMk measurable_id),
    restrict_physicalLiveYFibre_equal_eq x]
  have hd : (fun y : Fin 1 → ℝ => ∏ i,
      actualPhysicalDualSpeed (Ioi 0) halfLineBrownianA halfLineBrownianB 1 1 (y i))
      =ᵐ[volume.restrict (equalInitialFibre (Ioi 0) x.val)] (fun _ => 1) := by
    filter_upwards [ae_restrict_mem (measurableSet_equalInitialFibre measurableSet_Ioi x.val)] with y hy
    simp [actualPhysicalDualSpeed,indicator_of_mem (hy.2 0)]
  rw [withDensity_congr_ae hd,withDensity_const,one_smul,halfLineBrownian_equalInitialFibre]
  change Measure.map (fun y : Fin 1 → ℝ => y 0)
    (volume.restrict ((fun y : Fin 1 → ℝ => y 0) ⁻¹' Ioc 0 (x.val 0))) = _
  rw [← Measure.restrict_map (measurable_pi_apply 0) measurableSet_Ioc,halfLineBrownian_eval_volume]

/-- The source initial lower coordinate is genuinely uniform on [0,x]. -/
theorem halfLineBrownian_normalizedLink_map (x : HalfLineBrownianState) :
    Measure.map (fun z : HalfLineBrownianLive => z.val.2 0)
      (actualAbsorbingLeftEqualNormalizedLink (n := 0) (c := 1) (k := 1)
        halfLineBrownianR (fun _ => 1) x) =
      (halfLineBrownianH x)⁻¹ • (volume : Measure ℝ).restrict (Icc 0 (x.val 0)) := by
  let κ := physicalWeightedFibreKernel halfLineBrownianR.isOpen (isClosed_equalInterlacing 1)
    (actualPhysicalDualSpeed (Ioi 0) halfLineBrownianA halfLineBrownianB 1 1)
  let _ : IsSFiniteKernel κ := physicalWeightedFibreKernel_isSFinite halfLineBrownianR.isOpen
    (isClosed_equalInterlacing 1) actualPhysicalDualSpeed_ne_top
  have hH : kernelNormalizer κ (fun _ => 1) x = halfLineBrownianH x := halfLineBrownian_normalizer x
  change Measure.map _ (normalizedLink κ (fun _ => 1) x) = _
  rw [normalizedLink_apply κ measurable_const,hH]
  simp only [one_div]
  have hEval : Measurable (fun z : HalfLineBrownianLive => z.val.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp measurable_subtype_coe)
  rw [withDensity_const,Measure.map_smul _ hEval.aemeasurable,
    halfLineBrownian_fibre_map,restrict_Ioc_eq_restrict_Icc]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
