module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BesselThreeDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobContinuousCoupling
import Mathlib.Tactic

/-! The literal fibre normalizer and density in Proposition 3.6.
The scalar interval results include a=0; the actual normalized source
kernel here has the checked strict-interior upper starting carrier. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

abbrev HalfLineBrownianPairState := interiorStrictChamber (Ioi (0 : ℝ)) 2

def halfLineBrownianPairH (x : HalfLineBrownianPairState) : ℝ≥0∞ :=
  ENNReal.ofReal (((x.val 1)^2-(x.val 0)^2)/2)

/-- The source initial lower density, meaningful also at the physical wall a=0. -/
def halfLineBrownianPairInitialMeasure (a b : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Icc a b)).withDensity
    (fun y => ENNReal.ofReal (2*y/(b^2-a^2)))

theorem halfLineBrownianPair_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ y in Icc a b, ENNReal.ofReal y = ENNReal.ofReal ((b^2-a^2)/2) := by
  have hi : IntegrableOn (fun y : ℝ => y) (Icc a b) := continuous_id.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,integral_id]
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    exact ha.trans hy.1

/-- Unit mass of the literal printed density, including a=0. -/
theorem halfLineBrownianPairInitialMeasure_univ {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    halfLineBrownianPairInitialMeasure a b univ = 1 := by
  have hd : 0 < b^2-a^2 := by nlinarith
  have hi : IntegrableOn (fun y : ℝ => 2*y/(b^2-a^2)) (Icc a b) :=
    ((continuous_const.mul continuous_id).div_const _).continuousOn.integrableOn_Icc
  have hn : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Icc a b)), 0 ≤ 2*y/(b^2-a^2) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    exact div_nonneg (mul_nonneg (by norm_num) (ha.trans hy.1)) hd.le
  rw [halfLineBrownianPairInitialMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,integral_div,integral_const_mul,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le,integral_id]
  have he : (2*((b^2-a^2)/2))/(b^2-a^2) = (1 : ℝ) := by
    field_simp [hd.ne']
  rw [he,ENNReal.ofReal_one]

theorem halfLineBrownianPair_fibre (x : Fin 2 → ℝ) :
    fibre x = (fun y : Fin 1 → ℝ => y 0) ⁻¹' Icc (x 0) (x 1) := by
  ext y
  constructor
  · intro hy
    exact ⟨hy.1 0,hy.2 0⟩
  · intro hy
    constructor <;> intro i
    · have he : i = 0 := Fin.eq_zero i
      simpa [he,lower] using hy.1
    · have he : i = 0 := Fin.eq_zero i
      simpa [he,upper] using hy.2

private theorem halfLineBrownianPair_eval_volume :
    Measure.map (fun y : Fin 1 → ℝ => y 0) volume = (volume : Measure ℝ) := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).map_eq
  change Measure.map (fun z : Fin 1 → ℝ => z default) _ = _ at h
  rw [show (default : Fin 1) = 0 by omega] at h
  exact h

private theorem halfLineBrownianPair_map_fibre (x : Fin 2 → ℝ) :
    Measure.map (fun y : Fin 1 → ℝ => y 0) (volume.restrict (fibre x)) =
      (volume : Measure ℝ).restrict (Icc (x 0) (x 1)) := by
  rw [halfLineBrownianPair_fibre,← Measure.restrict_map (measurable_pi_apply 0) measurableSet_Icc,
    halfLineBrownianPair_eval_volume]

/-- The actual source normalizer is exactly one half of the difference of squares. -/
theorem halfLineBrownianPair_normalizer (x : HalfLineBrownianPairState) :
    actualOneWallUnequalNormalizer (wall := 0) (a := halfLineBrownianA) (b := halfLineBrownianB)
      (c := 1) (k := 1) (n := 0) halfLineBrownianR.isOpen halfLineBrownianH x = halfLineBrownianPairH x := by
  have hm : Measurable halfLineBrownianH :=
    ((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal
  obtain ⟨hbar,hbarM,hbarH,hform⟩ := OneWallLifetimeKernelFamily.actualOneWallUnequalNormalizer_eq_lintegral
    (W := halfLineBrownianCanonicalFamilies.reflecting) (k := 1) halfLineBrownianR halfLineBrownianD
    (by norm_num : (1 : ℝ) ∈ Ioi 0) halfLineBrownianH hm
  rw [hform x]
  have hEq : (fun y : Fin 1 → ℝ =>
      (∏ i, actualPhysicalDualSpeed (Ioi 0) halfLineBrownianA halfLineBrownianB 1 1 (y i))*hbar y)
      =ᵐ[volume.restrict (fibre x.val)] (fun y => ENNReal.ofReal (y 0)) := by
    filter_upwards [ae_restrict_mem (measurableSet_fibre x.val)] with y hy
    have hY : ∀ i, y i ∈ Ioi (0 : ℝ) := by
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact (x.property.2 0).trans_le (hy.1 0)
    have hS : StrictMono y := by
      intro i j hij
      have he : i = j := by omega
      exact (not_lt_of_ge he.ge hij).elim
    have hh := hbarH ⟨y,hS,hY⟩
    simp only [halfLineBrownianH] at hh
    rw [hh]
    simp [actualPhysicalDualSpeed,indicator_of_mem (hY 0)]
  rw [lintegral_congr_ae hEq]
  calc
    _ = ∫⁻ y, ENNReal.ofReal y ∂Measure.map (fun y : Fin 1 → ℝ => y 0) (volume.restrict (fibre x.val)) :=
      (lintegral_map measurable_id.ennreal_ofReal (measurable_pi_apply 0)).symm
    _ = _ := by
      rw [halfLineBrownianPair_map_fibre,halfLineBrownianPair_integral (x.property.2 0).le
        ((x.property.1 (by decide : (0 : Fin 2) < 1)).le)]
      rfl

theorem halfLineBrownianPair_normalizer_pos_finite (x : HalfLineBrownianPairState) :
    0 < actualOneWallUnequalNormalizer (wall := 0) (a := halfLineBrownianA) (b := halfLineBrownianB)
      (c := 1) (k := 1) (n := 0) halfLineBrownianR.isOpen halfLineBrownianH x ∧
    actualOneWallUnequalNormalizer (wall := 0) (a := halfLineBrownianA) (b := halfLineBrownianB)
      (c := 1) (k := 1) (n := 0) halfLineBrownianR.isOpen halfLineBrownianH x < ∞ := by
  rw [halfLineBrownianPair_normalizer]
  have h0 : 0 < x.val 0 := x.property.2 0
  have h01 := x.property.1 (by decide : (0 : Fin 2) < 1)
  have hp : 0 < ((x.val 1)^2-(x.val 0)^2)/2 := by nlinarith
  exact ⟨ENNReal.ofReal_pos.mpr hp,ENNReal.ofReal_lt_top⟩

abbrev HalfLineBrownianPairLive := interlacingLiveSet
  {z : (Fin 2 → ℝ) × (Fin 1 → ℝ) | unequalInterlaces z.1 z.2} (insert 0 (Ioi 0)) (Ioi 0)

/-- The actual normalized source fibre has exactly the printed 2y/(x₂²-x₁²) law. -/
theorem halfLineBrownianPair_normalizedLink_map (x : HalfLineBrownianPairState) :
    Measure.map (fun z : HalfLineBrownianPairLive => z.val.2 0)
      (actualOneWallUnequalNormalizedLink (wall := 0) (a := halfLineBrownianA) (b := halfLineBrownianB)
        (c := 1) (k := 1) (n := 0) halfLineBrownianR.isOpen halfLineBrownianH x) =
      halfLineBrownianPairInitialMeasure (x.val 0) (x.val 1) := by
  let eval0 : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → ℝ := fun z => z.2 0
  have hmEval : Measurable eval0 := (measurable_pi_apply 0).comp measurable_snd
  have hH : Measurable halfLineBrownianH :=
    ((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal
  have hbar : Measurable (fun y : Fin 1 → ℝ => ENNReal.ofReal (y 0)) :=
    (measurable_pi_apply 0).ennreal_ofReal
  have hMap := OneWallLifetimeKernelFamily.map_actualOneWallUnequalNormalizedLink_eq_fibre
    (W := halfLineBrownianCanonicalFamilies.reflecting) halfLineBrownianR halfLineBrownianD
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (0 : ℝ) < 1) halfLineBrownianH hH
    (fun y => ENNReal.ofReal (y 0)) hbar (fun _ => rfl) x
  change Measure.map (eval0 ∘ Subtype.val) _ = _
  rw [← Measure.map_map hmEval measurable_subtype_coe,hMap,
    Measure.map_map hmEval (show Measurable (Prod.mk x.val : (Fin 1 → ℝ) → _) from
      measurable_const.prodMk measurable_id)]
  simp only [halfLineBrownian_scaleDensity,Finset.prod_const_one,ENNReal.ofReal_one,one_mul,
    halfLineBrownianPair_normalizer]
  let w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal y / halfLineBrownianPairH x
  have hw : Measurable w := measurable_id.ennreal_ofReal.div_const _
  change Measure.map (fun y : Fin 1 → ℝ => y 0)
    ((volume.restrict (fibre x.val)).withDensity (w ∘ (fun y : Fin 1 → ℝ => y 0))) = _
  rw [map_withDensity_observable _ _ w (measurable_pi_apply 0) hw,halfLineBrownianPair_map_fibre]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  have h0 : 0 < x.val 0 := x.property.2 0
  have h01 := x.property.1 (by decide : (0 : Fin 2) < 1)
  have hd : 0 < (x.val 1)^2-(x.val 0)^2 := by nlinarith
  change ENNReal.ofReal y / ENNReal.ofReal (((x.val 1)^2-(x.val 0)^2)/2) = _
  rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < ((x.val 1)^2-(x.val 0)^2)/2)]
  congr 1
  field_simp

end InterlacingDiffusions.Stochastic.ScalarStartLaw
