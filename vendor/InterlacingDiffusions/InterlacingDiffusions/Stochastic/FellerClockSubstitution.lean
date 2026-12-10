module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-! The increasing integral clock transports its time-weighted measure to
Lebesgue measure. This avoids differentiating an inverse clock. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace InterlacingDiffusions.Stochastic

theorem map_clock_withDensity_eq_restrict {A w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : Continuous A) (hStrict : StrictMonoOn A (Icc 0 T)) (hA0 : A 0 = 0)
    (hwpos : ∀ r, 0 ≤ w r) (hwInt : IntegrableOn w (Ioc 0 T))
    (hClock : ∀ t ∈ Icc 0 T, A t = ∫ r in Ioc 0 t, w r) :
    Measure.map A ((volume.restrict (Ioc 0 T)).withDensity (fun r => ENNReal.ofReal (w r))) =
      volume.restrict (Ioc 0 (A T)) := by
  let μ := (volume.restrict (Ioc 0 T)).withDensity (fun r => ENNReal.ofReal (w r))
  have hWeight : ∀ s ∈ Icc 0 T, μ (Ioc 0 s) = ENNReal.ofReal (A s) := by
    intro s hs
    have hsub : Ioc 0 s ⊆ Ioc 0 T := Ioc_subset_Ioc_right hs.2
    dsimp only [μ]
    rw [withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict_of_subset hsub,
      ← ofReal_integral_eq_lintegral_ofReal (hwInt.mono_set hsub) (ae_of_all _ hwpos), ← hClock s hs]
  have hμFin : IsFiniteMeasure μ := by
    constructor
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwInt (ae_of_all _ hwpos)]
    exact ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure (Measure.map A μ) := μ.isFiniteMeasure_map A
  change Measure.map A μ = _
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply hA.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  have hAm : MonotoneOn A (Icc 0 T) := hStrict.monotoneOn
  have hPre := hA.measurable measurableSet_Iic (t := Iic u)
  have hMEq : ∀ s ≤ T, A ⁻¹' Iic u ∩ Ioc 0 T = Ioc 0 s → μ (A ⁻¹' Iic u) = μ (Ioc 0 s) := by
    intro s hs hEq
    dsimp only [μ]
    rw [withDensity_apply _ hPre,Measure.restrict_restrict hPre,hEq,
      withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hs)]
  by_cases hu0 : u ≤ 0
  · have hEmpty : A ⁻¹' Iic u ∩ Ioc 0 T = Ioc 0 (0 : ℝ) := by
      rw [Ioc_self]
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      have hh := hStrict ⟨le_rfl,hT⟩ ⟨hr.2.1.le,hr.2.2⟩ hr.2.1
      rw [hA0] at hh
      exact (not_le_of_gt hh) ((show A r ≤ u from hr.1).trans hu0)
    have hRightEmpty : Iic u ∩ Ioc 0 (A T) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact (not_le_of_gt hr.2.1) (hr.1.trans hu0)
    rw [hMEq 0 hT hEmpty,hWeight 0 ⟨le_rfl,hT⟩,hA0,hRightEmpty,ENNReal.ofReal_zero,measure_empty]
  · by_cases huT : A T ≤ u
    · have hPreFull : A ⁻¹' Iic u ∩ Ioc 0 T = Ioc 0 T := by
        apply inter_eq_right.mpr
        intro r hr
        exact (hAm ⟨hr.1.le,hr.2⟩ ⟨hT,le_rfl⟩ hr.2).trans huT
      have hFull : Iic u ∩ Ioc 0 (A T) = Ioc 0 (A T) := inter_eq_right.mpr fun _ hr => hr.2.trans huT
      rw [hMEq T le_rfl hPreFull,hWeight T ⟨hT,le_rfl⟩,hFull,Real.volume_Ioc,sub_zero]
    · have huIm : u ∈ A '' Icc 0 T := by
        rw [hA.continuousOn.image_Icc_of_monotoneOn hT hAm,hA0]
        exact ⟨(lt_of_not_ge hu0).le,(lt_of_not_ge huT).le⟩
      obtain ⟨s,hs,hsu⟩ := huIm
      have hPrePart : A ⁻¹' Iic u ∩ Ioc 0 T = Ioc 0 s := by
        ext r
        constructor
        · intro hr
          refine ⟨hr.2.1,?_⟩
          exact (hStrict.le_iff_le ⟨hr.2.1.le,hr.2.2⟩ hs).mp (hsu ▸ (show A r ≤ u from hr.1))
        · intro hr
          exact ⟨hsu ▸ hAm ⟨hr.1.le,hr.2.trans hs.2⟩ hs hr.2,⟨hr.1,hr.2.trans hs.2⟩⟩
      have hPart : Iic u ∩ Ioc 0 (A T) = Ioc 0 u := by
        ext r
        exact ⟨fun hr => ⟨hr.2.1,hr.1⟩,fun hr => ⟨hr.2,hr.1,hr.2.trans (lt_of_not_ge huT).le⟩⟩
      rw [hMEq s hs.2 hPrePart,hWeight s hs,hsu,hPart,Real.volume_Ioc,sub_zero]

/-- A change of clock cancels its strictly positive density in a time integral. -/
theorem integral_clock_inverse_eq_integral {A C w g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : Continuous A) (hStrict : StrictMonoOn A (Icc 0 T)) (hA0 : A 0 = 0)
    (hC : Measurable C) (hInv : ∀ r ∈ Ioc 0 T, C (A r) = r)
    (hw : Measurable w) (hwpos : ∀ r, 0 < w r) (hwInt : IntegrableOn w (Ioc 0 T))
    (hClock : ∀ t ∈ Icc 0 T, A t = ∫ r in Ioc 0 t, w r) (hg : Measurable g) :
    (∫ u in Ioc 0 (A T), g (C u) / w (C u)) = ∫ r in Ioc 0 T, g r := by
  let μ := volume.restrict (Ioc 0 T)
  let χ (u : ℝ) := g (C u) / w (C u)
  have hχ : Measurable χ := (hg.comp hC).div (hw.comp hC)
  have hMap := map_clock_withDensity_eq_restrict hT hA hStrict hA0 (fun r => (hwpos r).le) hwInt hClock
  change (∫ u, χ u ∂volume.restrict (Ioc 0 (A T))) = ∫ r, g r ∂μ
  rw [← hMap,integral_map hA.measurable.aemeasurable hχ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only [χ]
  rw [hInv r hr,ENNReal.toReal_ofReal (hwpos r).le,smul_eq_mul]
  field_simp [(hwpos r).ne']


end InterlacingDiffusions.Stochastic
