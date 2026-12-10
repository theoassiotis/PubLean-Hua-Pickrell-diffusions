module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! A joint integrable killed time observable controls every positive
restart stopped before the common terminal horizon. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic

/-- The accumulated observable on a stopped positive restart is integrable
and its expectation is bounded by the full killed accumulation. The actual
shift need only agree strictly before the stopping time. -/
theorem integrable_stopped_shift_timeIntegral_of_joint
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {T : ℝ≥0} (s : ℝ≥0) (ρ : Ω → ℝ≥0) (hρ : Measurable ρ)
    (hCap : ∀ ω, s+ρ ω ≤ T)
    (G : ℝ × Ω → ℝ)
    (hG : Integrable G ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P))
    (hNonneg : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P, 0 ≤ G z)
    (F : ℝ≥0 → Ω → ℝ)
    (hShift : ∀ᵐ ω ∂P, ∀ r ∈ Ioo (0 : ℝ) (ρ ω : ℝ),
      F r.toNNReal ω = G ((s : ℝ)+r,ω)) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), F r.toNNReal ω) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), F r.toNNReal ω) ∂P) ≤
        ∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), G (r,ω)) ∂P := by
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (T : ℝ))
  let V (ω : Ω) := Ioc (s : ℝ) ((s : ℝ)+(ρ ω : ℝ))
  let D : Set (ℝ × Ω) := {q | q.1 ∈ V q.2}
  let H := D.indicator G
  have hD : MeasurableSet D := by
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst
        (measurable_const.add (NNReal.continuous_coe.measurable.comp (hρ.comp measurable_snd))))
  have hH : Integrable H (ν.prod P) := hG.indicator hD
  have hHG : H ≤ᵐ[ν.prod P] G := by
    filter_upwards [hNonneg] with q hq
    change D.indicator G q ≤ G q
    by_cases h : q ∈ D
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact hq
  have hWindow (ω : Ω) : V ω ⊆ Ioc (0 : ℝ) (T : ℝ) := by
    intro r hr
    have hST : (s : ℝ)+(ρ ω : ℝ) ≤ (T : ℝ) := by exact_mod_cast hCap ω
    exact ⟨s.coe_nonneg.trans_lt hr.1,hr.2.trans hST⟩
  have hActual : (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), F r.toNNReal ω) =ᵐ[P]
      (fun ω => ∫ r, H (r,ω) ∂ν) := by
    filter_upwards [hShift] with ω hω
    have hs : (s : ℝ) ≤ (s : ℝ)+(ρ ω : ℝ) := le_add_of_nonneg_right (ρ ω).coe_nonneg
    have ht := intervalIntegral.integral_comp_add_left
      (fun r : ℝ => G (r,ω)) (s : ℝ) (a := 0) (b := (ρ ω : ℝ))
    have hMoved : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), G ((s : ℝ)+r,ω)) =
        ∫ r in V ω, G (r,ω) := by
      simpa only [V,intervalIntegral.integral_of_le (ρ ω).coe_nonneg,
        intervalIntegral.integral_of_le hs,add_zero] using ht
    have hMask : (fun r : ℝ => H (r,ω)) = (V ω).indicator (fun r => G (r,ω)) := rfl
    calc
      _ = ∫ r in Ioo (0 : ℝ) (ρ ω : ℝ), F r.toNNReal ω := integral_Ioc_eq_integral_Ioo
      _ = ∫ r in Ioo (0 : ℝ) (ρ ω : ℝ), G ((s : ℝ)+r,ω) :=
        setIntegral_congr_fun measurableSet_Ioo hω
      _ = ∫ r in V ω, G (r,ω) := integral_Ioc_eq_integral_Ioo.symm.trans hMoved
      _ = _ := by
        rw [hMask,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (hWindow ω)]
  refine ⟨hH.integral_prod_right.congr hActual.symm,?_⟩
  rw [integral_congr_ae hActual,← integral_prod_symm H hH,← integral_prod_symm G hG]
  exact integral_mono_ae hH hG hHG

/-- The same stopped estimate applies to a nonnegative killed observable
with an integrable pointwise majorant, such as an absolute drift controlled
by a constant and the inverse gaps. -/
theorem integrable_stopped_shift_timeIntegral_of_joint_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {T : ℝ≥0} (s : ℝ≥0) (ρ : Ω → ℝ≥0) (hρ : Measurable ρ)
    (hCap : ∀ ω, s+ρ ω ≤ T)
    (G H : ℝ × Ω → ℝ)
    (hG : Integrable G ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P))
    (hH : AEStronglyMeasurable H ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P))
    (hNonneg : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P, 0 ≤ H z)
    (hLe : H ≤ᵐ[(volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P] G)
    (F : ℝ≥0 → Ω → ℝ)
    (hShift : ∀ᵐ ω ∂P, ∀ r ∈ Ioo (0 : ℝ) (ρ ω : ℝ),
      F r.toNNReal ω = H ((s : ℝ)+r,ω)) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), F r.toNNReal ω) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), F r.toNNReal ω) ∂P) ≤
        ∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), G (r,ω)) ∂P := by
  have hHI := hG.mono_nonneg hH hNonneg hLe
  obtain ⟨hI,hMean⟩ := integrable_stopped_shift_timeIntegral_of_joint P s ρ hρ hCap
    H hHI hNonneg F hShift
  refine ⟨hI,hMean.trans ?_⟩
  rw [← integral_prod_symm H hHI,← integral_prod_symm G hG]
  exact integral_mono_ae hHI hG hLe

end InterlacingDiffusions.Stochastic
