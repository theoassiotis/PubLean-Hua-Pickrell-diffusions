module

public import InterlacingDiffusions.Stochastic.IntervalPushItoTest
public import InterlacingDiffusions.Reflection.IntervalPushRegularizedContact

/-! The pathwise bounds on the terms of the interval-push Itô identity. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Reflection
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The diagonal second-order term in the unit-Brownian formula is bounded
by the reciprocal of the actual moving gap. -/
theorem intervalPushItoTest_generatorIntegral_abs_le {ε : ℝ} (hε : ε ≠ 0)
    (X : ℝ≥0 → Fin 3 → ℝ) (hX : Continuous X)
    (h : ∀ t, X t 0 ≤ X t 1 ∧ X t 1 ≤ X t 2 ∧ X t 0 < X t 2) (T : ℝ≥0) :
    |(1/2 : ℝ) * ∑ i : Fin 3, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial (intervalPushItoTest ε) (Sum.inr i) (Sum.inr i)
          (Sum.elim (fun _ => (r.toNNReal : ℝ)) (X r.toNNReal))| ≤
      9 * ∫ r in Ioc (0 : ℝ) (T : ℝ), (X r.toNNReal 2 - X r.toNNReal 0)⁻¹ := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))
  let v (r : ℝ) : (Unit ⊕ Fin 3) → ℝ :=
    Sum.elim (fun _ => (r.toNNReal : ℝ)) (X r.toNNReal)
  let g (r : ℝ) : ℝ := X r.toNNReal 2 - X r.toNNReal 0
  let D (i : Fin 3) (r : ℝ) := vectorSecondPartial (intervalPushItoTest ε)
    (Sum.inr i) (Sum.inr i) (v r)
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact continuous_subtype_val.comp continuous_real_toNNReal
    | inr i => exact ((continuous_apply i).comp hX).comp continuous_real_toNNReal
  have hg : Continuous g := (((continuous_apply 2).comp hX).sub
    ((continuous_apply 0).comp hX)).comp continuous_real_toNNReal
  have hgi : Integrable (fun r => (g r)⁻¹) μ :=
    (hg.inv₀ (fun r => (sub_pos.mpr (h r.toNNReal).2.2).ne')).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hDi (i : Fin 3) : Integrable (D i) μ :=
    ((vectorSecondPartial_continuous _ (contDiff_intervalPushItoTest hε)
      (Sum.inr i) (Sum.inr i)).comp hv).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change |(1/2 : ℝ) * ∑ i, ∫ r, D i r ∂μ| ≤ 9 * ∫ r, (g r)⁻¹ ∂μ
  rw [← integral_finsetSum _ (fun i _ => hDi i), ← integral_const_mul,
    ← integral_const_mul]
  have hb : ∀ᵐ r ∂μ, ‖(1/2 : ℝ) * ∑ i : Fin 3, D i r‖ ≤ 9 * (g r)⁻¹ := by
    refine Eventually.of_forall fun r => ?_
    have hr := intervalPushItoTest_halfLaplacian_abs_le hε (v r)
      (h r.toNNReal).1 (h r.toNNReal).2.1 (h r.toNNReal).2.2
    simpa only [D, g, v, Sum.elim_inr, div_eq_mul_inv, Real.norm_eq_abs, mul_comm, one_mul] using hr
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (hgi.const_mul 9) hb

/-- A derivative weight bounded by two integrates against an actual
increasing continuous push to at most twice its terminal value. -/
theorem stieltjes_Icc_abs_integral_le_two (k : StieltjesFunction ℝ≥0)
    (hk : Continuous k) (hk0 : k 0 = 0) (T : ℝ≥0) (f : ℝ≥0 → ℝ)
    (hf : ∀ t, |f t| ≤ 2) :
    |∫ t in Icc 0 T, f t ∂k.measure| ≤ 2 * k T := by
  have hfin : k.measure (Icc 0 T) < ⊤ := by rw [k.measure_Icc]; exact ENNReal.ofReal_lt_top
  simpa only [Real.norm_eq_abs, stieltjes_real_Icc_of_zero k hk hk0 T] using
    norm_setIntegral_le_of_norm_le_const (f := f) (C := 2) hfin (fun t _ => by
      simpa only [Real.norm_eq_abs] using hf t)

end InterlacingDiffusions.Stochastic
