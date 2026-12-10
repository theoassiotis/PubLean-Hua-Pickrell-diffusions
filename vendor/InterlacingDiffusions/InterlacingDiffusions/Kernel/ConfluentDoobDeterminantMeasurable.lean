module

public import InterlacingDiffusions.Kernel.CoalescingDoobEntrance

/-! The joint measurability of the strict Doob density follows from the
literal scalar Lebesgue density and the determinant weight. -/

@[expose] public section
noncomputable section

open Set Function MeasureTheory
open scoped NNReal

namespace InterlacingDiffusions

theorem measurable_determinantKernel_interior_of_scalar
    {I : Set ℝ} {n : ℕ} {p : ℝ → ℝ → ℝ} (hp : Measurable (uncurry p)) :
    Measurable (fun q : interiorStrictChamber I n × interiorStrictChamber I n =>
      determinantKernel p q.1.val q.2.val) := by
  let C := interiorStrictChamber I n
  unfold determinantKernel
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply measurable_const.mul
  apply Finset.measurable_fun_prod
  intro i _
  have h₁ : Measurable (fun q : C × C => q.1.val (σ i)) :=
    (measurable_pi_apply (σ i)).comp (measurable_subtype_coe.comp measurable_fst)
  have h₂ : Measurable (fun q : C × C => q.2.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)
  exact hp.comp (h₁.prodMk h₂)

theorem measurable_strictDoobDeterminantDensity_of_scalar
    {I : Set ℝ} {n : ℕ} {p : ℝ≥0 → ℝ → ℝ → ℝ} (h : Fin n → ℝ → ℝ) (rate : ℝ)
    {t : ℝ≥0} (hp : Measurable (uncurry (p t)))
    (hh : Measurable (fun z : interiorStrictChamber I n => evaluationDeterminant h z.val)) :
    Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)) := by
  let C := interiorStrictChamber I n
  have hdet := measurable_determinantKernel_interior_of_scalar (I := I) (n := n) hp
  change Measurable (fun q : C × C => ENNReal.ofReal
    (Real.exp (-rate * (t : ℝ)) * evaluationDeterminant h q.2.val *
      (determinantKernel (p t) q.1.val q.2.val / evaluationDeterminant h q.1.val)))
  exact ((measurable_const.mul (hh.comp measurable_snd)).mul
    (hdet.div (hh.comp measurable_fst))).ennreal_ofReal

end InterlacingDiffusions
