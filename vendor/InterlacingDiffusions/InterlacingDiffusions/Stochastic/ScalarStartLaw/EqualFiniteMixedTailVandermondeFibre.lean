module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwining
public import InterlacingDiffusions.BrownianLink

/-! The first free lower coordinate and the tail of the physical
finite mixed equal-size fibre have an exact Lebesgue product geometry. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace InterlacingDiffusions

private theorem equalInitialFibre_eq_first_tail_preimage {n : ℕ} {l u : ℝ}
    {x : Fin (n+1) → ℝ} (hx : ∀ i, x i ∈ Ioo l u) :
    equalInitialFibre (Ioo l u) x =
      (fun y : Fin (n+1) → ℝ => (y 0,Fin.tail y)) ⁻¹' (Ioc l (x 0) ×ˢ fibre x) := by
  ext y
  change (equalInterlaces x y ∧ ∀ i, y i ∈ Ioo l u) ↔
    (l < y 0 ∧ y 0 ≤ x 0) ∧ ((∀ i : Fin n, x i.castSucc ≤ y i.succ) ∧
      ∀ i : Fin n, y i.succ ≤ x i.succ)
  constructor
  · intro hy
    exact ⟨⟨(hy.2 0).1,hy.1.1 0⟩,⟨fun i => hy.1.2 i.castSucc i.succ rfl,fun i => hy.1.1 i.succ⟩⟩
  · rintro ⟨⟨hlo,hh⟩,⟨hLower,hUpper⟩⟩
    have hLe : ∀ i, y i ≤ x i := Fin.cases hh hUpper
    refine ⟨⟨hLe,fun i j hij => ?_⟩,?_⟩
    · revert i hij
      refine Fin.cases (fun i hij => by simp at hij) (fun k i hij => ?_) j
      have he : i = k.castSucc := by apply Fin.ext; simpa using hij
      exact he.symm ▸ hLower k
    · refine Fin.cases ⟨hlo,hh.trans_lt (hx 0).2⟩ (fun i => ?_)
      exact ⟨(hx i.castSucc).1.trans_le (hLower i),(hUpper i).trans_lt (hx i.succ).2⟩

/-- Lebesgue measure on the physical finite mixed equal-size fibre has
an independent free first interval and the exact unequal tail box. -/
theorem map_equalInitialFibre_first_tail {n : ℕ} {l u : ℝ}
    {x : Fin (n+1) → ℝ} (hx : ∀ i, x i ∈ Ioo l u) :
    ((volume : Measure (Fin (n+1) → ℝ)).restrict (equalInitialFibre (Ioo l u) x)).map
      (fun y => (y 0,Fin.tail y)) =
      ((volume : Measure ℝ).restrict (Ioc l (x 0))).prod ((volume : Measure (Fin n → ℝ)).restrict (fibre x)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e volume (volume : Measure (ℝ × (Fin n → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hm : MeasurableSet (Ioc l (x 0) ×ˢ fibre x) := measurableSet_Ioc.prod (measurableSet_fibre x)
  rw [equalInitialFibre_eq_first_tail_preimage hx]
  change ((volume : Measure (Fin (n+1) → ℝ)).restrict (e ⁻¹' (Ioc l (x 0) ×ˢ fibre x))).map e = _
  rw [← Measure.restrict_map e.measurable hm, he.map_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]

/-- A nonnegative weight of the free first coordinate separates from the
Vandermonde integral of the remaining lower coordinates. -/
theorem lintegral_equalInitialFibre_firstWeight_tailVandermonde {n : ℕ} {l u : ℝ}
    {x : Fin (n+1) → ℝ} (hx : ∀ i, x i ∈ Ioo l u) (hxMono : StrictMono x)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ y in equalInitialFibre (Ioo l u) x, w (y 0) * ENNReal.ofReal (vandermonde (Fin.tail y))) =
      (∫⁻ z in Ioc l (x 0), w z) * ENNReal.ofReal (vandermonde x / (n.factorial : ℝ)) := by
  let E : (Fin (n+1) → ℝ) → ℝ × (Fin n → ℝ) := fun y => (y 0,Fin.tail y)
  have hE : Measurable E := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ))
  let F (p : ℝ × (Fin n → ℝ)) := w p.1 * ENNReal.ofReal (vandermonde p.2)
  have hF : Measurable F := (hw.comp measurable_fst).mul
    (continuous_vandermonde.measurable.ennreal_ofReal.comp measurable_snd)
  change (∫⁻ y in equalInitialFibre (Ioo l u) x, F (E y)) = _
  rw [← lintegral_map hF hE, map_equalInitialFibre_first_tail hx]
  unfold F
  rw [lintegral_prod_mul hw.aemeasurable continuous_vandermonde.measurable.ennreal_ofReal.aemeasurable]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_vandermonde_fibre x),
    integral_vandermonde_fibre x hxMono]
  filter_upwards [ae_restrict_mem (measurableSet_fibre x)] with y hy
  exact vandermonde_nonneg (monotone_of_mem_fibre hxMono.monotone hy)

/-- The unweighted first interval contributes its full physical width. -/
theorem integral_equalInitialFibre_tailVandermonde {n : ℕ} {l u : ℝ}
    {x : Fin (n+1) → ℝ} (hx : ∀ i, x i ∈ Ioo l u) (hxMono : StrictMono x) :
    (∫ y in equalInitialFibre (Ioo l u) x, vandermonde (Fin.tail y)) =
      (x 0 - l) * (vandermonde x / (n.factorial : ℝ)) := by
  let E : (Fin (n+1) → ℝ) → ℝ × (Fin n → ℝ) := fun y => (y 0,Fin.tail y)
  have hE : Measurable E := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ))
  let F (p : ℝ × (Fin n → ℝ)) := vandermonde p.2
  have hF : Measurable F := (continuous_vandermonde.comp continuous_snd).measurable
  change (∫ y in equalInitialFibre (Ioo l u) x, F (E y)) = _
  rw [← integral_map hE.aemeasurable hF.aestronglyMeasurable, map_equalInitialFibre_first_tail hx]
  have hProduct : F = fun p => (1 : ℝ) * vandermonde p.2 := by funext p; simp [F]
  rw [hProduct, integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y : Fin n → ℝ => vandermonde y),
    integral_vandermonde_fibre x hxMono]
  congr 1
  rw [setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hx 0).1.le)]

end InterlacingDiffusions
