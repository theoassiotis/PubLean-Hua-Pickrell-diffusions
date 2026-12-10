module

/- Weighted bordered-matrix Weyl integration.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import HuaPickrell.DysonReuse.SpectralMeasOrdered
public import CauchyMoments.HermitianBorderSpectralIntegration

/-! Scalar-weighted actual Hermitian border integration. The new diagonal
coordinate is the trace increment, so an arbitrary measurable nonnegative
scalar weight is carried by the existing exact radial/secular theorem. -/

@[expose] public section
open Set Filter MeasureTheory Matrix Polynomial
open scoped Topology BigOperators ENNReal
namespace HuaPickrell.DysonReuse
noncomputable section

def denseWeylRealTrace {N : ℕ} (H : CauchyMoments.HermitianMatrix N) : ℝ :=
  (Matrix.trace (H : Matrix (Fin N) (Fin N) ℂ)).re

theorem continuous_denseWeylRealTrace (N : ℕ) : Continuous (@denseWeylRealTrace N) := by
  unfold denseWeylRealTrace Matrix.trace
  fun_prop

theorem denseWeylRealTrace_diagonal {N : ℕ} (x : Fin N → ℝ) :
    denseWeylRealTrace (CauchyMoments.hermitianDiagonal x)=∑ i, x i := by
  simp [denseWeylRealTrace,CauchyMoments.hermitianDiagonal,Matrix.trace_diagonal]

theorem denseWeylRealTrace_border {n : ℕ} (B : CauchyMoments.HermitianMatrix n)
    (a : ℝ) (z : Fin n → ℂ) :
    denseWeylRealTrace (CauchyMoments.hermitianBorder B a z)=a+denseWeylRealTrace B := by
  simp [denseWeylRealTrace,Matrix.trace,Fin.sum_univ_succ]

theorem denseWeylRealTrace_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : CauchyMoments.HermitianMatrix N) :
    denseWeylRealTrace (CauchyMoments.hermitianConjugate U H)=denseWeylRealTrace H := by
  unfold denseWeylRealTrace
  rw [CauchyMoments.hermitianConjugate_coe,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]

def denseWeylTraceWeighted {N : ℕ} (q : ℝ → ℝ≥0∞) (κ : ℝ)
    (F : CauchyMoments.HermitianMatrix N → ℝ≥0∞) (H : CauchyMoments.HermitianMatrix N) : ℝ≥0∞ :=
  q (denseWeylRealTrace H-κ)*F H

theorem measurable_denseWeylTraceWeighted {N : ℕ} {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (κ : ℝ) {F : CauchyMoments.HermitianMatrix N → ℝ≥0∞} (hF : Measurable F) :
    Measurable (denseWeylTraceWeighted q κ F) :=
  (hq.comp ((continuous_denseWeylRealTrace N).measurable.sub_const κ)).mul hF

theorem denseWeylTraceWeighted_classFunction {N : ℕ} (q : ℝ → ℝ≥0∞) (κ : ℝ)
    {F : CauchyMoments.HermitianMatrix N → ℝ≥0∞} (hF : CauchyMoments.HermitianClassFunction F) :
    CauchyMoments.HermitianClassFunction (denseWeylTraceWeighted q κ F) := by
  intro U H
  simp only [denseWeylTraceWeighted,denseWeylRealTrace_conjugate,hF U H]

/-- The original scalar/complex border coordinates, with a nonnegative
weight on the actual new diagonal entry. -/
def denseWeylWeightedBorderIntegral {n : ℕ} (q : ℝ → ℝ≥0∞)
    (F : CauchyMoments.HermitianMatrix (n+1) → ℝ≥0∞)
    (B : CauchyMoments.HermitianMatrix n) : ℝ≥0∞ :=
  ∫⁻ a : ℝ, ∫⁻ z : Fin n → ℂ, q a*F (CauchyMoments.hermitianBorder B a z)

/-- The weight is exactly a trace increment on each fixed block. -/
theorem denseWeylWeightedBorderIntegral_eq_traceWeighted {n : ℕ} (q : ℝ → ℝ≥0∞)
    (F : CauchyMoments.HermitianMatrix (n+1) → ℝ≥0∞) (B : CauchyMoments.HermitianMatrix n) :
    denseWeylWeightedBorderIntegral q F B=CauchyMoments.hermitianBorderIntegral
      (denseWeylTraceWeighted q (denseWeylRealTrace B) F) B := by
  unfold denseWeylWeightedBorderIntegral CauchyMoments.hermitianBorderIntegral
  apply lintegral_congr
  intro a
  apply lintegral_congr
  intro z
  simp only [denseWeylTraceWeighted,denseWeylRealTrace_border,add_sub_cancel_right]

/-- Block conjugation preserves the actual scalar coordinate and its weight. -/
theorem denseWeylWeightedBorderIntegral_conjugate {n : ℕ} (q : ℝ → ℝ≥0∞)
    {F : CauchyMoments.HermitianMatrix (n+1) → ℝ≥0∞} (hF : CauchyMoments.HermitianClassFunction F)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (B : CauchyMoments.HermitianMatrix n) :
    denseWeylWeightedBorderIntegral q F (CauchyMoments.hermitianConjugate U B)=
      denseWeylWeightedBorderIntegral q F B := by
  rw [denseWeylWeightedBorderIntegral_eq_traceWeighted,denseWeylRealTrace_conjugate,
    CauchyMoments.hermitianBorderIntegral_conjugate _ (denseWeylTraceWeighted_classFunction q _ hF),
    ← denseWeylWeightedBorderIntegral_eq_traceWeighted]

theorem denseWeylWeightedBorderIntegral_classFunction {n : ℕ} (q : ℝ → ℝ≥0∞)
    {F : CauchyMoments.HermitianMatrix (n+1) → ℝ≥0∞} (hF : CauchyMoments.HermitianClassFunction F) :
    CauchyMoments.HermitianClassFunction (denseWeylWeightedBorderIntegral q F) :=
  fun U B => denseWeylWeightedBorderIntegral_conjugate q hF U B

/-- Measurability of the weighted fixed-block integral, in the original
entry coordinates, is available for recursive block integration. -/
theorem measurable_denseWeylWeightedBorderIntegral {n : ℕ} {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    {F : CauchyMoments.HermitianMatrix (n+1) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (denseWeylWeightedBorderIntegral q F) := by
  have hb : Measurable (fun c : CauchyMoments.HermitianMatrix n × (ℝ × (Fin n → ℂ)) =>
      CauchyMoments.hermitianBorder c.1 c.2.1 c.2.2) :=
    (CauchyMoments.hermitianBorderMeasurableEquiv n).symm.measurable
  have hm := (hq.comp (measurable_fst.comp measurable_snd)).mul (hF.comp hb)
  have hg : Measurable (fun B : CauchyMoments.HermitianMatrix n =>
      ∫⁻ az : ℝ × (Fin n → ℂ), q az.1*F (CauchyMoments.hermitianBorder B az.1 az.2)) :=
    hm.lintegral_prod_right'
  convert hg using 1
  funext B
  have hB : Measurable (fun az : ℝ × (Fin n → ℂ) =>
      q az.1*F (CauchyMoments.hermitianBorder B az.1 az.2)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_prod _ hB.aemeasurable).symm

/-- The exact fixed-diagonal border law with an arbitrary scalar weight.
The scalar becomes sum(lam)-sum(x) after the secular change of variables. -/
theorem denseWeylWeightedBorderIntegral_diagonal_eq_spectral {n : ℕ}
    (q : ℝ → ℝ≥0∞) (hq : Measurable q)
    (F : CauchyMoments.HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F)
    (hclass : CauchyMoments.HermitianClassFunction F) (x : Fin n → ℝ) (hx : StrictMono x) :
    denseWeylWeightedBorderIntegral q F (CauchyMoments.hermitianDiagonal x)=
      (ENNReal.ofReal Real.pi)^n *
        ∫⁻ lam in {lam : Fin (n+1) → ℝ | CauchyMoments.strictSecularInterlacing x lam},
          ENNReal.ofReal |CauchyMoments.eigenvalueVandermonde lam/CauchyMoments.eigenvalueVandermonde x| *
            (q ((∑ j,lam j)-(∑ i,x i))*F (CauchyMoments.hermitianDiagonal lam)) := by
  rw [denseWeylWeightedBorderIntegral_eq_traceWeighted,denseWeylRealTrace_diagonal]
  have hh := CauchyMoments.hermitianBorderIntegral_diagonal_eq_spectral
    (denseWeylTraceWeighted q (∑ i,x i) F) (measurable_denseWeylTraceWeighted hq _ hF)
    (denseWeylTraceWeighted_classFunction q _ hclass) x hx
  simpa only [denseWeylTraceWeighted,denseWeylRealTrace_diagonal] using hh

/-- The exact Vandermonde-weighted form needed by the ordered GT recursion. -/
theorem weighted_denseWeylWeightedBorderIntegral_diagonal_eq_spectral {n : ℕ}
    (q : ℝ → ℝ≥0∞) (hq : Measurable q)
    (F : CauchyMoments.HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F)
    (hclass : CauchyMoments.HermitianClassFunction F) (x : Fin n → ℝ) (hx : StrictMono x) :
    ENNReal.ofReal ((CauchyMoments.eigenvalueVandermonde x)^2)*
      denseWeylWeightedBorderIntegral q F (CauchyMoments.hermitianDiagonal x)=
      (ENNReal.ofReal Real.pi)^n *
        ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ CauchyMoments.interlacingBox lam},
          ENNReal.ofReal (CauchyMoments.eigenvalueVandermonde x)*
            (ENNReal.ofReal (CauchyMoments.eigenvalueVandermonde lam)*
              (q ((∑ j,lam j)-(∑ i,x i))*F (CauchyMoments.hermitianDiagonal lam))) := by
  rw [denseWeylWeightedBorderIntegral_eq_traceWeighted,denseWeylRealTrace_diagonal]
  have hh := CauchyMoments.weighted_hermitianBorderIntegral_diagonal_eq_spectral
    (denseWeylTraceWeighted q (∑ i,x i) F) (measurable_denseWeylTraceWeighted hq _ hF)
    (denseWeylTraceWeighted_classFunction q _ hclass) x hx
  simpa only [denseWeylTraceWeighted,denseWeylRealTrace_diagonal] using hh


/-- Cancelling one strictly positive finite Vandermonde gives the exact
single-Vandermonde kernel needed for external-source GT induction. -/
theorem reduced_denseWeylWeightedBorderIntegral_diagonal_eq_spectral {n : ℕ}
    (q : ℝ → ℝ≥0∞) (hq : Measurable q)
    (F : CauchyMoments.HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F)
    (hclass : CauchyMoments.HermitianClassFunction F) (x : Fin n → ℝ) (hx : StrictMono x) :
    ENNReal.ofReal (CauchyMoments.eigenvalueVandermonde x)*
      denseWeylWeightedBorderIntegral q F (CauchyMoments.hermitianDiagonal x)=
      (ENNReal.ofReal Real.pi)^n *
        ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ CauchyMoments.interlacingBox lam},
          ENNReal.ofReal (CauchyMoments.eigenvalueVandermonde lam)*
            (q ((∑ j,lam j)-(∑ i,x i))*F (CauchyMoments.hermitianDiagonal lam)) := by
  have hxpos := CauchyMoments.eigenvalueVandermonde_pos_of_strictMono x hx
  have hh := weighted_denseWeylWeightedBorderIntegral_diagonal_eq_spectral q hq F hF hclass x hx
  rw [ENNReal.ofReal_pow hxpos.le,pow_two,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
  apply (ENNReal.mul_right_inj (ne_of_gt (ENNReal.ofReal_pos.mpr hxpos)) ENNReal.ofReal_ne_top).mp
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

end
end HuaPickrell.DysonReuse
