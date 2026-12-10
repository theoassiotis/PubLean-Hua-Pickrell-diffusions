module

/- Finite Hermitian Weyl integration.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import HuaPickrell.DysonReuse.WeylBorderWeighted
public import CauchyMoments.WeylIntegration
public import InterlacingDiffusions.Analysis.ExponentialDeterminant

/-! Actual entry-volume disintegration for a diagonal external source.
The Hermitian border's distinguished coordinate is index zero; the
remaining source is literally the tail `b ∘ Fin.succ`. All integrals are
nonnegative, so the formula covers infinite integrals as well. -/

@[expose] public section
open Set Filter MeasureTheory Matrix
open CauchyMoments InterlacingDiffusions
open scoped ENNReal BigOperators Topology
namespace HuaPickrell.DysonReuse
noncomputable section

/-- Literal diagonal-source exponential tilt on Hermitian entry space. -/
def denseSourceTilt {N : ℕ} (b : Fin N → ℝ) (H : HermitianMatrix N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i, b i*((H : Matrix (Fin N) (Fin N) ℂ) i i).re))

def denseSourceScalarTilt (β r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (β*r))

/-- The ordered angular constant before the source Vandermonde quotient. -/
def denseSourceWeylConstant (N : ℕ) : ℝ := Real.pi^(N.choose 2)

theorem denseSourceWeylConstant_zero : denseSourceWeylConstant 0=1 := by
  simp [denseSourceWeylConstant]

theorem denseSourceWeylConstant_succ (n : ℕ) :
    denseSourceWeylConstant (n+1)=Real.pi^n*denseSourceWeylConstant n := by
  simp [denseSourceWeylConstant,Nat.choose_succ_succ,pow_add]

theorem denseSourceWeylConstant_eq (N : ℕ) :
    denseSourceWeylConstant N=Real.pi^(N*(N-1)/2) := by
  rw [denseSourceWeylConstant,Nat.choose_two_right]

theorem denseSourceWeylConstant_pos (N : ℕ) : 0 < denseSourceWeylConstant N := by
  unfold denseSourceWeylConstant
  positivity

theorem measurable_denseSourceTilt {N : ℕ} (b : Fin N → ℝ) : Measurable (denseSourceTilt b) := by
  have hc : Continuous (fun H : HermitianMatrix N => ∑ i, b i*((H : Matrix (Fin N) (Fin N) ℂ) i i).re) := by
    apply continuous_finsetSum
    intro i hi
    have he : Continuous (fun H : HermitianMatrix N => ((H : Matrix (Fin N) (Fin N) ℂ) i i).re) :=
      Complex.continuous_re.comp ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))
    exact continuous_const.mul he
  exact (Real.continuous_exp.comp hc).measurable.ennreal_ofReal

theorem measurable_denseSourceScalarTilt (β : ℝ) : Measurable (denseSourceScalarTilt β) := by
  unfold denseSourceScalarTilt
  fun_prop

/-- The source tilt splits exactly across the actual first-coordinate border. -/
theorem denseSourceTilt_border {n : ℕ} (b : Fin (n+1) → ℝ)
    (B : HermitianMatrix n) (α : ℝ) (z : Fin n → ℂ) :
    denseSourceTilt b (hermitianBorder B α z)=
      denseSourceTilt (fun i => b i.succ) B*denseSourceScalarTilt (b 0) α := by
  unfold denseSourceTilt denseSourceScalarTilt
  rw [Fin.sum_univ_succ]
  simp only [hermitianBorder_zero_zero,Complex.ofReal_re,hermitianBorder_succ_succ]
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _),mul_comm]

/-- Literal entry-volume Fubini disintegration with the external source
factor carried outside the scalar/complex border integral. -/
theorem lintegral_denseSourceTilt_border {n : ℕ} (b : Fin (n+1) → ℝ)
    (F : HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ H, denseSourceTilt b H*F H ∂hermitianEntryMeasure (n+1)) =
      ∫⁻ B, denseSourceTilt (fun i => b i.succ) B*
        denseWeylWeightedBorderIntegral (denseSourceScalarTilt (b 0)) F B ∂hermitianEntryMeasure n := by
  have hm : Measurable (fun H => denseSourceTilt b H*F H) := (measurable_denseSourceTilt b).mul hF
  rw [lintegral_hermitianEntryMeasure_border_fubini n (fun H => denseSourceTilt b H*F H) hm]
  apply lintegral_congr
  intro B
  simp_rw [denseSourceTilt_border,mul_assoc]
  unfold denseWeylWeightedBorderIntegral
  have ht : denseSourceTilt (fun i => b i.succ) B ≠ ⊤ := ENNReal.ofReal_ne_top
  simp_rw [lintegral_const_mul' _ _ ht]

/-- The literal ordered source spectral weight. Both determinants use
ascending coordinates, so this real quotient is positive there. -/
def denseSourceWeylWeight {N : ℕ} (b x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (eigenvalueVandermonde x*exponentialDet b x/eigenvalueVandermonde b)

theorem measurable_denseSourceWeylWeight {N : ℕ} (b : Fin N → ℝ) :
    Measurable (denseSourceWeylWeight b) := by
  unfold denseSourceWeylWeight exponentialDet eigenvalueVandermonde
  fun_prop

theorem denseSourceWeylWeight_factor {N : ℕ} (b x : Fin N → ℝ) (hx : StrictMono x) :
    denseSourceWeylWeight b x=ENNReal.ofReal (eigenvalueVandermonde x)*
      ENNReal.ofReal (exponentialDet b x/eigenvalueVandermonde b) := by
  rw [denseSourceWeylWeight,show eigenvalueVandermonde x*exponentialDet b x/eigenvalueVandermonde b=
    eigenvalueVandermonde x*(exponentialDet b x/eigenvalueVandermonde b) by ring,
    ENNReal.ofReal_mul (eigenvalueVandermonde_pos_of_strictMono x hx).le]

/-- The scalar exponential interlacing-box input, with the first source
coefficient removed in the actual Hermitian border convention. -/
def denseWegnerExponentialBoxInput : Prop :=
  ∀ (n : ℕ) (b : Fin (n+1) → ℝ), StrictMono b → ∀ lam : Fin (n+1) → ℝ,
    StrictMono lam →
    (∫⁻ x : Fin n → ℝ in interlacingBox lam,
      denseSourceScalarTilt (-(b 0)) (∑ i,x i)*
        ENNReal.ofReal (exponentialDet (fun i => b i.succ) x/eigenvalueVandermonde (fun i => b i.succ))) =
      denseSourceScalarTilt (-(b 0)) (∑ j,lam j)*
        ENNReal.ofReal (exponentialDet b lam/eigenvalueVandermonde b)

theorem denseSourceScalarTilt_sub (β r s : ℝ) :
    denseSourceScalarTilt β (r-s)=denseSourceScalarTilt β r*denseSourceScalarTilt (-β) s := by
  unfold denseSourceScalarTilt
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 2
  ring

theorem denseSourceScalarTilt_mul_neg (β r : ℝ) :
    denseSourceScalarTilt β r*denseSourceScalarTilt (-β) r=1 := by
  rw [← denseSourceScalarTilt_sub]
  simp [denseSourceScalarTilt]

end
end HuaPickrell.DysonReuse
