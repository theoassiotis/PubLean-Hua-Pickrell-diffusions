module

public import InterlacingDiffusions.Kernel.HTransform
public import InterlacingDiffusions.Analysis.WeightedEigenfunctionRecursionSpeed

/-! Restore the scalar h factors in Proposition 3.40. The actual Doob
law certificate is kept distinct from generator and boundary assumptions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace InterlacingDiffusions

/-- The row-kernel law of an actual Doob transform. For n independent
scalar transforms the scalar eigenvalue is raised to the nth power.
This is a law certificate, not a claim about a drift's boundary domain. -/
structure DoobKernelLaw {A : Type*} [MeasurableSpace A]
    (P Q : Kernel A A) [IsSFiniteKernel P] (η : ℝ≥0∞) (H : A → ℝ≥0∞) : Prop where
  kernel_eq : Q=hTransform P η H

/-- Undo a genuine Doob transform in an eigenrelation. The resulting
function is the product H*f and the eigenvalue is η*γ. -/
theorem eigen_mul_of_doobKernelLaw {A : Type*} [MeasurableSpace A]
    (P Q : Kernel A A) [IsSFiniteKernel P]
    (η γ : ℝ≥0∞) (H f : A → ℝ≥0∞) (hH : Measurable H) (hf : Measurable f)
    (hHpf : ∀ a, 0<H a ∧ H a<∞) (hη : 0<η ∧ η<∞)
    (law : DoobKernelLaw P Q η H)
    (hEigen : ∀ a, ∫⁻ b, f b ∂Q a=γ*f a) :
    ∀ a, ∫⁻ b, H b*f b ∂P a=(η*γ)*(H a*f a) := by
  intro a
  have he := hEigen a
  rw [law.kernel_eq,hTransform,lintegral_weightedKernel P η⁻¹ hH hH a hf] at he
  have he' : (η⁻¹*(H a)⁻¹)*(∫⁻ b, H b*f b ∂P a)=γ*f a := by
    calc
      _ = ∫⁻ b, (η⁻¹*(H a)⁻¹)*(H b*f b) ∂P a :=
        (lintegral_const_mul _ (show Measurable (fun b => H b*f b) from hH.mul hf)).symm
      _ = ∫⁻ b, (η⁻¹*H b/H a)*f b ∂P a := by
        apply lintegral_congr
        intro b
        simp only [div_eq_mul_inv]
        ac_rfl
      _ = _ := he
  have hc : (η*H a)*(η⁻¹*(H a)⁻¹)=1 := by
    rw [mul_mul_mul_comm,ENNReal.mul_inv_cancel hη.1.ne' hη.2.ne,
      ENNReal.mul_inv_cancel (hHpf a).1.ne' (hHpf a).2.ne,one_mul]
  calc
    _ = ((η*H a)*(η⁻¹*(H a)⁻¹))*(∫⁻ b, H b*f b ∂P a) := by rw [hc,one_mul]
    _ = (η*H a)*((η⁻¹*(H a)⁻¹)*(∫⁻ b, H b*f b ∂P a)) := mul_assoc _ _ _
    _ = (η*H a)*(γ*f a) := by rw [he']
    _ = _ := by ac_rfl

/-- The pointwise KM determinant conjugacy behind the row law certificate. -/
theorem determinant_scalarDoob {n : ℕ} (p : ℝ → ℝ → ℝ)
    (h : ℝ → ℝ) (η : ℝ) (x y : Fin n → ℝ) :
    (Matrix.of (fun i j => η⁻¹*h (y j)/h (x i)*p (x i) (y j))).det=
      (η⁻¹)^n*(∏ j, h (y j))/(∏ i, h (x i))*
        (Matrix.of (fun i j => p (x i) (y j))).det := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => p (x i) (y j))
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => (η⁻¹*h (y j))*A i j)
  have he : Matrix.of (fun i j => η⁻¹*h (y j)/h (x i)*p (x i) (y j))=
      Matrix.of (fun i j => (h (x i))⁻¹*B i j) := by
    ext i j
    dsimp [A,B]
    simp only [div_eq_mul_inv]
    ring
  have hb : B.det=(∏ j, η⁻¹*h (y j))*A.det := Matrix.det_mul_row _ _
  rw [he,Matrix.det_mul_column,hb]
  change (∏ i, (h (x i))⁻¹)*((∏ j, η⁻¹*h (y j))*A.det)=_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_inv_distrib]
  simp only [Finset.card_univ,Fintype.card_fin,div_eq_mul_inv]
  change (∏ i, h (x i))⁻¹*((η⁻¹)^n*(∏ j, h (y j))*A.det)=
    ((η⁻¹)^n*(∏ j, h (y j))*(∏ i, h (x i))⁻¹)*A.det
  ring

end InterlacingDiffusions
