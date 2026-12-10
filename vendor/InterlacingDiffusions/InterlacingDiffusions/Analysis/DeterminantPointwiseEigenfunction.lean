module

public import InterlacingDiffusions.Analysis.RowDiffusionGenerator
public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive

/-! The pointwise multidimensional eigen-equation for a determinant of
scalar eigenfunctions. The scalar differential eigen-equations are
explicit inputs on the open interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Filter Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions

/-- The sum of the coordinate generators has eigenvalue equal to the
sum of the scalar eigenvalues on the literal evaluation determinant. -/
theorem evaluationDeterminant_pointwise_eigenfunction
    {n : ℕ} {I : Set ℝ} (hI : IsOpen I) {a b : ℝ → ℝ}
    (g : Fin n → ℝ → ℝ) (eigen : Fin n → ℝ)
    (hg : ∀ j, ContDiffOn ℝ 2 (g j) I)
    (hEigen : ∀ j x, x ∈ I → scalarDiffusionGenerator a b (g j) x = eigen j * g j x)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ I) :
    (∑ i, scalarDiffusionGenerator a b
      (fun r => evaluationDeterminant g (Function.update x i r)) (x i)) =
      (∑ j, eigen j) * evaluationDeterminant g x := by
  let K (_ : Fin n) (t r : ℝ) (j : Fin n) := Real.exp (eigen j*t)*g j r
  have hK (i j : Fin n) : (fun r => K i 0 r j) = g j := by
    funext r
    simp [K]
  have hfirst (i : Fin n) : ∀ᶠ r in 𝓝 (x i), ∀ j, DifferentiableAt ℝ (fun u => K i 0 u j) r := by
    filter_upwards [hI.mem_nhds (hx i)] with r hr j
    rw [hK i j]
    exact ((hg j).contDiffAt (hI.mem_nhds hr)).differentiableAt (by norm_num)
  have hsecond (i j : Fin n) : DifferentiableAt ℝ (deriv (fun u => K i 0 u j)) (x i) := by
    rw [hK i j]
    have hc : ContDiffOn ℝ 1 (deriv (g j)) I :=
      (contDiffOn_succ_iff_deriv_of_isOpen hI).mp (hg j) |>.2.2
    exact (hc.contDiffAt (hI.mem_nhds (hx i))).differentiableAt (by norm_num)
  have htime (i j : Fin n) : HasDerivAt (fun t => K i t (x i) j)
      (a (x i)*deriv (deriv (fun r => K i 0 r j)) (x i) +
        b (x i)*deriv (fun r => K i 0 r j) (x i)) 0 := by
    rw [hK i j,← show scalarDiffusionGenerator a b (g j) (x i) =
      a (x i)*deriv (deriv (g j)) (x i)+b (x i)*deriv (g j) (x i) from rfl,hEigen j _ (hx i)]
    simpa only [K,id_eq,mul_zero,Real.exp_zero,one_mul,mul_one] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (eigen j)).exp.mul_const (g j (x i)))
  have hgen := hasDerivAt_rowKernelDet_diffusion_local K (fun _ => a) (fun _ => b) 0 x hfirst hsecond htime
  have hAtZero (z : Fin n → ℝ) : rowKernelDet K 0 z = evaluationDeterminant g z := by
    change (Matrix.of fun i j => K i 0 (z i) j).det = (Matrix.of fun i j => g j (z i)).det
    simp [K]
  have hTime : (fun t => rowKernelDet K t x) = fun t => Real.exp ((∑ j, eigen j)*t)*evaluationDeterminant g x := by
    funext t
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => g j (x i)
    let W : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => Real.exp (eigen j*t))
    have hMW : (Matrix.of fun i j => K i t (x i) j) = M * W := by
      ext i j
      simp [K,M,W,Matrix.mul_diagonal]
      ring
    change (Matrix.of fun i j => K i t (x i) j).det = _
    rw [hMW,Matrix.det_mul]
    have hW : W.det = Real.exp ((∑ j, eigen j)*t) := by
      change (Matrix.diagonal (fun j : Fin n => Real.exp (eigen j*t))).det = _
      rw [Matrix.det_diagonal,← Real.exp_sum,Finset.sum_mul]
    rw [hW,mul_comm]
    rfl
  rw [hTime] at hgen
  have hDeriv : HasDerivAt (fun t => Real.exp ((∑ j, eigen j)*t)*evaluationDeterminant g x)
      ((∑ j, eigen j)*evaluationDeterminant g x) 0 := by
    simpa only [id_eq,mul_zero,Real.exp_zero,one_mul,mul_one] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (∑ j, eigen j)).exp.mul_const (evaluationDeterminant g x))
  have hResult := hgen.unique hDeriv
  simp only [hAtZero] at hResult
  exact hResult

end InterlacingDiffusions
