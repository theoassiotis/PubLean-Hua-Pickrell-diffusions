module


public import HuaPickrell.MatrixReuse.SpectralMatrixCoefficients
public import HuaPickrell.MatrixReuse.SpectralVandermondeTransform

@[expose] public section

/-! Matrix Eigenvalue Coefficients for Hermitian matrix diffusions.
The Hermitian carrier is CauchyMoments.HermitianMatrix.
 -/


noncomputable section

/-! Diagonal coefficient contractions for the Hermitian equation (74) and
the eigenvalue drift in Lemma 3.3 of arXiv:2408.00717v2. -/

open Finset Matrix

namespace HuaPickrell.MatrixReuse.Finite

open CauchyMoments (hermitianDiagonal)
open MatrixBougerol.NoiseAlgebra (direction)

variable {N : ℕ}

/-- On a real diagonal matrix the two noise terms multiply the column and
row eigenvalues, respectively. -/
theorem matrixNoise_diagonal_apply (x : Fin N → ℝ) (u : MatrixDriver N) (i j : Fin N) :
    (matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i j =
      (1 / 2 : ℝ) • (matrixDirection u i j * (x j : ℂ) +
        (x i : ℂ) * star (matrixDirection u j i)) := by
  rw [matrixNoiseLinear_coe]
  simp only [hermitianDiagonal, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.conjTranspose_apply]

/-- A diagonal entry sees exactly the real driver at that entry. -/
theorem matrixNoiseDiagonal_re (x : Fin N → ℝ) (u : MatrixDriver N) (i : Fin N) :
    ((matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i i).re =
      if u = (i, i, false) then x i else 0 := by
  rw [matrixNoise_diagonal_apply]
  rcases u with ⟨a, b, c⟩
  by_cases ha : a = i <;> by_cases hb : b = i <;> cases c <;>
    simp [direction, ha, hb, Complex.mul_re, Complex.add_re]; ring

/-- The eigenvalue noise variance at index `i` is the square of that
eigenvalue, with the Brownian normalization of (74). -/
theorem sum_matrixNoiseDiagonal_re_sq (x : Fin N → ℝ) (i : Fin N) :
    (∑ u : MatrixDriver N,
      ((matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i i).re ^ 2) =
      (x i) ^ 2 := by
  simp [matrixNoiseDiagonal_re, apply_ite (fun a : ℝ => a ^ 2)]

/-- Distinct diagonal entries have zero Brownian covariance. -/
theorem sum_matrixNoiseDiagonal_re_mul (x : Fin N → ℝ) (i j : Fin N) (hij : i ≠ j) :
    (∑ u : MatrixDriver N,
      ((matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i i).re *
        ((matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) j j).re) =
      0 := by
  apply Finset.sum_eq_zero
  intro u _
  simp only [matrixNoiseDiagonal_re]
  by_cases hu : u = (i, i, false)
  · subst u
    simp [hij]
  · simp [hu]

theorem portSpectralMatrixEigenvalueCoefficients_matrixNoiseOffDiagonal_norm_sq (x : Fin N → ℝ) (u : MatrixDriver N)
    (i j : Fin N) (hij : i ≠ j) :
    ‖(matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i j‖ ^ 2 =
      (if u.1 = i ∧ u.2.1 = j then (x j) ^ 2 / 4 else 0) +
      (if u.1 = j ∧ u.2.1 = i then (x i) ^ 2 / 4 else 0) := by
  rw [matrixNoise_diagonal_apply, Complex.sq_norm, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal]
  rcases u with ⟨a, b, c⟩
  by_cases hf : a = i ∧ b = j
  · rcases hf with ⟨rfl, rfl⟩
    cases c <;> simp [direction, hij, Complex.normSq] <;> ring
  · by_cases hr : a = j ∧ b = i
    · rcases hr with ⟨rfl, rfl⟩
      cases c <;> simp [direction, hij, Complex.normSq] <;> ring
    · simp [direction, hf, hr]

/-- The two real and two imaginary off-diagonal directions give the exact
second-order correction numerator from Lemma 3.3. -/
theorem sum_matrixNoiseOffDiagonal_norm_sq (x : Fin N → ℝ) (i j : Fin N) (hij : i ≠ j) :
    (∑ u : MatrixDriver N,
      ‖(matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i j‖ ^ 2) =
      ((x i) ^ 2 + (x j) ^ 2) / 2 := by
  simp only [portSpectralMatrixEigenvalueCoefficients_matrixNoiseOffDiagonal_norm_sq x _ i j hij, Finset.sum_add_distrib,
    Fintype.sum_prod_type, Fintype.sum_bool, ← ite_add_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', mem_univ, ite_true, Finset.sum_const_zero]
  ring



end HuaPickrell.MatrixReuse.Finite
