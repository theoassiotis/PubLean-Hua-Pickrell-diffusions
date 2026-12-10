module

public import HuaPickrell.DysonGaussianKernels
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The finite affine Gaussian law at an arbitrary Olshanski–Vershik
boundary point, proved by its actual Hermitian Fourier transform. -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open HuaPickrell.BoundaryMatrix HuaPickrell.OrbitalBoundary HuaPickrell.MatrixProcess
open OrbitalBeta.Draft OrbitalBeta.Foundations

namespace HuaPickrell.Dyson

/-- Multiplying the Fourier linear form scales its diagonal coefficients.
This uses unitary invariance without choosing an ordering of scaled eigenvalues. -/
theorem integral_scaled_trace_char_eq_jointDiagonal {n : ℕ}
    (μ : Measure (Hermitian n)) (hμ : UnitarilyInvariant μ) (a : ℝ) (T : Hermitian n) :
    (∫ H : Hermitian n, Complex.exp (Complex.I *
      ((a * (Matrix.trace (T.val * H.val)).re : ℝ) : ℂ)) ∂μ) =
    OrbitalBeta.jointDiagonalFourier (μ.map realDiagonal)
      (fun i => a * T.property.eigenvalues i) := by
  let U : UnitaryMatrix n := T.property.eigenvectorUnitary
  let f : Hermitian n → ℂ := fun A => Complex.exp (Complex.I *
    ((a * (Matrix.trace (T.val * A.val)).re : ℝ) : ℂ))
  have hf : Continuous f := by unfold f; fun_prop
  let g : (Fin n → ℝ) → ℂ := fun x => Complex.exp
    ((∑ i, (((a * T.property.eigenvalues i : ℝ) : ℂ)) * (x i : ℂ)) * Complex.I)
  have hg : Continuous g := by unfold g; fun_prop
  change (∫ H, f H ∂μ) = _
  rw [OrbitalBeta.jointDiagonalFourier_eq_integral]
  calc
    _ = ∫ A, f A ∂(μ.map (conjugate U)) := by rw [hμ U]
    _ = ∫ A, f (conjugate U A) ∂μ :=
      integral_map (measurable_conjugate U).aemeasurable hf.aestronglyMeasurable
    _ = ∫ A, g (realDiagonal A) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with A
      change Complex.exp (Complex.I *
        ((a * (Matrix.trace (T.val * (conjugate U A).val)).re : ℝ) : ℂ)) = _
      rw [trace_conj_diagonalize]
      unfold g
      congr 1
      simp only [Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := (integral_map (measurable_realDiagonal n).aemeasurable
      hg.aestronglyMeasurable).symm

/-- Scaled Fourier transform of the actual finite boundary matrix law. -/
theorem boundaryMatrixProbability_scaled_fourier (k : ℕ) (w : Boundary)
    (a : ℝ) (T : Hermitian (k+1)) :
    (∫ H : Hermitian (k+1), Complex.exp (Complex.I *
      ((a * (Matrix.trace (T.val * H.val)).re : ℝ) : ℂ))
      ∂(boundaryMatrixProbability k w : Measure (Hermitian (k+1)))) =
    ∏ i : Fin (k+1), w.characteristic (a * T.property.eigenvalues i) := by
  rw [integral_scaled_trace_char_eq_jointDiagonal _
    (boundaryMatrixProbability_invariant k w), boundaryMatrixProbability_diagonal,
    OrbitalBeta.jointDiagonalFourier_finiteDiagonalLaw_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [← characteristic_thetaOne, Homeomorph.apply_symm_apply]

/-- The Fourier phase splits under an affine Hermitian sum. -/
theorem trace_char_affineMatrix {n : ℕ} (a : Time) (T H G : Hermitian n) :
    Complex.exp (Complex.I *
      ((Matrix.trace (T.val * (affineMatrix a H G).val)).re : ℂ)) =
    Complex.exp (Complex.I * (((a : ℝ) * (Matrix.trace (T.val * H.val)).re : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Matrix.trace (T.val * G.val)).re : ℂ)) := by
  rw [affineMatrix_val, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul]
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, mul_add, Complex.exp_add]

/-- Affine Gaussian convolution acts on the boundary by the corresponding
scaling and addition of the total quadratic parameter. -/
theorem boundaryMatrixProbability_affine_gaussian (k : ℕ) (a q : Time) (w : Boundary) :
    ((boundaryMatrixProbability k w : Measure (Hermitian (k+1))).prod
      (gaussianCorner k q : Measure (Hermitian (k+1)))).map
        (fun z => affineMatrix a z.1 z.2) =
      (boundaryMatrixProbability k (affineBoundaryPoint a q w) : Measure (Hermitian (k+1))) := by
  let ν : ProbabilityMeasure (Hermitian (k+1)) :=
    ⟨((boundaryMatrixProbability k w : Measure (Hermitian (k+1))).prod
      (gaussianCorner k q : Measure (Hermitian (k+1)))).map
        (fun z => affineMatrix a z.1 z.2), inferInstance⟩
  have hν : IsBoundaryMatrixLaw (affineBoundaryPoint a q w) ν := by
    intro T
    have hf : Continuous (fun H : Hermitian (k+1) =>
      Complex.exp (Complex.I * ((Matrix.trace (T.val * H.val)).re : ℂ))) := by fun_prop
    change (∫ H, Complex.exp (Complex.I * ((Matrix.trace (T.val * H.val)).re : ℂ))
      ∂(((boundaryMatrixProbability k w : Measure (Hermitian (k+1))).prod
        (gaussianCorner k q : Measure (Hermitian (k+1)))).map
          (fun z => affineMatrix a z.1 z.2))) = _
    rw [integral_map (measurable_affineMatrix_fixed a).aemeasurable hf.aestronglyMeasurable]
    simp_rw [trace_char_affineMatrix]
    rw [integral_prod_mul
      (fun H : Hermitian (k+1) => Complex.exp (Complex.I *
        (((a : ℝ) * (Matrix.trace (T.val * H.val)).re : ℝ) : ℂ)))
      (fun G : Hermitian (k+1) => Complex.exp (Complex.I *
        ((Matrix.trace (T.val * G.val)).re : ℂ))),
      boundaryMatrixProbability_scaled_fourier, gaussianCorner_fourier]
    simp_rw [characteristic_affineBoundaryPoint]
    exact (Finset.prod_mul_distrib).symm
  exact congrArg (fun p : ProbabilityMeasure (Hermitian (k+1)) =>
    (p : Measure (Hermitian (k+1))))
    (boundaryMatrixLaw_unique hν
      (boundaryMatrixProbability_fourier k (affineBoundaryPoint a q w)))

/-- Closure of the actual Gaussian Hermitian corner laws under independent
affine addition, including zero variances and zero dilation. -/
theorem gaussianCorner_affine (k : ℕ) (a q r : Time) :
    ((gaussianCorner k q : Measure (Hermitian (k+1))).prod
      (gaussianCorner k r : Measure (Hermitian (k+1)))).map
        (fun z => affineMatrix a z.1 z.2) =
      (gaussianCorner k (a^2*q+r) : Measure (Hermitian (k+1))) := by
  simpa only [gaussianCorner, affineBoundaryPoint_gaussianPoint] using
    boundaryMatrixProbability_affine_gaussian k a r (gaussianPoint q)

/-- The zero-variance Gaussian law is the mass at the zero Hermitian matrix. -/
theorem gaussianCorner_zero (k : ℕ) :
    (gaussianCorner k 0 : Measure (Hermitian (k+1))) =
      Measure.dirac (BoundaryMatrix.diagonal (fun _ : Fin (k+1) => 0)) := by
  let δ : ProbabilityMeasure (Hermitian (k+1)) :=
    ⟨Measure.dirac (BoundaryMatrix.diagonal (fun _ : Fin (k+1) => 0)), inferInstance⟩
  have hδ : IsBoundaryMatrixLaw (gaussianPoint 0) δ := by
    intro T
    change (∫ H, Complex.exp (Complex.I * ((Matrix.trace (T.val * H.val)).re : ℂ))
      ∂(Measure.dirac (BoundaryMatrix.diagonal (fun _ : Fin (k+1) => 0)))) = _
    rw [integral_dirac]
    simp [BoundaryMatrix.diagonal, characteristic_gaussianPoint]
  exact congrArg (fun p : ProbabilityMeasure (Hermitian (k+1)) =>
    (p : Measure (Hermitian (k+1))))
    (boundaryMatrixLaw_unique (boundaryMatrixProbability_fourier k (gaussianPoint 0)) hδ)

/-- Every Gaussian variance is realized by scaling one common unit-variance
matrix, including the degenerate variance zero. -/
theorem gaussianCorner_scale (k : ℕ) (q : Time) :
    (gaussianCorner k 1 : Measure (Hermitian (k+1))).map
      (fun G => affineMatrix (NNReal.sqrt q) G
        (BoundaryMatrix.diagonal (fun _ : Fin (k+1) => 0))) =
    (gaussianCorner k q : Measure (Hermitian (k+1))) := by
  have h := gaussianCorner_affine k (NNReal.sqrt q) 1 0
  have hm : Measurable (fun G : Hermitian (k+1) =>
      (G, BoundaryMatrix.diagonal (fun _ : Fin (k+1) => 0))) :=
    measurable_id.prodMk measurable_const
  rw [gaussianCorner_zero, Measure.prod_dirac,
    Measure.map_map (measurable_affineMatrix_fixed (NNReal.sqrt q)) hm] at h
  simpa only [Function.comp_def, NNReal.sq_sqrt, mul_one, add_zero] using h

/-- The affine Gaussian matrix kernel sends the actual boundary matrix law
to the law at the updated boundary point. -/
theorem matrixGaussianKernel_boundary (k : ℕ) (a q : Time) (w : Boundary) :
    matrixGaussianKernel k a q ∘ₘ
      (boundaryMatrixProbability k w : Measure (Hermitian (k+1))) =
    (boundaryMatrixProbability k (affineBoundaryPoint a q w) : Measure (Hermitian (k+1))) := by
  rw [matrixGaussianKernel, ← Measure.map_comp _ _ (measurable_affineMatrix_fixed a),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const,
    boundaryMatrixProbability_affine_gaussian]

/-- The corresponding exact boundary identity after taking the ascending
eigenvalues; it holds at every boundary point. -/
theorem rowGaussianKernel_boundary (k : ℕ) (a q : Time) (w : Boundary) :
    rowGaussianKernel k a q ∘ₘ orbitalLink k w =
      orbitalLink k (affineBoundaryPoint a q w) := by
  rw [← boundaryMatrixProbability_spectrum k w,
    ← boundaryMatrixProbability_spectrum k (affineBoundaryPoint a q w)]
  rw [Measure.bind_map (continuous_orderedSpectrum _).measurable.aemeasurable
    (rowGaussianKernel k a q).measurable.aemeasurable]
  simp_rw [← matrixGaussianKernel_spectrum]
  rw [← Measure.map_bind (matrixGaussianKernel k a q).measurable.aemeasurable
    (continuous_orderedSpectrum _).measurable.aemeasurable]
  rw [matrixGaussianKernel_boundary]

end HuaPickrell.Dyson
