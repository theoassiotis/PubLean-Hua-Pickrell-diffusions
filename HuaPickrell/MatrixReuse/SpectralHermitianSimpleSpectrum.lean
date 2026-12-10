module


public import HuaPickrell.MatrixReuse.SpectralMatrixCoefficients
public import CauchyMoments.HermitianMeasureInvariance
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Matrix.Normed
public import HuaPickrell.MatrixSpectrumTopology

@[expose] public section

/-! Hermitian Simple Spectrum for Hermitian matrix diffusions.
The Hermitian carrier is CauchyMoments.HermitianMatrix.
 -/


noncomputable section

/-! Smooth ordered eigenvalues on the simple-spectrum locus for the
matrix-to-eigenvalue calculation of Lemma 3.3 of arXiv:2408.00717v2. -/

open Filter Finset Matrix Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

namespace HuaPickrell.MatrixReuse.Finite

/-- Identity carrier adapter to the receiving spectral model. -/
def hermitianToNative {N : ℕ} (H : Hermitian N) : HuaPickrell.Hermitian N :=
  ⟨H.val, CauchyMoments.HermitianMatrix.isHermitian H⟩

/-- The native decreasing spectrum, keeping all multiplicities. -/
noncomputable def orderedHermitianEigenvalues {N : ℕ} (H : Hermitian N) : Fin N → ℝ :=
  (HuaPickrell.BoundaryMatrix.spectrum (hermitianToNative H)).val

theorem antitone_orderedHermitianEigenvalues {N : ℕ} (H : Hermitian N) :
    Antitone (orderedHermitianEigenvalues H) :=
  (HuaPickrell.BoundaryMatrix.spectrum (hermitianToNative H)).property

theorem continuous_orderedHermitianEigenvalues {N : ℕ} :
    Continuous (@orderedHermitianEigenvalues N) :=
  continuous_subtype_val.comp ((HuaPickrell.MatrixProcess.continuous_spectrum N).comp
    (continuous_subtype_val.subtype_mk _))

theorem orderedHermitianEigenvalues_diagonal {N : ℕ} (x : Fin N → ℝ) (hx : Antitone x) :
    orderedHermitianEigenvalues (CauchyMoments.hermitianDiagonal x) = x := by
  exact congrArg Subtype.val (HuaPickrell.BoundaryMatrix.spectrum_diagonal (⟨x,hx⟩ : OrbitalBeta.Draft.Row N))

theorem orderedHermitianEigenvalues_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : Hermitian N) :
    orderedHermitianEigenvalues (CauchyMoments.hermitianConjugate U H) =
      orderedHermitianEigenvalues H :=
  congrArg Subtype.val (HuaPickrell.BoundaryMatrix.spectrum_conjugate U (hermitianToNative H))

theorem exists_unitary_conjugate_orderedDiagonal {N : ℕ} (H : Hermitian N) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ,
      CauchyMoments.hermitianConjugate U H =
        CauchyMoments.hermitianDiagonal (orderedHermitianEigenvalues H) := by
  let A := hermitianToNative H
  have he : HuaPickrell.BoundaryMatrix.spectrum A =
      HuaPickrell.BoundaryMatrix.spectrum
        (HuaPickrell.BoundaryMatrix.diagonal (HuaPickrell.BoundaryMatrix.spectrum A).val) :=
    (HuaPickrell.BoundaryMatrix.spectrum_diagonal _).symm
  obtain ⟨U,hU⟩ := (HuaPickrell.BoundaryMatrix.spectrum_eq_iff_conjugate _ _).mp he
  exact ⟨U, Subtype.ext (congrArg Subtype.val hU)⟩

theorem portSpectralHermitianSimpleSpectrum_native_charpoly_eq {N : ℕ} (H : Hermitian N) :
    H.val.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (orderedHermitianEigenvalues H i : ℂ)) := by
  change (hermitianToNative H).val.charpoly = _
  rw [← HuaPickrell.BoundaryMatrix.charpoly_spectrum (hermitianToNative H)]
  simp [OrbitalBeta.Draft.rowPolynomial, Polynomial.map_prod, orderedHermitianEigenvalues]

theorem det_sub_orderedHermitianEigenvalue {N : ℕ} (H : Hermitian N) (i : Fin N) :
    (((orderedHermitianEigenvalues H i : ℝ) : ℂ) • (1 : ComplexMatrix N) - H.val).det = 0 := by
  have hs (z : ℂ) : z • (1 : ComplexMatrix N) = Matrix.scalar (Fin N) z := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.scalar_apply, h]
  rw [hs, ← Matrix.eval_charpoly, portSpectralHermitianSimpleSpectrum_native_charpoly_eq H, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (mem_univ i) (by simp)

noncomputable def portSpectralHermitianSimpleSpectrum_hermitianCharacteristic {N : ℕ} (p : Hermitian N × ℝ) : ℝ :=
  (((p.2 : ℂ) • (1 : ComplexMatrix N) - p.1.val).det).re

theorem portSpectralHermitianSimpleSpectrum_contDiff_hermitianCharacteristic {N : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (@portSpectralHermitianSimpleSpectrum_hermitianCharacteristic N) := by
  apply Complex.reCLM.contDiff.comp
  have hM : ContDiff ℝ n (fun p : Hermitian N × ℝ => (p.2 : ℂ) • (1 : ComplexMatrix N) - p.1.val) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).smul contDiff_const).sub
      (((selfAdjoint.submodule ℝ (ComplexMatrix N)).subtypeL.contDiff).comp contDiff_fst)
  simp only [Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  apply contDiff_prod
  intro i _
  exact ((ContinuousLinearMap.proj i).contDiff.comp
    ((ContinuousLinearMap.proj (σ i)).contDiff.comp hM))

theorem portSpectralHermitianSimpleSpectrum_hermitianCharacteristic_eq_prod {N : ℕ} (H : Hermitian N) (z : ℝ) :
    portSpectralHermitianSimpleSpectrum_hermitianCharacteristic (H,z) = ∏ i, (z - orderedHermitianEigenvalues H i) := by
  have hs : (z : ℂ) • (1 : ComplexMatrix N) = Matrix.scalar (Fin N) (z : ℂ) := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.scalar_apply, h]
  change (((z : ℂ) • (1 : ComplexMatrix N) - H.val).det).re = _
  rw [hs, ← Matrix.eval_charpoly, portSpectralHermitianSimpleSpectrum_native_charpoly_eq H]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, ← Complex.ofReal_sub, ← Complex.ofReal_prod,
    Complex.ofReal_re, orderedHermitianEigenvalues]

theorem portSpectralHermitianSimpleSpectrum_hermitianCharacteristic_at_eigenvalue {N : ℕ} (H : Hermitian N) (i : Fin N) :
    portSpectralHermitianSimpleSpectrum_hermitianCharacteristic (H, orderedHermitianEigenvalues H i) = 0 := by
  rw [portSpectralHermitianSimpleSpectrum_hermitianCharacteristic_eq_prod]
  exact Finset.prod_eq_zero (mem_univ i) (sub_self _)

theorem portSpectralHermitianSimpleSpectrum_hasDerivAt_hermitianCharacteristic_at_eigenvalue {N : ℕ}
    (H : Hermitian N) (i : Fin N) :
    HasDerivAt (fun z => portSpectralHermitianSimpleSpectrum_hermitianCharacteristic (H,z))
      (∏ j ∈ univ.erase i, (orderedHermitianEigenvalues H i - orderedHermitianEigenvalues H j))
      (orderedHermitianEigenvalues H i) := by
  let x := orderedHermitianEigenvalues H
  have hprod : DifferentiableAt ℝ (fun z : ℝ => ∏ j ∈ univ.erase i, (z - x j)) (x i) :=
    (HasDerivAt.fun_finsetProd (fun j (_ : j ∈ univ.erase i) =>
      (hasDerivAt_id (x i)).sub_const (x j))).differentiableAt
  have h := ((hasDerivAt_id (x i)).sub_const (x i)).mul hprod.hasDerivAt
  simp only [id_eq, sub_self, zero_mul, one_mul, add_zero] at h
  convert h using 1
  ext z
  rw [portSpectralHermitianSimpleSpectrum_hermitianCharacteristic_eq_prod, ← Finset.mul_prod_erase _ _ (mem_univ i)]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem portSpectralHermitianSimpleSpectrum_isInvertible_fderiv_hermitianCharacteristic_inr {N : ℕ} (H : Hermitian N)
    (i : Fin N) (hH : StrictAnti (orderedHermitianEigenvalues H)) :
    (fderiv ℝ portSpectralHermitianSimpleSpectrum_hermitianCharacteristic (H, orderedHermitianEigenvalues H i) ∘L
      ContinuousLinearMap.inr ℝ (Hermitian N) ℝ).IsInvertible := by
  let x := orderedHermitianEigenvalues H
  let c := ∏ j ∈ univ.erase i, (x i - x j)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hH.injective.ne (Finset.ne_of_mem_erase hj).symm)
  have hbase : HasFDerivAt (fun z : ℝ => (H,z))
      (ContinuousLinearMap.inr ℝ (Hermitian N) ℝ) (x i) := by
    have h := (ContinuousLinearMap.inr ℝ (Hermitian N) ℝ).hasFDerivAt (x := x i)
    simpa using h.const_add (H, (0 : ℝ))
  have hF := (portSpectralHermitianSimpleSpectrum_contDiff_hermitianCharacteristic (n := 1)).differentiable
    (by simp) (H, x i)
  have he := ((hF.hasFDerivAt.comp (x i) hbase).unique
    (portSpectralHermitianSimpleSpectrum_hasDerivAt_hermitianCharacteristic_at_eigenvalue H i).hasFDerivAt)
  change (fderiv ℝ portSpectralHermitianSimpleSpectrum_hermitianCharacteristic (H, x i) ∘L
    ContinuousLinearMap.inr ℝ (Hermitian N) ℝ).IsInvertible
  rw [he]
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have hE : ContinuousLinearMap.toSpanSingleton ℝ c = (e : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext_ring
    simp [e, ContinuousLinearEquiv.smulLeft]
  rw [hE]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Every ordered coordinate is smooth near a matrix with simple spectrum. -/
theorem contDiffAt_orderedHermitianEigenvalue {N : ℕ} (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    ContDiffAt ℝ ∞ (fun A : Hermitian N => orderedHermitianEigenvalues A i) H := by
  let eig : Hermitian N → ℝ := fun A => orderedHermitianEigenvalues A i
  have hEig : Continuous eig := (continuous_apply i).comp continuous_orderedHermitianEigenvalues
  let hF : ContDiffAt ℝ ∞ portSpectralHermitianSimpleSpectrum_hermitianCharacteristic (H, eig H) :=
    portSpectralHermitianSimpleSpectrum_contDiff_hermitianCharacteristic.contDiffAt
  let hI := portSpectralHermitianSimpleSpectrum_isInvertible_fderiv_hermitianCharacteristic_inr H i hH
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hgraph : Tendsto (fun A => (A, eig A)) (𝓝 H) (𝓝 (H, eig H)) :=
    continuousAt_id.prodMk hEig.continuousAt
  have heq : eig =ᶠ[𝓝 H] hF.implicitFunction hn hI := by
    filter_upwards [hgraph.eventually (hF.eventually_apply_eq_iff_implicitFunction hn hI)] with A hA
    exact (hA.mp (by rw [portSpectralHermitianSimpleSpectrum_hermitianCharacteristic_at_eigenvalue, portSpectralHermitianSimpleSpectrum_hermitianCharacteristic_at_eigenvalue])).symm
  exact (hF.contDiffAt_implicitFunction hn hI).congr_of_eventuallyEq heq

end HuaPickrell.MatrixReuse.Finite
