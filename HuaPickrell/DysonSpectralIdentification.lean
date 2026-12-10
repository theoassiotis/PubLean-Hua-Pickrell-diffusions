module

public import HuaPickrell.DysonReuse.GUESpectralLaw
public import HuaPickrell.DysonReuse.GUETranslation
public import HuaPickrell.MatrixKernelTransport

/-! Static diagonal-source GUE spectral identification on the Hermitian carrier.
Entry-coordinate variances are q on the diagonal and q/2 in each upper real and imaginary part.
The finite Gaussian spectral calculation is supplied by HuaPickrell.DysonReuse.GUESpectralLaw.
 -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory CauchyMoments InterlacingDiffusions
open scoped NNReal ENNReal BigOperators

namespace HuaPickrell.DysonReuse

set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The static sorted spectral map is the receiving native ordered spectrum. -/
theorem denseWegnerAscendingSpectrumSubtype_eq_orderedSpectrum {N : ℕ}
    (H : CauchyMoments.HermitianMatrix N) :
    denseWegnerAscendingSpectrumSubtype H =
      orderedSpectrum (MatrixProcess.nativeHermitianEquiv N H) := by
  apply denseWegnerAscendingTuple_eq_of_charpoly_eq
  change (CauchyMoments.hermitianDiagonal (denseWegnerAscendingSpectrum H) :
    Matrix (Fin N) (Fin N) ℂ).charpoly = _
  rw [denseWegnerAscendingSpectrum_charpoly]
  symm
  have hrev : (orderedSpectrum (MatrixProcess.nativeHermitianEquiv N H)).val =
      fun i => (BoundaryMatrix.spectrum (MatrixProcess.nativeHermitianEquiv N H)).val i.rev := rfl
  rw [hrev]
  simp only [CauchyMoments.hermitianDiagonal, Matrix.charpoly_diagonal]
  have hc := BoundaryMatrix.charpoly_spectrum (MatrixProcess.nativeHermitianEquiv N H)
  have hval : (MatrixProcess.nativeHermitianEquiv N H).val =
      (H : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [hval] at hc
  have hc' : (∏ i : Fin N, (Polynomial.X - Polynomial.C
      ((BoundaryMatrix.spectrum (MatrixProcess.nativeHermitianEquiv N H)).val i : ℂ))) =
      (H : Matrix (Fin N) (Fin N) ℂ).charpoly := by
    simpa only [OrbitalBeta.Draft.rowPolynomial, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe] using hc
  exact (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin N))
    (fun i => Polynomial.X - Polynomial.C
      ((BoundaryMatrix.spectrum (MatrixProcess.nativeHermitianEquiv N H)).val i : ℂ))).trans hc'


/-- Strict-start diagonal-source GUE spectral law, directly on the receiving
weak increasing chamber, including the empty rank. -/
theorem denseGUEEntryLaw_orderedSpectrum {N : ℕ} (x : StrictY N)
    {q : ℝ} (hq : 0 < q) :
    (denseGUEEntryLaw N x.val q).map
        (orderedSpectrum ∘ MatrixProcess.nativeHermitianEquiv N) =
      (gaussianDyson N q.toNNReal x).map
        (fun y => (⟨y.val, y.property.monotone⟩ : Chamber N)) := by
  have h := denseGUEEntryLaw_spectralImage x hq
  change (denseGUEEntryLaw N x.val q).map
    (fun H => orderedSpectrum (MatrixProcess.nativeHermitianEquiv N H)) =
      (gaussianDyson N q.toNNReal x).map strictChamberTuple
  simpa only [← denseWegnerAscendingSpectrumSubtype_eq_orderedSpectrum] using h

end HuaPickrell.DysonReuse
