module

/- Measurability of the ordered spectral map.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import CauchyMoments.HermitianSpectralCoefficients
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Actual ordered finite Hermitian spectra are measurable. The proof uses
the faithful continuous characteristic-coefficient statistic and the Borel
inverse theorem on the closed weak increasing chamber, retaining collisions. -/

@[expose] public section
open Set Filter MeasureTheory Matrix Polynomial
open scoped Topology BigOperators
namespace HuaPickrell.DysonReuse
noncomputable section

/-- The weak increasing chamber; repeated eigenvalues are included. -/
abbrev DenseWegnerAscendingTuple (N : ℕ) := {x : Fin N → ℝ // Monotone x}

/-- Actual eigenvalues, sorted increasingly rather than reindexing an
arbitrary eigenbasis order by a reversal. -/
def denseWegnerAscendingSpectrum {N : ℕ} (H : CauchyMoments.HermitianMatrix N) : Fin N → ℝ :=
  H.isHermitian.eigenvalues ∘ Tuple.sort H.isHermitian.eigenvalues

theorem monotone_denseWegnerAscendingSpectrum {N : ℕ} (H : CauchyMoments.HermitianMatrix N) :
    Monotone (denseWegnerAscendingSpectrum H) := Tuple.monotone_sort _

def denseWegnerAscendingSpectrumSubtype {N : ℕ} (H : CauchyMoments.HermitianMatrix N) :
    DenseWegnerAscendingTuple N := ⟨denseWegnerAscendingSpectrum H,monotone_denseWegnerAscendingSpectrum H⟩

/-- Sorting does not change the literal characteristic polynomial. -/
theorem denseWegnerAscendingSpectrum_charpoly {N : ℕ} (H : CauchyMoments.HermitianMatrix N) :
    (CauchyMoments.hermitianDiagonal (denseWegnerAscendingSpectrum H) : Matrix (Fin N) (Fin N) ℂ).charpoly =
      (H : Matrix (Fin N) (Fin N) ℂ).charpoly := by
  change (Matrix.diagonal (fun i => (denseWegnerAscendingSpectrum H i : ℂ))).charpoly = _
  rw [Matrix.charpoly_diagonal,H.isHermitian.charpoly_eq]
  exact Equiv.prod_comp (Tuple.sort H.isHermitian.eigenvalues)
    (fun i => X-C (H.isHermitian.eigenvalues i : ℂ))

/-- Increasing tuples with the same diagonal characteristic polynomial
are equal, including when roots repeat. -/
theorem denseWegnerAscendingTuple_eq_of_charpoly_eq {N : ℕ}
    (x y : DenseWegnerAscendingTuple N)
    (h : (CauchyMoments.hermitianDiagonal x.1 : Matrix (Fin N) (Fin N) ℂ).charpoly =
      (CauchyMoments.hermitianDiagonal y.1 : Matrix (Fin N) (Fin N) ℂ).charpoly) : x=y := by
  have he := ((CauchyMoments.hermitianDiagonal x.1).isHermitian.eigenvalues_eq_eigenvalues_iff
    (CauchyMoments.hermitianDiagonal y.1).isHermitian).mpr h
  have hm : Finset.univ.val.map x.1 = Finset.univ.val.map y.1 := by
    rw [← CauchyMoments.hermitianDiagonal_eigenvalues_multiset x.1,
      ← CauchyMoments.hermitianDiagonal_eigenvalues_multiset y.1,he]
  have hp : List.Perm (List.ofFn x.1) (List.ofFn y.1) := by
    apply Multiset.coe_eq_coe.mp
    simpa only [Fin.univ_val_map] using hm
  apply Subtype.ext
  exact List.ofFn_injective (hp.eq_of_sortedLE x.2.sortedLE_ofFn y.2.sortedLE_ofFn)

/-- The diagonal coefficient map is a Borel embedding on the entire weak
chamber, with no simplicity or distinct-root restriction. -/
theorem measurableEmbedding_denseWegnerAscendingCoefficients (N : ℕ) :
    MeasurableEmbedding (fun x : DenseWegnerAscendingTuple N =>
      CauchyMoments.hermitianSpectralCoefficients N (CauchyMoments.hermitianDiagonal x.1)) := by
  letI : StandardBorelSpace (DenseWegnerAscendingTuple N) :=
    (isClosed_monotone (α := ℝ) (β := Fin N)).measurableSet.standardBorel
  apply Measurable.measurableEmbedding
  · exact (CauchyMoments.measurable_hermitianSpectralCoefficients N).comp
      ((CauchyMoments.measurable_hermitianDiagonal N).comp measurable_subtype_coe)
  · intro x y h
    exact denseWegnerAscendingTuple_eq_of_charpoly_eq x y
      ((CauchyMoments.hermitianSpectralCoefficients_eq_iff_charpoly_eq _ _).mp h)

/-- Measurability is recovered through the faithful coefficient embedding;
no measurable eigenvector selection or eigenvalue-continuity premise is used. -/
theorem measurable_denseWegnerAscendingSpectrumSubtype (N : ℕ) :
    Measurable (@denseWegnerAscendingSpectrumSubtype N) := by
  apply (measurableEmbedding_denseWegnerAscendingCoefficients N).measurable_comp_iff.mp
  have he : ((fun x : DenseWegnerAscendingTuple N => CauchyMoments.hermitianSpectralCoefficients N
      (CauchyMoments.hermitianDiagonal x.1)) ∘ denseWegnerAscendingSpectrumSubtype) =
      CauchyMoments.hermitianSpectralCoefficients N := by
    funext H
    apply (CauchyMoments.hermitianSpectralCoefficients_eq_iff_charpoly_eq _ _).mpr
    exact denseWegnerAscendingSpectrum_charpoly H
  rw [he]
  exact CauchyMoments.measurable_hermitianSpectralCoefficients N

theorem measurable_denseWegnerAscendingSpectrum (N : ℕ) :
    Measurable (@denseWegnerAscendingSpectrum N) :=
  measurable_subtype_coe.comp (measurable_denseWegnerAscendingSpectrumSubtype N)


/-- Ordered spectra depend only on the literal characteristic polynomial. -/
theorem denseWegnerAscendingSpectrum_eq_of_charpoly_eq {N : ℕ}
    (H K : CauchyMoments.HermitianMatrix N)
    (h : (H : Matrix (Fin N) (Fin N) ℂ).charpoly=(K : Matrix (Fin N) (Fin N) ℂ).charpoly) :
    denseWegnerAscendingSpectrum H=denseWegnerAscendingSpectrum K := by
  exact congrArg Subtype.val (denseWegnerAscendingTuple_eq_of_charpoly_eq
    (denseWegnerAscendingSpectrumSubtype H) (denseWegnerAscendingSpectrumSubtype K)
    ((denseWegnerAscendingSpectrum_charpoly H).trans (h.trans (denseWegnerAscendingSpectrum_charpoly K).symm)))

/-- The actual spectral map is invariant under unitary conjugation. -/
theorem denseWegnerAscendingSpectrum_classFunction (N : ℕ) :
    CauchyMoments.HermitianClassFunction (@denseWegnerAscendingSpectrum N) := by
  intro U H
  exact denseWegnerAscendingSpectrum_eq_of_charpoly_eq _ _ (CauchyMoments.charpoly_hermitianConjugate U H)

/-- The map is the identity on weak increasing real diagonal tuples. -/
theorem denseWegnerAscendingSpectrum_diagonal_of_monotone {N : ℕ}
    (x : Fin N → ℝ) (hx : Monotone x) :
    denseWegnerAscendingSpectrum (CauchyMoments.hermitianDiagonal x)=x := by
  exact congrArg Subtype.val (denseWegnerAscendingTuple_eq_of_charpoly_eq
    (denseWegnerAscendingSpectrumSubtype (CauchyMoments.hermitianDiagonal x)) ⟨x,hx⟩
    (denseWegnerAscendingSpectrum_charpoly _))

/-- On an arbitrary real diagonal the spectral map gives its exact sorted
entries, with full multiplicity. -/
theorem denseWegnerAscendingSpectrum_diagonal {N : ℕ} (x : Fin N → ℝ) :
    denseWegnerAscendingSpectrum (CauchyMoments.hermitianDiagonal x)=x ∘ Tuple.sort x := by
  have hchar : (CauchyMoments.hermitianDiagonal (x ∘ Tuple.sort x) : Matrix (Fin N) (Fin N) ℂ).charpoly =
      (CauchyMoments.hermitianDiagonal x : Matrix (Fin N) (Fin N) ℂ).charpoly := by
    change (Matrix.diagonal (fun i => ((x ∘ Tuple.sort x) i : ℂ))).charpoly =
      (Matrix.diagonal (fun i => (x i : ℂ))).charpoly
    rw [Matrix.charpoly_diagonal,Matrix.charpoly_diagonal]
    exact Equiv.prod_comp (Tuple.sort x) (fun i => X-C (x i:ℂ))
  exact (denseWegnerAscendingSpectrum_eq_of_charpoly_eq _ _ hchar.symm).trans
    (denseWegnerAscendingSpectrum_diagonal_of_monotone _ (Tuple.monotone_sort x))

end
end HuaPickrell.DysonReuse
