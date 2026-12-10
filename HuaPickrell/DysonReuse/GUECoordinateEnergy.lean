module

/- Gaussian Hermitian coordinate energy.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import CauchyMoments.HermitianCoordinates
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-! The literal Hermitian trace-square energy in the independent real
entry coordinates. This module does not import the GUE density work. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace HuaPickrell.DysonReuse

private theorem sum_symmetric_ordered_pairs
    {ι : Type*} [Fintype ι] [LinearOrder ι] (f : ι → ι → ℝ)
    (hsymm : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) +
      2 * ∑ p : {ij : ι × ι // ij.1 < ij.2}, f p.1.1 p.1.2 := by
  classical
  let U := ∑ i, ∑ j, if i < j then f i j else 0
  let L := ∑ i, ∑ j, if j < i then f i j else 0
  have hLower : L = U := by
    dsimp only [L, U]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsymm j i]
  have hUpper : (∑ p : {ij : ι × ι // ij.1 < ij.2}, f p.1.1 p.1.2) = U := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : ι × ι => p.1 < p.2))
      (by simp) (fun p : ι × ι => f p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  have hdiag : (∑ i, ∑ j, if i = j then f i i else 0) = ∑ i, f i i := by simp
  have hsplit (i j : ι) : f i j =
      (if i = j then f i i else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, not_lt_of_ge hij.le]
    · simp
    · simp [hji, hji.ne', not_lt_of_ge hji.le]
  have hsum : (∑ i, ∑ j, f i j) = ∑ i, ∑ j,
      ((if i = j then f i i else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ => hsplit i j)
  simp only [Finset.sum_add_distrib] at hsum
  rw [hdiag] at hsum
  change (∑ i, ∑ j, f i j) = (∑ i, f i i) + U + L at hsum
  rw [hLower] at hsum
  rw [hUpper]
  linarith

/-- Exact coordinate energy: each diagonal real coordinate occurs once,
and each independent strict-upper complex coordinate occurs twice. -/
theorem denseGUE_trace_square_coordinate_energy {n : ℕ}
    (H : CauchyMoments.HermitianMatrix n) :
    (Matrix.trace ((H : Matrix (Fin n) (Fin n) ℂ) * (H : Matrix (Fin n) (Fin n) ℂ))).re =
      (∑ i : Fin n, ((H : Matrix (Fin n) (Fin n) ℂ) i i).re ^ 2) +
        2 * ∑ p : CauchyMoments.HermitianUpperIndex n,
          (((H : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2).re ^ 2 +
            ((H : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2).im ^ 2) := by
  let M : Matrix (Fin n) (Fin n) ℂ := (H : Matrix (Fin n) (Fin n) ℂ)
  have hterm (i j : Fin n) : (M i j * M j i).re = (M i j).re ^ 2 + (M i j).im ^ 2 := by
    have hh : star (M i j) = M j i := H.isHermitian.apply j i
    rw [← hh, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
    ring
  have hsymm (i j : Fin n) : (M i j).re ^ 2 + (M i j).im ^ 2 =
      (M j i).re ^ 2 + (M j i).im ^ 2 := by
    have hh : star (M i j) = M j i := H.isHermitian.apply j i
    rw [← hh]
    simp
  have hdiag (i : Fin n) : (M i i).im = 0 := by
    have hh := congrArg Complex.im (H.diagonal_real i)
    simpa only [Complex.ofReal_im] using hh.symm
  change (Matrix.trace (M * M : Matrix (Fin n) (Fin n) ℂ)).re = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  simp_rw [hterm]
  rw [sum_symmetric_ordered_pairs _ hsymm]
  simp only [hdiag, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero]
  rfl

/-- The inverse coordinate chart has precisely the same weighted energy. -/
theorem denseGUE_trace_square_from_coordinates {n : ℕ}
    (c : CauchyMoments.HermitianCoordinates n) :
    (Matrix.trace
      ((CauchyMoments.hermitianFromCoordinates c : Matrix (Fin n) (Fin n) ℂ) *
        (CauchyMoments.hermitianFromCoordinates c : Matrix (Fin n) (Fin n) ℂ))).re =
      (∑ i : Fin n, (c.1 i) ^ 2) +
        2 * ∑ p : CauchyMoments.HermitianUpperIndex n, ((c.2 p).1 ^ 2 + (c.2 p).2 ^ 2) := by
  rw [denseGUE_trace_square_coordinate_energy]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [CauchyMoments.hermitianFromCoordinates_diagonal]
    rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [CauchyMoments.hermitianFromCoordinates_upper _ _ _ p.2]

end HuaPickrell.DysonReuse
