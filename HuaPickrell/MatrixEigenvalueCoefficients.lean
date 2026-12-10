module

public import HuaPickrell.Definitions
import Mathlib.Tactic

/-! The coefficient calculation in arXiv:1703.01813v3, §7.
The the drift in (20) and the removal of the extra `1`
in the preceding choice of `b` and the proof of Proposition 7.2.
The input to this calculation is the source's matrix eigenvalue formula. -/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace HuaPickrell.MatrixProcess

/-- The literal scalar matrix drift in (20), before adding the trace term. -/
def matrixScalarDrift (s : ℂ) (n : ℕ) (x : ℝ) : ℝ :=
  (-(n : ℝ) - 2 * s.re) * x + 2 * s.im

/-- The squared spectral root in the matrix Brownian coefficient. -/
def matrixRootSquare (x : ℝ) : ℝ := a x / 2

/-- The scalar noise coefficient supplied by the eigenvalue formula of §7. -/
theorem matrixRadialNoise_eq (x : ℝ) :
    2 * Real.sqrt (matrixRootSquare x) = sigma x := by
  have ha : 0 ≤ a x := by unfold a; positivity
  have h1 : (2 * Real.sqrt (matrixRootSquare x)) ^ 2 = 2 * a x := by
    rw [mul_pow, matrixRootSquare, Real.sq_sqrt (by positivity)]
    ring
  have h2 : (sigma x)^2 = 2 * a x := Real.sq_sqrt (by positivity)
  exact (sq_eq_sq_iff_eq_or_eq_neg).mp (h1.trans h2.symm) |>.elim id (fun h => by
    have hl : 0 ≤ 2 * Real.sqrt (matrixRootSquare x) := by positivity
    have hr : 0 ≤ sigma x := Real.sqrt_nonneg _
    linarith)

/-- The repulsive drift following from the matrix eigenvalue formula with
`g=1` and squared spectral root `(1+x²)/2`. -/
def matrixRadialDrift (s : ℂ) (n : ℕ) (i : Fin n) (x : Chamber n) : ℝ :=
  matrixScalarDrift s n (x.val i) + (∑ j, x.val j) +
    ∑ j ∈ Finset.univ.erase i,
      2 * (matrixRootSquare (x.val i) + matrixRootSquare (x.val j)) /
        (x.val i - x.val j)

/-- Cancellation of the trace term gives exactly the drift in (11) on
the simple-spectrum chamber, with the original time normalization. -/
theorem matrixRadialDrift_eq_particleDrift (s : ℂ) {n : ℕ} (i : Fin n) (x : Chamber n)
    (hx : Strict x) : matrixRadialDrift s n i x = particleDrift s n i x := by
  classical
  let J := Finset.univ.erase i
  have hTerm (j : Fin n) (hj : j ∈ J) :
      2 * (matrixRootSquare (x.val i) + matrixRootSquare (x.val j)) /
          (x.val i - x.val j) =
      2 * a (x.val i) / (x.val i - x.val j) - (x.val i + x.val j) := by
    have hne := (Finset.mem_erase.mp hj).1
    have hd : x.val i - x.val j ≠ 0 := sub_ne_zero.mpr (fun h => hne (hx.injective h).symm)
    unfold matrixRootSquare a
    field_simp [hd]
    ring
  have hSum : (∑ j ∈ J, (x.val i + x.val j)) = (n - 2 : ℝ) * x.val i + ∑ j, x.val j := by
    have hn : 0 < n := Fin.pos i
    have hc : J.card = n - 1 := by simp [J]
    have he : (∑ j ∈ J, x.val j) + x.val i = ∑ j, x.val j :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc,
      Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
    linarith only [he]
  unfold matrixRadialDrift particleDrift matrixScalarDrift drift
  change _ + _ + (∑ j ∈ J, _) = _ + ∑ j ∈ J, _
  rw [Finset.sum_congr rfl hTerm, Finset.sum_sub_distrib, hSum]
  ring

end HuaPickrell.MatrixProcess
