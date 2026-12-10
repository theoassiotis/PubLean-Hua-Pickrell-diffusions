module


public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-! Weak Determinant for Hermitian matrix diffusions.
The Hermitian carrier is CauchyMoments.HermitianMatrix.
 -/


noncomputable section

/-! The weak determinant used in §2.6 of arXiv:2408.00717v2.
A permutation assigns both a law and a derivative order to each coordinate.
The full-space pairing carries the inverse-factorial normalization. -/

open Filter Set
open scoped ContDiff BigOperators Topology

namespace HuaPickrell.MatrixReuse.Approximation

/-- The descending Vandermonde of the paper. -/
noncomputable def descendingVandermonde {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  (Matrix.vandermonde (fun i => -x i)).det

theorem descendingVandermonde_eq_product {K : ℕ} (x : Fin K → ℝ) :
    descendingVandermonde x = ∏ i, ∏ j > i, (x i - x j) := by
  rw [descendingVandermonde, Matrix.det_vandermonde]
  simp only [neg_sub_neg]

theorem contDiff_descendingVandermonde {K : ℕ} :
    ContDiff ℝ ∞ (descendingVandermonde : (Fin K → ℝ) → ℝ) := by
  rw [show @descendingVandermonde K = _ from funext descendingVandermonde_eq_product]
  exact contDiff_prod fun i _ => contDiff_prod fun j _ =>
    (contDiff_apply ℝ (fun _ : Fin K => ℝ) i).sub (contDiff_apply ℝ (fun _ : Fin K => ℝ) j)


end HuaPickrell.MatrixReuse.Approximation
