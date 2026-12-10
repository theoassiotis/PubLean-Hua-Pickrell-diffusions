module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Mul

public import HuaPickrell.MatrixReuse.SpectralWeakDeterminant

@[expose] public section

/-! Vandermonde Transform for Hermitian matrix diffusions.
The Hermitian carrier is CauchyMoments.HermitianMatrix.
 -/


noncomputable section

/-! Logarithmic derivatives of the positive Vandermonde and the
differential Doob transform in Proposition 3.7 of arXiv:2408.00717v2.
The identities apply on the simple-spectrum locus. -/

open Finset
open scoped BigOperators ContDiff

namespace HuaPickrell.MatrixReuse.Finite

open HuaPickrell.MatrixReuse.Approximation

def portSpectralVandermondeTransform_orderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter fun p => p.1 < p.2

theorem portSpectralVandermondeTransform_mem_orderedPairs {N : ℕ} (p : Fin N × Fin N) :
    p ∈ portSpectralVandermondeTransform_orderedPairs N ↔ p.1 < p.2 := by simp [portSpectralVandermondeTransform_orderedPairs]

theorem portSpectralVandermondeTransform_descendingVandermonde_eq_pairProduct {N : ℕ} (x : Fin N → ℝ) :
    descendingVandermonde x = ∏ p ∈ portSpectralVandermondeTransform_orderedPairs N, (x p.1 - x p.2) := by
  rw [descendingVandermonde_eq_product, portSpectralVandermondeTransform_orderedPairs, Finset.prod_filter, Fintype.prod_prod_type]
  congr 1
  funext i
  have hi : Finset.Ioi i = univ.filter (fun j => i < j) := by ext j; simp
  rw [hi, Finset.prod_filter]

theorem descendingVandermonde_pos {N : ℕ} {x : Fin N → ℝ} (hx : StrictAnti x) :
    0 < descendingVandermonde x := by
  rw [portSpectralVandermondeTransform_descendingVandermonde_eq_pairProduct]
  exact Finset.prod_pos fun p hp => sub_pos.mpr (hx ((portSpectralVandermondeTransform_mem_orderedPairs p).mp hp))

theorem portSpectralVandermondeTransform_hasDerivAt_update_coordinate {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => Function.update x i t j) (if j = i then 1 else 0) (x i) := by
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self, if_true] using hasDerivAt_id' (x i)
  · simpa only [Function.update_of_ne h, ite_eq_right h] using hasDerivAt_const (x i) (x j)

noncomputable def portSpectralVandermondeTransform_pairLogDerivative {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (p : Fin N × Fin N) : ℝ :=
  ((if p.1 = i then 1 else 0) - (if p.2 = i then 1 else 0)) / (x p.1 - x p.2)

theorem portSpectralVandermondeTransform_sum_pairLogDerivative {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    ∑ p ∈ portSpectralVandermondeTransform_orderedPairs N, portSpectralVandermondeTransform_pairLogDerivative x i p = ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
  let s := (portSpectralVandermondeTransform_orderedPairs N).filter (fun p => p.1 = i ∨ p.2 = i)
  have hcut : (∑ p ∈ s, portSpectralVandermondeTransform_pairLogDerivative x i p) =
      ∑ p ∈ portSpectralVandermondeTransform_orderedPairs N, portSpectralVandermondeTransform_pairLogDerivative x i p := by
    dsimp only [s]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hi : p.1 = i ∨ p.2 = i
    · rw [ite_eq_left hi]
    · obtain ⟨h₁,h₂⟩ := not_or.mp hi
      simp [portSpectralVandermondeTransform_pairLogDerivative, h₁, h₂]
  rw [← hcut]
  let F (j : Fin N) := (min i j, max i j)
  let G (p : Fin N × Fin N) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin N × Fin N) : p ∈ s ↔ p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i) := by
    simp [s, portSpectralVandermondeTransform_mem_orderedPairs]
  have hF (j : Fin N) (hj : j ∈ univ.erase i) : F j ∈ s := by
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp [F, min_eq_right h.le, max_eq_left h.le, hmem, h]
    · simp [F, min_eq_left h.le, max_eq_right h.le, hmem, h]
  have hG (p : Fin N × Fin N) (hp : p ∈ s) : G p ∈ univ.erase i := by
    obtain ⟨h₁,h₂⟩ := (hmem p).mp hp
    by_cases he : p.1 = i
    · simp [G, he, (ne_of_gt (he ▸ h₁))]
    · simp [G, he]
  symm
  refine Finset.sum_nbij' F G hF hG ?_ ?_ ?_
  · intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp [F, G, min_eq_right h.le, max_eq_left h.le, h.ne]
    · simp [F, G, min_eq_left h.le, max_eq_right h.le]
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab, hp'⟩ := (hmem (a,b)).mp hp
    change a < b at hab
    change a = i ∨ b = i at hp'
    rcases hp' with rfl | rfl
    · simp [F, G, min_eq_left hab.le, max_eq_right hab.le]
    · simp [F, G, min_eq_right hab.le, max_eq_left hab.le, hab.ne]
  · intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp only [F, min_eq_right h.le, max_eq_left h.le, portSpectralVandermondeTransform_pairLogDerivative,
        ite_eq_right h.ne, zero_sub]
      rw [show x j - x i = -(x i - x j) by ring, neg_div_neg_eq]
      exact (one_div _).symm
    · simp [F, min_eq_left h.le, max_eq_right h.le, portSpectralVandermondeTransform_pairLogDerivative, h.ne.symm, one_div]

/-- The exact coordinate derivative on rows with distinct coordinates. -/
theorem deriv_descendingVandermonde_coordinate {N : ℕ} (x : Fin N → ℝ)
    (hx : Function.Injective x) (i : Fin N) :
    deriv (fun t => descendingVandermonde (Function.update x i t)) (x i) =
      descendingVandermonde x * ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
  let s := portSpectralVandermondeTransform_orderedPairs N
  let f (p : Fin N × Fin N) (t : ℝ) := Function.update x i t p.1 - Function.update x i t p.2
  let d (p : Fin N × Fin N) : ℝ := (if p.1 = i then 1 else 0) - (if p.2 = i then 1 else 0)
  have hf (p : Fin N × Fin N) (hp : p ∈ s) : HasDerivAt (f p) (d p) (x i) :=
    (portSpectralVandermondeTransform_hasDerivAt_update_coordinate x i p.1).sub (portSpectralVandermondeTransform_hasDerivAt_update_coordinate x i p.2)
  have hD := (HasDerivAt.fun_finsetProd hf).deriv
  have he : (fun t => descendingVandermonde (Function.update x i t)) = fun t => ∏ p ∈ s, f p t :=
    funext fun t => portSpectralVandermondeTransform_descendingVandermonde_eq_pairProduct (Function.update x i t)
  rw [he, hD, ← portSpectralVandermondeTransform_sum_pairLogDerivative, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hden : x p.1 - x p.2 ≠ 0 := sub_ne_zero.mpr
    (fun h => (ne_of_lt ((portSpectralVandermondeTransform_mem_orderedPairs p).mp hp)) (hx h))
  have hprod : (∏ q ∈ s.erase p, f q (x i)) = descendingVandermonde x / (x p.1-x p.2) := by
    apply (eq_div_iff hden).mpr
    simpa only [f, Function.update_eq_self, portSpectralVandermondeTransform_descendingVandermonde_eq_pairProduct] using
      (Finset.prod_erase_mul s (fun q => f q (x i)) hp)
  rw [hprod, smul_eq_mul]
  change (descendingVandermonde x / (x p.1-x p.2)) * d p =
    descendingVandermonde x * (d p / (x p.1-x p.2))
  ring


end HuaPickrell.MatrixReuse.Finite
