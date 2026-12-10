module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Ordering of the actual scalar eigenvalue sums in the chamber expansion
(39) of arXiv:1607.07182v3. Lean indices start at zero, so the paper's
first selection is `Fin.val`. -/

@[expose] public section
noncomputable section

open scoped BigOperators
namespace InterlacingDiffusions

/-- Every increasing selection lies coordinatewise above the initial block. -/
theorem fin_val_le_of_strictMono_spectralSelection {n : ℕ}
    {a : Fin n → ℕ} (ha : StrictMono a) (i : Fin n) : (i : ℕ) ≤ a i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := ha (Fin.castSucc_lt_succ (i := j))
      simp only [Fin.val_succ,Fin.val_castSucc] at ih ⊢
      omega

/-- A noninitial selection uses a scalar eigenindex beyond the initial block. -/
theorem fin_last_lt_of_ne_first_spectralSelection {n : ℕ}
    {a : Fin (n+1) → ℕ} (ha : StrictMono a) (hne : a ≠ Fin.val) :
    n < a (Fin.last n) := by
  by_contra! hlast
  apply hne
  have hUpper (i : Fin (n+1)) : a i ≤ i.val := by
    induction i using Fin.reverseInduction with
    | last => simpa only [Fin.val_last] using hlast
    | cast j ih =>
      have h := ha (Fin.castSucc_lt_succ (i := j))
      simp only [Fin.val_succ,Fin.val_castSucc] at ih ⊢
      omega
  exact funext fun i => (hUpper i).antisymm (fin_val_le_of_strictMono_spectralSelection ha i)

/-- The sum of the first (n) scalar eigenvalues is a lower bound for
every increasing (n)-selection, including the empty selection. -/
theorem sum_first_spectralSelection_le {n : ℕ} {lam : ℕ → ℝ} (hlam : Monotone lam)
    {a : Fin n → ℕ} (ha : StrictMono a) :
    (∑ i : Fin n, lam i.val) ≤ ∑ i, lam (a i) :=
  Finset.sum_le_sum fun i _ => hlam (fin_val_le_of_strictMono_spectralSelection ha i)

/-- All other selections are separated from the minimum by at least
the scalar gap crossing the top of the initial block. -/
theorem spectralSelection_gap_le {n : ℕ} {lam : ℕ → ℝ} (hlam : Monotone lam)
    {a : Fin (n+1) → ℕ} (ha : StrictMono a) (hne : a ≠ Fin.val) :
    (∑ i : Fin (n+1), lam i.val) + (lam (n+1) - lam n) ≤ ∑ i, lam (a i) := by
  have hLower :
      (∑ i : Fin n, lam i.val) ≤ ∑ i : Fin n, lam (a i.castSucc) :=
    Finset.sum_le_sum fun i _ => hlam (fin_val_le_of_strictMono_spectralSelection ha i.castSucc)
  have hLast : lam (n+1) ≤ lam (a (Fin.last n)) :=
    hlam (Nat.succ_le_of_lt (fin_last_lt_of_ne_first_spectralSelection ha hne))
  rw [Fin.sum_univ_castSucc (fun i : Fin (n+1) => lam i.val),
    Fin.sum_univ_castSucc (fun i : Fin (n+1) => lam (a i)),Fin.val_last]
  simp only [Fin.val_castSucc]
  linarith only [hLower,hLast]

/-- The closest competitor keeps the first (n) indices and raises the
last by one. Thus the gap bound is sharp and is attained. -/
theorem exists_spectralSelection_attains_gap (n : ℕ) (lam : ℕ → ℝ) :
    ∃ a : Fin (n+1) → ℕ, StrictMono a ∧ a ≠ Fin.val ∧
      (∑ i, lam (a i)) = (∑ i : Fin (n+1), lam i.val) + (lam (n+1) - lam n) := by
  let a : Fin (n+1) → ℕ := Fin.snoc (fun i : Fin n => i.val) (n+1)
  refine ⟨a,?_,?_,?_⟩
  · intro i j hij
    revert hij
    induction j using Fin.lastCases with
    | last =>
      intro h
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ h).elim
      | cast i => simpa only [a,Fin.snoc_castSucc,Fin.snoc_last] using i.isLt.trans (Nat.lt_succ_self n)
    | cast j =>
      intro h
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) h).elim
      | cast i => simpa only [a,Fin.snoc_castSucc,Fin.lt_def,Fin.val_castSucc] using h
  · intro h
    have hh := congrFun h (Fin.last n)
    simp only [a,Fin.snoc_last,Fin.val_last] at hh
    omega
  · rw [Fin.sum_univ_castSucc (fun i : Fin (n+1) => lam (a i)),
      Fin.sum_univ_castSucc (fun i : Fin (n+1) => lam i.val)]
    simp only [a,Fin.snoc_last,Fin.snoc_castSucc,Fin.val_last,Fin.val_castSucc]
    ring

/-- The minimum in the actual chamber eigenvalue list is simple when the
scalar eigenvalues are strictly ordered. -/
theorem sum_spectralSelection_eq_first_iff {n : ℕ} {lam : ℕ → ℝ}
    (hlam : StrictMono lam) {a : Fin n → ℕ} (ha : StrictMono a) :
    (∑ i, lam (a i)) = (∑ i : Fin n, lam i.val) ↔ a = Fin.val := by
  refine ⟨?_,fun h => by rw [h]⟩
  cases n with
  | zero =>
    intro _
    exact funext fun i => Fin.elim0 i
  | succ n =>
    intro h
    by_contra hne
    have hgap := spectralSelection_gap_le hlam.monotone ha hne
    have hpos := hlam (Nat.lt_succ_self n)
    linarith only [h,hgap,hpos]

/-- Positive-time modes other than the first have exponential ratio at
most the exponential of the negative sharp gap. -/
theorem spectralSelection_exp_ratio_le {n : ℕ} {lam : ℕ → ℝ} (hlam : Monotone lam)
    {a : Fin (n+1) → ℕ} (ha : StrictMono a) (hne : a ≠ Fin.val)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(∑ i, lam (a i))*t) / Real.exp (-(∑ i : Fin (n+1), lam i.val)*t) ≤
      Real.exp (-(lam (n+1) - lam n)*t) := by
  rw [← Real.exp_sub,Real.exp_le_exp]
  have hgap := spectralSelection_gap_le hlam ha hne
  have hmul := mul_le_mul_of_nonneg_right hgap ht
  linarith only [hmul]

end InterlacingDiffusions
