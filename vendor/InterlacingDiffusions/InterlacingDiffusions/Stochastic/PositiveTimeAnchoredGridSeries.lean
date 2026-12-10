module

public import InterlacingDiffusions.Stochastic.PositiveTimeAnchoredGrid
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A summable fourth-moment majorant for the checked anchored grid. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped NNReal ENNReal BigOperators

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- The elapsed time for each tested predecessor increment. -/
def anchoredGridDuration (T : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  anchoredGridEnd T n k - anchoredGridStart T n k

theorem anchoredGridDuration_le (T : ℝ≥0) (n k : ℕ) (hk : k ≤ 32^n) :
    anchoredGridDuration T n k ≤ 32*T/32^n := by
  refine (anchoredGridEnd_sub_start_le T n k hk).trans ?_
  cases n with
  | zero =>
    simp only [Nat.zero_sub,pow_zero,div_one]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    have hn : (32:ℝ≥0)^n ≠ 0 := by positivity
    field_simp
    rfl

private theorem grid_fourthMoment_scaling (T ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ((32*T)/(32:ℝ)^n)^2 / (anchoredGridThreshold ε n)^4 =
      (16384*T^2/ε^4) * (1/64:ℝ)^n := by
  have hs : ((1/64:ℝ)^n) * ((1/2:ℝ)^(n+1))^4 = (1/1024:ℝ)^n * (1/16:ℝ) := by
    calc
      _ = ((1/64:ℝ)^n * ((1/2:ℝ)^4)^n) * (1/2:ℝ)^4 := by
        rw [pow_right_comm (1/2:ℝ) (n+1) 4,pow_succ ((1/2:ℝ)^4) n]
        ring
      _ = _ := by rw [← mul_pow]; norm_num
  have hδ : 0 < anchoredGridThreshold ε n := by unfold anchoredGridThreshold; positivity
  apply (div_eq_iff (pow_ne_zero _ hδ.ne')).2
  rw [anchoredGridThreshold,mul_pow]
  calc
    _ = (32*T)^2/(1024:ℝ)^n := by
      rw [div_pow,pow_right_comm (32:ℝ) n 2]
      norm_num
    _ = (16384*T^2) * ((1/1024:ℝ)^n * (1/16:ℝ)) := by
      rw [div_eq_mul_inv, ← inv_pow, inv_eq_one_div]
      ring
    _ = _ := by
      rw [← hs]
      field_simp [hε.ne']

private theorem grid_fourthMoment_term_le
    (C T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (n k : ℕ) (hk : k ≤ 32^n) :
    (C : ℝ≥0∞) * (anchoredGridDuration T n k : ℝ≥0∞)^2 /
        ENNReal.ofReal ((anchoredGridThreshold ε n)^4) ≤
      (16384 : ℝ≥0∞) * (C : ℝ≥0∞) * (T : ℝ≥0∞)^2 /
        ENNReal.ofReal (ε^4) * (64:ℝ≥0∞)⁻¹^n := by
  have hδ : 0 < anchoredGridThreshold ε n := by unfold anchoredGridThreshold; positivity
  have hReal : (anchoredGridDuration T n k : ℝ) ≤ 32*(T:ℝ)/(32:ℝ)^n := by
    exact_mod_cast anchoredGridDuration_le T n k hk
  have hTerm : (C:ℝ) * (anchoredGridDuration T n k : ℝ)^2 /
      (anchoredGridThreshold ε n)^4 ≤
      (16384*(C:ℝ)*(T:ℝ)^2/ε^4) * (1/64:ℝ)^n := calc
    _ ≤ (C:ℝ) * (((32:ℝ)*(T:ℝ))/(32:ℝ)^n)^2 / (anchoredGridThreshold ε n)^4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hReal _) (by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_div_assoc,(grid_fourthMoment_scaling (T:ℝ) ε hε n)]
      ring
  have h₁ := ENNReal.ofReal_le_ofReal hTerm
  rw [ENNReal.ofReal_div_of_pos (pow_pos hδ _), ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_pow (anchoredGridDuration T n k).coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16384*(C:ℝ)*(T:ℝ)^2/ε^4),
    ENNReal.ofReal_div_of_pos (pow_pos hε _),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16384*(C:ℝ)),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16384),
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_pow T.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/64:ℝ)),
    ENNReal.ofReal_div_of_pos (by norm_num : 0 < (64:ℝ))] at h₁
  norm_num [ENNReal.div_eq_inv_mul] at h₁ ⊢
  exact h₁

/-- Summing all grid comparisons costs at most a finite constant times
the square of the window length divided by the fourth power of the
exit threshold. -/
theorem anchoredGrid_fourthMoment_series_le (C T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    (∑' j : Σ n : ℕ, Fin (32^n+1),
      (C : ℝ≥0∞) * (anchoredGridDuration T j.1 j.2.val : ℝ≥0∞)^2 /
        ENNReal.ofReal ((anchoredGridThreshold ε j.1)^4)) ≤
      (65536 * (C : ℝ≥0∞)) * (T : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4) := by
  let a := (16384 : ℝ≥0∞) * (C : ℝ≥0∞) * (T : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4)
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' n : ℕ, (2*a) * (2:ℝ≥0∞)⁻¹^n := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [tsum_fintype]
      calc
        _ ≤ ∑ _k : Fin (32^n+1), a * (64:ℝ≥0∞)⁻¹^n :=
          Finset.sum_le_sum fun k _ => grid_fourthMoment_term_le C T ε hε n k.val (Nat.le_of_lt_succ k.isLt)
        _ = ((32:ℝ≥0∞)^n+1) * (a * (64:ℝ≥0∞)⁻¹^n) := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
            Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
        _ ≤ (2 * (32:ℝ≥0∞)^n) * (a * (64:ℝ≥0∞)⁻¹^n) := by
          rw [two_mul]
          gcongr
          exact one_le_pow₀ (by norm_num)
        _ = (2*a) * (2:ℝ≥0∞)⁻¹^n := by
          have h : (32:ℝ≥0∞) * (64:ℝ≥0∞)⁻¹ = (2:ℝ≥0∞)⁻¹ := by
            have h' : (32:ℝ≥0) * (64:ℝ≥0)⁻¹ = (2:ℝ≥0)⁻¹ := by norm_num
            simpa only [ENNReal.coe_mul,ENNReal.coe_inv (by norm_num : (64:ℝ≥0) ≠ 0),
              ENNReal.coe_inv_two,ENNReal.coe_ofNat] using
              congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h'
          calc
            _ = (2*a) * ((32:ℝ≥0∞)^n * (64:ℝ≥0∞)⁻¹^n) := by ac_rfl
            _ = _ := by rw [← mul_pow,h]
    _ = _ := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
      dsimp only [a]
      simp only [div_eq_mul_inv]
      calc
        _ = ((2*16384*2:ℝ≥0∞) * (C:ℝ≥0∞)) *
            (T:ℝ≥0∞)^2 * (ENNReal.ofReal (ε^4))⁻¹ := by ac_rfl
        _ = _ := by norm_num

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
