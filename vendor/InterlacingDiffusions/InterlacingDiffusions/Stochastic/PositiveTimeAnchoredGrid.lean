module

public import InterlacingDiffusions.Stochastic.PositiveTimeOscillationLimit
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A countable grid of endpoint increments detects every strict
anchored exit of a continuous path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter ContinuousMap
open scoped NNReal Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- The right endpoint of a grid increment, with 32-fold refinement
between levels. -/
def anchoredGridEnd (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := T * (k : ℝ≥0) / 32^n

/-- Compare each grid point to its predecessor on the coarser grid. -/
def anchoredGridStart (T : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  match n with
  | 0 => 0
  | n+1 => anchoredGridEnd T n (k/32)

/-- The per-level thresholds have sum equal to the exit threshold. -/
def anchoredGridThreshold (ε : ℝ) (n : ℕ) : ℝ := ε * (1/2 : ℝ)^(n+1)

theorem anchoredGridEnd_le {T : ℝ≥0} {n k : ℕ} (hk : k ≤ 32^n) :
    anchoredGridEnd T n k ≤ T := by
  have hp : 0 < (32:ℝ≥0)^n := by positivity
  apply (div_le_iff₀ hp).2
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) zero_le

private theorem anchoredGrid_coarse_eq (T : ℝ≥0) (n q : ℕ) :
    anchoredGridEnd T (n+1) (q*32) = anchoredGridEnd T n q := by
  simp only [anchoredGridEnd,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  have hp : (32:ℝ≥0)^n ≠ 0 := by positivity
  field_simp

theorem anchoredGridStart_le_end (T : ℝ≥0) (n k : ℕ) :
    anchoredGridStart T n k ≤ anchoredGridEnd T n k := by
  cases n with
  | zero => exact zero_le
  | succ n =>
    change anchoredGridEnd T n (k/32) ≤ anchoredGridEnd T (n+1) k
    rw [← anchoredGrid_coarse_eq]
    unfold anchoredGridEnd
    gcongr
    exact_mod_cast Nat.div_mul_le_self k 32

/-- Level zero spans the whole interval. Each finer increment spans at
most one cell of its parent mesh. -/
theorem anchoredGridEnd_sub_start_le (T : ℝ≥0) (n k : ℕ) (hk : k ≤ 32^n) :
    anchoredGridEnd T n k - anchoredGridStart T n k ≤ T / 32^(n-1) := by
  cases n with
  | zero => simpa [anchoredGridStart] using anchoredGridEnd_le (T := T) hk
  | succ n =>
    change anchoredGridEnd T (n+1) k - anchoredGridEnd T n (k/32) ≤ T / 32^n
    have hStart := (anchoredGrid_coarse_eq T n (k/32)).symm
    rw [tsub_le_iff_right,hStart]
    have hq : 0 < (32:ℝ≥0)^(n+1) := by positivity
    have hW : T / 32^n = anchoredGridEnd T (n+1) 32 := by
      rw [anchoredGrid_coarse_eq T n 1]
      simp [anchoredGridEnd]
    rw [hW]
    unfold anchoredGridEnd
    rw [add_comm,← add_div,← mul_add,Nat.add_comm 1 n]
    apply div_le_div_of_nonneg_right _ hq.le
    apply mul_le_mul_of_nonneg_left _ zero_le
    have hmod := Nat.mod_lt k (by decide : 0 < 32)
    have hdecomp := Nat.mod_add_div k 32
    have hk' : k ≤ 32 + (k/32)*32 := by omega
    exact_mod_cast hk'

private theorem tendsto_anchoredGrid_lowerApproximation {T r : ℝ≥0} (hT : 0 < T)
    (nFloor : ℕ → ℕ) (hFloor : ∀ n, nFloor n = ⌊((r:ℝ)/(T:ℝ))*(32:ℝ)^n⌋₊) :
    Tendsto (fun n => anchoredGridEnd T n (nFloor n)) atTop (𝓝 r) := by
  apply NNReal.tendsto_coe.mp
  have h := (tendsto_nat_floor_mul_div_atTop (a := (r:ℝ)/(T:ℝ)) (by positivity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (32:ℝ) by norm_num))
  have he : (T:ℝ) * ((r:ℝ)/(T:ℝ)) = (r:ℝ) := by
    rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hT.ne')]
  have h' := h.const_mul (T:ℝ)
  rw [he] at h'
  apply h'.congr
  intro n
  simp only [Function.comp_apply,anchoredGridEnd,NNReal.coe_div,NNReal.coe_mul,
    NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_ofNat,hFloor]
  exact (mul_div_assoc _ _ _).symm

variable {E A : Type*} [MetricSpace E] [MetricSpace A]

/-- A strict elapsed exit is witnessed by one of the countably many
increment tests. -/
theorem exists_anchoredGrid_increment_of_exit (read : C(E,A)) (p : C(ℝ≥0,E))
    {T : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (hExit : p ∈ anchoredElapsedExit read ε T) :
    ∃ (n : ℕ) (k : Fin (32^n+1)), anchoredGridThreshold ε n <
      dist (read (p (anchoredGridEnd T n k.val))) (read (p (anchoredGridStart T n k.val))) := by
  by_contra! hIncr
  have hBound (n k : ℕ) (hk : k ≤ 32^n) :
      dist (read (p (anchoredGridEnd T n k))) (read (p 0)) ≤ ε*(1-(1/2 : ℝ)^(n+1)) := by
    induction n generalizing k with
    | zero =>
      have h := hIncr 0 ⟨k,by simpa using Nat.lt_succ_of_le hk⟩
      have he : (1 : ℝ)/2 = 1-1/2 := by norm_num
      simpa only [anchoredGridStart,anchoredGridThreshold,zero_add,pow_one,← he] using h
    | succ n ih =>
      have hparent : k/32 ≤ 32^n := by
        calc
          _ ≤ 32^(n+1)/32 := Nat.div_le_div_right hk
          _ = _ := by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
      have hprev := ih (k/32) hparent
      have hcur := hIncr (n+1) ⟨k,Nat.lt_succ_of_le hk⟩
      change dist (read (p (anchoredGridEnd T (n+1) k)))
        (read (p (anchoredGridEnd T n (k/32)))) ≤ ε * (1/2 : ℝ)^(n+1+1) at hcur
      calc
        _ ≤ _ := dist_triangle _ (read (p (anchoredGridEnd T n (k/32)))) _
        _ ≤ _ := add_le_add hcur hprev
        _ = _ := by rw [pow_succ (1/2 : ℝ) (n+1)]; ring
  obtain ⟨r,hr,hdist⟩ := hExit
  have hT : 0 < T := by
    by_contra! h
    have h0 := le_antisymm (hr.trans h) (zero_le : 0 ≤ r)
    simp [h0,not_lt_of_ge hε] at hdist
  let nFloor (n : ℕ) : ℕ := ⌊((r:ℝ)/(T:ℝ))*(32:ℝ)^n⌋₊
  have hFlo (n : ℕ) : nFloor n ≤ 32^n := by
    have hf : (r:ℝ)/(T:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hT)).2 (by exact_mod_cast hr)
    apply Nat.floor_le_of_le
    push_cast
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (32:ℝ)^n)
  have hTime := tendsto_anchoredGrid_lowerApproximation hT nFloor (fun _ => rfl)
  have hD : Tendsto (fun n => dist (read (p (anchoredGridEnd T n (nFloor n)))) (read (p 0)))
      atTop (𝓝 (dist (read (p r)) (read (p 0)))) :=
    ((read.continuous.comp p.continuous).dist continuous_const).continuousAt.tendsto.comp hTime
  exact (not_le_of_gt hdist) (le_of_tendsto' hD fun n => (hBound n _ (hFlo n)).trans
    (mul_le_of_le_one_right hε (sub_le_self _ (by positivity))))

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
