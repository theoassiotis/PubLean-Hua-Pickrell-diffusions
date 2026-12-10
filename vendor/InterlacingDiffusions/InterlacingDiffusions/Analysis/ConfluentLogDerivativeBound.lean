module

public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit
public import InterlacingDiffusions.Analysis.HermiteRepeatedNodeRemainder
import Mathlib.Tactic

/-! The inverse-gap bound for the coordinate logarithmic derivative of an
evaluation determinant near a common starting point. -/

@[expose] public section
noncomputable section

open Filter Set Finset
open scoped ContDiff Topology

namespace InterlacingDiffusions

private theorem vandermonde_delete_mul_abs_gaps {m : ℕ} {z : Fin (m+1) → ℝ}
    (hz : StrictMono z) (i : Fin (m+1)) :
    vandermonde z = vandermonde (z ∘ i.succAbove) * ∏ j ∈ Finset.univ.erase i, |z i - z j| := by
  let σ := i.cycleRange.symm
  have hperm : |vandermonde (z ∘ σ)| = |vandermonde z| := by
    change |(Matrix.vandermonde (z ∘ σ)).det| = _
    rw [show Matrix.vandermonde (z ∘ σ) = (Matrix.vandermonde z).submatrix σ id from rfl,
      Matrix.det_permute, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, vandermonde]
  have hfirst : vandermonde (z ∘ σ) =
      (∏ j : Fin m, (z (i.succAbove j) - z i)) * vandermonde (z ∘ i.succAbove) := by
    rw [vandermonde_eq_prod (z ∘ σ), Fin.prod_univ_succ, vandermonde_eq_prod (z ∘ i.succAbove)]
    simp only [Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, Function.comp_apply, σ,
      Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]
  have hmap : Finset.univ.map (Fin.succAboveEmb i) = Finset.univ.erase i := by
    ext j
    simp [Fin.exists_succAbove_eq_iff]
  rw [← abs_of_pos (vandermonde_pos hz), ← hperm, hfirst, abs_mul,
    abs_of_pos (vandermonde_pos (hz.comp (Fin.strictMono_succAbove i))), mul_comm,
    Finset.abs_prod, ← hmap, Finset.prod_map]
  exact congrArg (vandermonde (z ∘ i.succAbove) * ·) (Finset.prod_congr rfl fun j _ => abs_sub_comm _ _)

private theorem tendsto_coalescingStarts_delete {m : ℕ} (x : ℝ) (i : Fin (m+1)) :
    Tendsto (fun z : Fin (m+1) → ℝ => z ∘ i.succAbove) (coalescingStarts (m+1) x)
      (coalescingStarts m x) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_pi_nhds.mpr fun j => tendsto_coalescingStarts_apply x (i.succAbove j),
    (eventually_coalescingStarts_strictMono x).mono fun _ hz => hz.comp (Fin.strictMono_succAbove i)⟩

private theorem eventually_abs_evaluationCofactor_le {m : ℕ} {x : ℝ}
    {h : Fin (m+1) → ℝ → ℝ} (hh : ∀ j, ContDiffAt ℝ m (h j) x) :
    ∃ A > 0, ∀ᶠ z in coalescingStarts (m+1) x, ∀ i j : Fin (m+1),
      |evaluationDeterminant (h ∘ j.succAbove) (z ∘ i.succAbove)| ≤
        A * vandermonde (z ∘ i.succAbove) := by
  let L (j : Fin (m+1)) := derivativeDeterminant (h ∘ j.succAbove) x / coalescenceFactorials m
  let A := 1 + ∑ j, |L j|
  refine ⟨A, by positivity, ?_⟩
  have hLim (i j : Fin (m+1)) : Tendsto (fun z =>
      evaluationDeterminant (h ∘ j.succAbove) (z ∘ i.succAbove) / vandermonde (z ∘ i.succAbove))
      (coalescingStarts (m+1) x) (𝓝 (L j)) :=
    (tendsto_evaluationDeterminant_div_vandermonde (fun k => (hh (j.succAbove k)).of_le
      (by exact_mod_cast Nat.sub_le m 1))).comp (tendsto_coalescingStarts_delete x i)
  have hNear (i j : Fin (m+1)) : ∀ᶠ z in coalescingStarts (m+1) x,
      |evaluationDeterminant (h ∘ j.succAbove) (z ∘ i.succAbove) / vandermonde (z ∘ i.succAbove)| < A := by
    have hA : |L j| < A := (Finset.single_le_sum (fun k _ => abs_nonneg (L k))
      (Finset.mem_univ j)).trans_lt (by dsimp [A]; linarith)
    exact (continuous_abs.continuousAt.tendsto.comp (hLim i j)).eventually (Iio_mem_nhds hA)
  filter_upwards [eventually_coalescingStarts_strictMono (n := m+1) x,
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hNear i)] with z hz hb i j
  have hΔ := vandermonde_pos (hz.comp (Fin.strictMono_succAbove i))
  have hp := hb i j
  rw [abs_div, abs_of_pos hΔ] at hp
  exact (div_lt_iff₀ hΔ).mp hp |>.le

private theorem eventually_abs_evaluationDeterminant_ge {m : ℕ} {x : ℝ}
    {h : Fin (m+1) → ℝ → ℝ} (hh : ∀ j, ContDiffAt ℝ m (h j) x)
    (hW : derivativeDeterminant h x ≠ 0) :
    ∃ A > 0, ∀ᶠ z in coalescingStarts (m+1) x, A * vandermonde z ≤ |evaluationDeterminant h z| := by
  let L := derivativeDeterminant h x / coalescenceFactorials (m+1)
  have hL : L ≠ 0 := div_ne_zero hW (coalescenceFactorials_pos _).ne'
  have hc : 0 < |L| / 2 := div_pos (abs_pos.mpr hL) (by norm_num)
  refine ⟨|L| / 2, hc, ?_⟩
  have hLim : Tendsto (fun z => evaluationDeterminant h z / vandermonde z)
      (coalescingStarts (m+1) x) (𝓝 L) :=
    tendsto_evaluationDeterminant_div_vandermonde (fun j => by simpa using hh j)
  have hNear := (continuous_abs.continuousAt.tendsto.comp hLim).eventually
    (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hL)))
  filter_upwards [eventually_coalescingStarts_strictMono (n := m+1) x, hNear] with z hz hg
  have hb : |L| / 2 < |evaluationDeterminant h z| / vandermonde z := by
    simpa only [Function.comp_apply, abs_div, abs_of_pos (vandermonde_pos hz)] using hg
  exact ((lt_div_iff₀ (vandermonde_pos hz)).mp hb).le

private theorem evaluationDeterminant_update_eq_sum {m : ℕ} (h : Fin (m+1) → ℝ → ℝ)
    (z : Fin (m+1) → ℝ) (i : Fin (m+1)) (t : ℝ) :
    evaluationDeterminant h (Function.update z i t) = ∑ j : Fin (m+1),
      h j t * ((-1 : ℝ) ^ (i.val + j.val) * evaluationDeterminant (h ∘ j.succAbove) (z ∘ i.succAbove)) := by
  rw [evaluationDeterminant, Matrix.det_succ_row _ i]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (Matrix.of (fun r c => h c (Function.update z i t r))).submatrix
      i.succAbove j.succAbove = Matrix.of (fun r c => h (j.succAbove c) (z (i.succAbove r))) := by
    ext r c
    simp
  rw [hsub, evaluationDeterminant]
  simp only [Matrix.of_apply, Function.update_self, Function.comp_apply]
  ring

/-- A nonvanishing confluent Wronskian controls each coordinate logarithmic
derivative by the sum of inverse gaps involving that coordinate. In rank
`m+2` the functions need only `m+1` derivatives near the common start. -/
theorem eventually_evaluationDeterminant_logDerivative_bound_of_contDiffOn {m : ℕ} {x : ℝ}
    {h : Fin (m+2) → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hh : ∀ j, ContDiffOn ℝ (m+1 : ℕ) (h j) U) (hW : derivativeDeterminant h x ≠ 0) :
    ∃ C > 0, ∀ᶠ z in coalescingStarts (m+2) x, evaluationDeterminant h z ≠ 0 ∧
      ∀ i, |deriv (fun t => evaluationDeterminant h (Function.update z i t)) (z i) /
        evaluationDeterminant h z| ≤ C * ∑ j ∈ Finset.univ.erase i, |z i - z j|⁻¹ := by
  obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.mp hU x hx
  let r := d / 2
  let J := Icc (x-r) (x+r)
  have hr : 0 < r := half_pos hd
  have hJI : J ⊆ U := by
    intro y hy
    apply hdU
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨hl, hu⟩ := hy
    dsimp [r] at hl hu
    exact ⟨by linarith, by linarith⟩
  have hJ : J ∈ 𝓝 x := Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr)
  have hNear : ∀ᶠ z in coalescingStarts (m+2) x, ∀ i, z i ∈ J :=
    Filter.eventually_all.mpr fun i => (tendsto_coalescingStarts_apply x i).eventually hJ
  have hRegJ (j : Fin (m+2)) : ContinuousOn (iteratedDeriv (m+1) (h j)) J := by
    intro t ht
    exact (continuousAt_iteratedDeriv_of_contDiffAt
      ((hh j).contDiffAt (hU.mem_nhds (hJI ht)))).continuousWithinAt
  have hBounds (j : Fin (m+2)) : ∃ B : ℝ, ∀ t ∈ J, |iteratedDeriv (m+1) (h j) t| ≤ B := by
    simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn (hRegJ j)
  choose B hB using hBounds
  have hAt (j) := (hh j).contDiffAt (hU.mem_nhds hx)
  obtain ⟨A, hA, hCofactor⟩ := eventually_abs_evaluationCofactor_le hAt
  obtain ⟨c, hc, hLower⟩ := eventually_abs_evaluationDeterminant_ge hAt hW
  let M := ∑ j, |B j| * A
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) hA.le
  let F : ℝ := ((m+1).factorial : ℕ)
  have hF : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let C := M / F / c
  have hC : 0 ≤ C := div_nonneg (div_nonneg hM hF.le) hc.le
  refine ⟨1 + C, by linarith, ?_⟩
  filter_upwards [eventually_coalescingStarts_strictMono (n := m+2) x, hNear, hCofactor, hLower]
    with z hz hNear hCof hLow
  let H := evaluationDeterminant h z
  have hH : 0 < |H| := (mul_pos hc (vandermonde_pos hz)).trans_le hLow
  refine ⟨abs_pos.mp hH, fun i => ?_⟩
  let Δ := vandermonde (z ∘ i.succAbove)
  let f (t : ℝ) := evaluationDeterminant h (Function.update z i t)
  have hf0 : f (z i) = H := by simp [f, H]
  let a (j : Fin (m+2)) := (-1 : ℝ) ^ (i.val + j.val) *
    evaluationDeterminant (h ∘ j.succAbove) (z ∘ i.succAbove)
  have hf : f = fun t => ∑ j, h j t * a j := funext (evaluationDeterminant_update_eq_sum h z i)
  have ha (j) : |a j| ≤ A * Δ := by
    simpa [a, abs_mul, abs_pow] using hCof i j
  have hfReg : ContDiffOn ℝ (m+1 : ℕ) f U := by
    rw [hf]
    exact ContDiffOn.sum fun j _ => (hh j).mul contDiffOn_const
  have hfDeriv (t) (ht : t ∈ J) : |iteratedDeriv (m+1) f t| ≤ M * Δ := by
    rw [hf, iteratedDeriv_fun_sum (fun j _ => ((hh j).contDiffAt (hU.mem_nhds (hJI ht))).mul contDiffAt_const)]
    simp_rw [iteratedDeriv_mul_const_field]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, M, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact mul_le_mul ((hB j t ht).trans (le_abs_self _)) (ha j) (abs_nonneg _)
      (abs_nonneg _)
  let k := i.succAbove 0
  have hki : k ≠ i := Fin.succAbove_ne i 0
  let e : Fin (m+2) ↪ ℝ := ⟨z, hz.injective⟩
  let all := Finset.univ.erase i
  let s := (Finset.univ.erase k).map e
  have hsc : s.card = m+1 := by simp [s, Finset.card_erase_of_mem]
  have hs : z i ∈ s := Finset.mem_map.mpr ⟨i, by simp [hki.symm], rfl⟩
  have hsJ : (↑s : Set ℝ) ⊆ J := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact hNear j
  have hErase : s.erase (z i) = (all.erase k).map e := by
    change ((Finset.univ.erase k).map e).erase (e i) = _
    rw [← Finset.map_erase]
    apply congrArg (Finset.map e)
    ext j
    simp [all, and_comm]
  have hzero (y : ℝ) (hy : y ∈ s.erase (z i)) : f y = 0 := by
    rw [hErase] at hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    apply Matrix.det_zero_of_row_eq hji.symm
    funext l
    simp [hji, e]
  have hfg : ContDiffOn ℝ s.card f U := by rw [hsc]; exact hfReg
  have hfD (t : ℝ) (ht : t ∈ J) : |iteratedDeriv s.card f t| ≤ M * Δ := by
    rw [hsc]
    exact hfDeriv t ht
  have hHermite := abs_deriv_le_sum_inv_gaps_add_remainder hU hs hsJ hJI hfg hzero hfD
  rw [hf0, hsc, hErase, Finset.sum_map, Finset.prod_map] at hHermite
  let gap (j : Fin (m+2)) := |z i - z j|
  let q := ∏ j ∈ all.erase k, gap j
  let invSum := ∑ j ∈ all, (gap j)⁻¹
  change |deriv f (z i)| ≤ |H| * (∑ j ∈ all.erase k, (gap j)⁻¹) + M * Δ / F * q at hHermite
  have hk : k ∈ all := by simp [all, hki]
  have hgap : 0 < gap k := abs_pos.mpr (sub_ne_zero.mpr (hz.injective.ne hki.symm))
  have hLow' : c * (Δ * (gap k * q)) ≤ |H| := by
    rw [vandermonde_delete_mul_abs_gaps hz i] at hLow
    change c * (Δ * ∏ j ∈ all, gap j) ≤ |H| at hLow
    rw [← Finset.mul_prod_erase all gap hk] at hLow
    exact hLow
  have hInv : (gap k)⁻¹ ≤ invSum :=
    Finset.single_le_sum (fun j _ => show 0 ≤ (gap j)⁻¹ from inv_nonneg.mpr (abs_nonneg _)) hk
  have hSum : (∑ j ∈ all.erase k, (gap j)⁻¹) ≤ invSum :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => inv_nonneg.mpr (abs_nonneg _)
  have hRemainder : M * Δ / F * q ≤ |H| * (C * (gap k)⁻¹) := by
    calc
      _ = (c * (Δ * (gap k * q))) * (C * (gap k)⁻¹) := by
        dsimp only [C]
        field_simp [hc.ne', hF.ne', hgap.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hLow' (mul_nonneg hC (inv_nonneg.mpr hgap.le))
  change |deriv f (z i) / H| ≤ (1+C) * invSum
  rw [abs_div, div_le_iff₀ hH]
  calc
    _ ≤ |H| * (∑ j ∈ all.erase k, (gap j)⁻¹) + M * Δ / F * q := hHermite
    _ ≤ |H| * invSum + |H| * (C * invSum) :=
      add_le_add (mul_le_mul_of_nonneg_left hSum hH.le)
        (hRemainder.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv hC) hH.le))
    _ = (1+C) * invSum * |H| := by ring

/-- The inverse-gap estimate on an explicit neighborhood of the common
start, using the same local differentiability hypothesis as the confluent
determinant limit. -/
theorem exists_evaluationDeterminant_logDerivative_bound {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} {h : Fin n → ℝ → ℝ} (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x)
    (hW : derivativeDeterminant h x ≠ 0) :
    ∃ C > 0, ∃ δ > 0, ∀ z : Fin n → ℝ, StrictMono z → (∀ i, dist (z i) x < δ) →
      evaluationDeterminant h z ≠ 0 ∧
      ∀ i, |deriv (fun t => evaluationDeterminant h (Function.update z i t)) (z i) /
        evaluationDeterminant h z| ≤ C * ∑ j ∈ Finset.univ.erase i, |z i - z j|⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  have hLocal (j : Fin (m+2)) : ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (m+1 : ℕ) (h j) U := by
    have hAt : ContDiffAt ℝ (m+1 : ℕ) (h j) x := by simpa using hh j
    obtain ⟨U, hOpen, hIn, hC⟩ := hAt.contDiffOn' le_rfl (by simp)
    simp only [insert_eq_of_mem (mem_univ x), univ_inter] at hC
    exact ⟨U, hOpen, hIn, hC⟩
  choose U hU hxU hCU using hLocal
  have hOn (j : Fin (m+2)) : ContDiffOn ℝ (m+1 : ℕ) (h j) (⋂ k, U k) :=
    (hCU j).mono (iInter_subset _ j)
  obtain ⟨C, hC, hNear⟩ := eventually_evaluationDeterminant_logDerivative_bound_of_contDiffOn
    (isOpen_iInter_of_finite hU) (mem_iInter.mpr hxU) hOn hW
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  exact ⟨C, hC, δ, hδ, fun z hz hzδ => hBall ⟨(dist_pi_lt_iff hδ).mpr hzδ, hz⟩⟩

end InterlacingDiffusions
