module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerContinuousComparison
public import LaguerreEvolution.Internal.VectorTaylorMeshPath

/-! A bounded additive Euler drift contributes vanishing quadratic
variation on the actual uniform Brownian mesh. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The actual quadratic sum of the sampled Euler states. -/
def uniformEulerQuadraticSum (β : ℝ → ℝ) (x : ℝ) (W : ℝ≥0 → ℝ)
    (T : ℝ≥0) (n : ℕ) : ℝ :=
  let q := uniformEulerState β x W T n
  ∑ i : Fin (n+1), (q i.succ - q i.castSucc)^2

private theorem uniformEuler_stepWidth (T : ℝ≥0) (n : ℕ) (i : Fin (n+1)) :
    (uniformEulerTimes T n i.succ : ℝ) - (uniformEulerTimes T n i.castSucc : ℝ) =
      (T : ℝ) / (n+1) := by
  simp only [uniformEulerTimes,Fin.val_succ,Fin.val_castSucc,uniformItoTime_next,add_sub_cancel_left]

private theorem tendsto_uniformEuler_stepWidth (T : ℝ≥0) :
    Tendsto (fun n : ℕ => (T : ℝ) / (n+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

/-- The actual drifted skeleton and the continuous driver have the same
quadratic variation limit, pathwise along every subsequence on which the
driver quadratic sums converge. -/
theorem tendsto_uniformEulerQuadraticSum_sub_driver {Ω : Type*} {β : ℝ → ℝ} {M : ℝ≥0}
    (hM : ∀ x, |β x| ≤ (M : ℝ)) (x : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ω : Ω) (hB : Continuous (fun t => B t ω)) :
    Tendsto (fun n => uniformEulerQuadraticSum β x (fun t => B t ω) T n -
      brownianQuadraticSum B (uniformItoTime T n) (n+1) ω) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (4 * ((M : ℝ) * (T : ℝ) + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hWidth : ∀ᶠ n : ℕ in atTop, (T : ℝ) / (n+1) < η / ((M : ℝ)+1) :=
    (tendsto_uniformEuler_stepWidth T).eventually (Iio_mem_nhds (by positivity))
  filter_upwards [uniform_vector_path_increments_small B T ω hB η hη,hWidth] with n hω hn
  let d := (T : ℝ) / (n+1)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have ht : ∑ _ : Fin (n+1), d = (T : ℝ) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,d]
    have hden : ((n : ℝ)+1) ≠ 0 := by positivity
    field_simp
  let q := uniformEulerState β x (fun t => B t ω) T n
  let ΔB (i : Fin (n+1)) := B (uniformEulerTimes T n i.succ) ω - B (uniformEulerTimes T n i.castSucc) ω
  let ΔA (i : Fin (n+1)) := d * β (q i.castSucc)
  have hΔ (i : Fin (n+1)) : q i.succ - q i.castSucc = ΔB i + ΔA i := by
    have h := uniformEulerState_step β x (fun t => B t ω) T n i
    simpa only [uniformEuler_stepWidth,q,ΔB,ΔA,d] using h
  have hBsmall (i : Fin (n+1)) : |ΔB i| ≤ η := by
    have h := hω i.val i.isLt
    rw [Real.dist_eq,abs_sub_comm] at h
    exact h.le
  have hAsmall (i : Fin (n+1)) : |ΔA i| ≤ (M : ℝ) * d := by
    dsimp only [ΔA]
    rw [abs_mul,abs_of_nonneg hd,mul_comm d]
    exact mul_le_mul_of_nonneg_right (hM _) hd
  have hMd : (M : ℝ) * d ≤ η := by
    change d < η / ((M : ℝ)+1) at hn
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)+1)).mp hn
    nlinarith only [h,hd]
  have hQ : brownianQuadraticSum B (uniformItoTime T n) (n+1) ω = ∑ i : Fin (n+1), (ΔB i)^2 := by
    rw [brownianQuadraticSum,← Fin.sum_univ_eq_sum_range]
    rfl
  rw [Real.dist_eq,sub_zero,hQ,uniformEulerQuadraticSum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin (n+1), |(q i.succ-q i.castSucc)^2-(ΔB i)^2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (n+1), 3*η*((M : ℝ)*d) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hΔ,show (ΔB i+ΔA i)^2-(ΔB i)^2 = (ΔB i+ΔB i+ΔA i)*ΔA i by ring,abs_mul]
      refine mul_le_mul ?_ (hAsmall i) (abs_nonneg _) (by positivity)
      have h := (abs_add_le (ΔB i+ΔB i) (ΔA i)).trans
        (add_le_add (abs_add_le (ΔB i) (ΔB i)) le_rfl)
      linarith only [h,hBsmall i,(hAsmall i).trans hMd]
    _ = 3*η*((M : ℝ)*(T : ℝ)) := by simp only [mul_assoc,← Finset.mul_sum,ht]
    _ < ε := by
      let A := (M : ℝ)*(T : ℝ)
      have hA : 0 ≤ A := by positivity
      have hden : 0 < 4 * (A+1) := by positivity
      have h := mul_lt_mul_of_pos_right (show 3*A < 4*(A+1) by linarith) hε
      change 3*(ε/(4*(A+1)))*A < ε
      rw [show 3*(ε/(4*(A+1)))*A = (3*A*ε)/(4*(A+1)) by ring,div_lt_iff₀ hden]
      simpa only [mul_comm ε] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
