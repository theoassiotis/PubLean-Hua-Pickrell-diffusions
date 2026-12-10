module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-! Exponential control of the integrated spectral tail in §3.9.1 of
arXiv:1607.07182v3. The positive-time row coefficients and the test's
coefficients are square summable. -/

@[expose] public section
noncomputable section

open Filter
open scoped ENNReal Topology

namespace InterlacingDiffusions

/-- A gap above a single ground mode bounds the tail of a pairing of
two square-summable coefficient sequences. The row coefficients here
already include the decay at the reference time. -/
theorem norm_spectralPairing_tail_le_of_gap {ι : Type*}
    (u v : lp (fun _ : ι => ℝ) 2) (lam : ι → ℝ) (ground : ι) {gap : ℝ}
    (hGap : 0 ≤ gap) (hSep : ∀ i ≠ ground, lam ground + gap ≤ lam i)
    {t : ℝ} (ht : 0 ≤ t) :
    let term (i : ι) := Real.exp ((lam ground - lam i)*t) * u i * v i
    Summable term ∧
      ‖(∑' i, term i) - u ground * v ground‖ ≤
        Real.exp (-gap*t) * (‖u‖ * ‖v‖) := by
  classical
  intro term
  let tail (i : ι) := if i = ground then 0 else term i
  let bound := Real.exp (-gap*t)
  have hProd := lp.tsum_mul_le_mul_norm
    (by norm_num; exact Real.HolderConjugate.two_two) u v
  have hTermNorm (i : ι) :
      ‖term i‖ = Real.exp ((lam ground - lam i)*t) * (‖u i‖ * ‖v i‖) := by
    dsimp only [term]
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc]
  have hTailBound (i : ι) : ‖tail i‖ ≤ bound * (‖u i‖ * ‖v i‖) := by
    by_cases hi : i = ground
    · rw [show tail i = 0 by simp [tail,hi], norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (by positivity)
    · rw [show tail i = term i by simp [tail,hi], hTermNorm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith [hSep i hi]) ht
  have hTailNorm : Summable (fun i => ‖tail i‖) :=
    (hProd.1.mul_left bound).of_nonneg_of_le (fun _ => norm_nonneg _) hTailBound
  have hSum : Summable term := hProd.1.of_norm_bounded fun i => by
    rw [hTermNorm]
    have hi : lam ground ≤ lam i := by
      by_cases h : i = ground
      · simp [h]
      · linarith [hSep i h]
    have hExp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) ht)
    exact mul_le_of_le_one_left (by positivity) hExp
  have hGround : term ground = u ground * v ground := by simp [term]
  refine ⟨hSum,?_⟩
  rw [hSum.tsum_eq_add_tsum_ite ground,hGround,add_sub_cancel_left]
  change ‖∑' i, tail i‖ ≤ _
  calc
    _ ≤ ∑' i, ‖tail i‖ := norm_tsum_le_tsum_norm hTailNorm
    _ ≤ ∑' i, bound * (‖u i‖ * ‖v i‖) :=
      Summable.tsum_le_tsum hTailBound hTailNorm (hProd.1.mul_left bound)
    _ = bound * ∑' i, ‖u i‖ * ‖v i‖ := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hProd.2 (Real.exp_pos _).le

private theorem norm_lp_real_two_eq_sqrt {ι : Type*} (f : lp (fun _ : ι => ℝ) 2) :
    ‖f‖ = Real.sqrt (∑' i, (f i)^2) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,
    Real.sqrt_eq_rpow]

/-- An integrated spectral series admits a bound with the square sums
at one fixed time. The rate is the gap above its first mode. -/
theorem norm_exp_mul_sub_ground_le_of_spectral_hasSum {ι : Type*}
    (lam : ι → ℝ) (ground : ι) {gap : ℝ} (hGap : 0 ≤ gap)
    (hSep : ∀ i ≠ ground, lam ground + gap ≤ lam i) (a b : ι → ℝ)
    {s t value : ℝ} (hst : s ≤ t)
    (ha : Summable (fun i => (Real.exp (-lam i*s)*a i)^2))
    (hb : Summable (fun i => (b i)^2))
    (hSum : HasSum (fun i => Real.exp (-lam i*t)*a i*b i) value) :
    ‖Real.exp (lam ground*t)*value - a ground*b ground‖ ≤
      Real.exp (lam ground*s) * Real.exp (-gap*(t-s)) *
        (Real.sqrt (∑' i, (Real.exp (-lam i*s)*a i)^2) * Real.sqrt (∑' i, (b i)^2)) := by
  let u : lp (fun _ : ι => ℝ) 2 := ⟨fun i => Real.exp (-lam i*s)*a i, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using ha)⟩
  let v : lp (fun _ : ι => ℝ) 2 := ⟨b, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hb)⟩
  let term (i : ι) := Real.exp ((lam ground - lam i)*(t-s)) * u i * v i
  obtain ⟨hTerm,hBound⟩ := norm_spectralPairing_tail_le_of_gap u v lam ground hGap hSep (sub_nonneg.mpr hst)
  have hWeight (i : ι) :
      Real.exp (lam ground*s) * Real.exp ((lam ground-lam i)*(t-s)) * Real.exp (-lam i*s) =
        Real.exp (lam ground*t) * Real.exp (-lam i*t) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hValue : Real.exp (lam ground*s) * (∑' i, term i) = Real.exp (lam ground*t)*value := by
    apply HasSum.unique ?_ (hSum.mul_left _)
    refine (hTerm.hasSum.mul_left (Real.exp (lam ground*s))).congr_fun ?_
    intro i
    symm
    change Real.exp (lam ground*s) *
      (Real.exp ((lam ground-lam i)*(t-s)) * (Real.exp (-lam i*s)*a i) * b i) = _
    calc
      _ = (Real.exp (lam ground*s) * Real.exp ((lam ground-lam i)*(t-s)) *
          Real.exp (-lam i*s)) * (a i*b i) := by ring
      _ = _ := by rw [hWeight]; ring
  have hGround : Real.exp (lam ground*s) * (u ground*v ground) = a ground*b ground := by
    change Real.exp (lam ground*s) * (Real.exp (-lam ground*s)*a ground*b ground) = _
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,← add_mul,add_neg_cancel,zero_mul,Real.exp_zero,one_mul]
  rw [← hValue,← hGround,← mul_sub,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (lam ground*s) * (Real.exp (-gap*(t-s)) * (‖u‖*‖v‖)) :=
      mul_le_mul_of_nonneg_left hBound (Real.exp_pos _).le
    _ = _ := by rw [norm_lp_real_two_eq_sqrt,norm_lp_real_two_eq_sqrt,mul_assoc]

/-- The leading spectral coefficient gives the normalized large-time
limit of an integrated series with square-summable data at positive time. -/
theorem tendsto_exp_mul_of_spectral_hasSum {ι : Type*}
    (lam : ι → ℝ) (ground : ι) {gap : ℝ} (hGap : 0 < gap)
    (hSep : ∀ i ≠ ground, lam ground + gap ≤ lam i) (a b : ι → ℝ)
    {s : ℝ}
    (ha : Summable (fun i => (Real.exp (-lam i*s)*a i)^2))
    (hb : Summable (fun i => (b i)^2))
    (f : ℝ → ℝ) (hSum : ∀ t ≥ s, HasSum (fun i => Real.exp (-lam i*t)*a i*b i) (f t)) :
    Tendsto (fun t => Real.exp (lam ground*t)*f t) atTop (𝓝 (a ground*b ground)) := by
  have hTime : Tendsto (fun t : ℝ => t-s) atTop atTop :=
    tendsto_atTop_add_const_right _ (-s) tendsto_id
  have hDecay : Tendsto (fun t : ℝ => Real.exp (-gap*(t-s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hTime.const_mul_atTop_of_neg (neg_lt_zero.mpr hGap))
  let C := Real.sqrt (∑' i, (Real.exp (-lam i*s)*a i)^2) * Real.sqrt (∑' i, (b i)^2)
  have hBound : Tendsto (fun t => Real.exp (lam ground*s) * Real.exp (-gap*(t-s)) * C)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((hDecay.const_mul (Real.exp (lam ground*s))).mul_const C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hBound
  filter_upwards [eventually_ge_atTop s] with t ht
  exact norm_exp_mul_sub_ground_le_of_spectral_hasSum lam ground hGap.le hSep a b ht ha hb (hSum t ht)

/-- One bound on the reference-time diagonal square sums gives uniform
large-time convergence on the corresponding set of starts. -/
theorem tendstoUniformlyOn_exp_mul_of_spectral_hasSum {ι X : Type*}
    (lam : ι → ℝ) (ground : ι) {gap : ℝ} (hGap : 0 < gap)
    (hSep : ∀ i ≠ ground, lam ground + gap ≤ lam i) (a : ι → X → ℝ) (b : ι → ℝ)
    {s C : ℝ} {K : Set X}
    (ha : ∀ x ∈ K, Summable (fun i => (Real.exp (-lam i*s)*a i x)^2))
    (hC : ∀ x ∈ K, (∑' i, (Real.exp (-lam i*s)*a i x)^2) ≤ C)
    (hb : Summable (fun i => (b i)^2))
    (f : ℝ → X → ℝ)
    (hSum : ∀ t ≥ s, ∀ x ∈ K, HasSum (fun i => Real.exp (-lam i*t)*a i x*b i) (f t x)) :
    TendstoUniformlyOn (fun t x => Real.exp (lam ground*t)*f t x)
      (fun x => a ground x*b ground) atTop K := by
  let B := Real.sqrt (∑' i, (b i)^2)
  let bound (t : ℝ) := Real.exp (lam ground*s) * Real.exp (-gap*(t-s)) * (Real.sqrt C * B)
  have hTime : Tendsto (fun t : ℝ => t-s) atTop atTop :=
    tendsto_atTop_add_const_right _ (-s) tendsto_id
  have hDecay : Tendsto (fun t : ℝ => Real.exp (-gap*(t-s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hTime.const_mul_atTop_of_neg (neg_lt_zero.mpr hGap))
  have hBound : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound,mul_zero,zero_mul] using
      ((hDecay.const_mul (Real.exp (lam ground*s))).mul_const (Real.sqrt C * B))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop s,hBound.eventually (eventually_lt_nhds hε)]
    with t ht hSmall x hx
  rw [Real.dist_eq,abs_sub_comm,← Real.norm_eq_abs]
  refine ((norm_exp_mul_sub_ground_le_of_spectral_hasSum lam ground hGap.le hSep
    (fun i => a i x) b ht (ha x hx) hb (hSum t ht x hx)).trans ?_).trans_lt hSmall
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hC x hx)) (Real.sqrt_nonneg _)

end InterlacingDiffusions
