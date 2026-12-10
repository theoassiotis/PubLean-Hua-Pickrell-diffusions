module

public import InterlacingDiffusions.Analysis.PositiveECTSystem
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive

/-! The positive dual determinant (42) and the actual finite-positive
link normalizer in Proposition 3.39, arXiv:1607.07182v3. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set MeasureTheory Matrix
open scoped BigOperators ContDiff ENNReal

namespace InterlacingDiffusions.Analysis

private theorem spectralDeterminant_mul_at_positions {n : ℕ}
    (w : ℝ → ℝ) (f : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    spectralDeterminant (fun j y => w y * f j y) x =
      (∏ i, w (x i)) * spectralDeterminant f x :=
  Matrix.det_mul_row (fun i => w (x i)) (Matrix.of (fun i j => f i (x j)))

private theorem scalarScaleFlux_det_eq {a b : ℝ → ℝ} {c k : ℝ} {n : ℕ}
    (f : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    spectralDeterminant (fun j => scalarScaleFlux a b c k (f j)) x =
      (∏ i, (scalarScaleDensity a b c k (x i))⁻¹) *
        spectralDeterminant (fun j => deriv (f j)) x := by
  rw [show (fun j => scalarScaleFlux a b c k (f j)) =
      (fun j y => (scalarScaleDensity a b c k y)⁻¹ * deriv (f j) y) by
    funext j y
    rw [scalarScaleFlux,div_eq_mul_inv,mul_comm]]
  exact spectralDeterminant_mul_at_positions (fun y => (scalarScaleDensity a b c k y)⁻¹)
    (fun j => deriv (f j)) x

/-- The normalized-scale derivative determinant in source (42) is
strictly positive for ordered interior configurations. -/
theorem PositiveECTOn.spectralScaleFlux_det_pos {n : ℕ} {I : Set ℝ}
    {a b : ℝ → ℝ} {c k : ℝ} (R : ScalarDiffusionRegularOn a b I) (hk : 0 < k)
    {φ : Fin (n+1) → ℝ → ℝ} (hφ : ∀ j, ContDiffOn ℝ n (φ j) I)
    (h : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    {x : Fin n → ℝ} (hx : ∀ j, x j∈I) (hmono : StrictMono x) :
    0 < spectralDeterminant (fun j : Fin n => scalarScaleFlux a b c k (φ j.succ)) x := by
  have hDiff : ∀ j : Fin n, ContDiffOn ℝ (n-1 : ℕ) (deriv (φ j.succ)) I := by
    cases n with
    | zero => intro j; exact Fin.elim0 j
    | succ n =>
      intro j
      have hj : ContDiffOn ℝ ((n : ℕ∞ω)+1) (φ j.succ) I := by simpa using hφ j.succ
      exact ((contDiffOn_succ_iff_deriv_of_isOpen R.isOpen).mp hj).2.2
  rw [scalarScaleFlux_det_eq]
  exact mul_pos (Finset.prod_pos fun i _ => inv_pos.mpr (scalarScaleDensity_pos a b c hk (x i)))
    ((h.deriv_of_constant_first R.isOpen hd hFirst).spectralDeterminant_pos
      R.isOpen R.ordConnected hDiff hx hmono)

private theorem det_const_first_at_positions {n : ℕ} (d : ℝ)
    (f : Fin n → ℝ → ℝ) (x : Fin (n+1) → ℝ) :
    spectralDeterminant (Fin.cons (fun _ => d) f) x =
      d * (Matrix.of (fun i j : Fin n => f j (x i.succ) - f j (x i.castSucc))).det := by
  rw [spectralDeterminant,← Matrix.det_transpose]
  have hm : (Matrix.of (fun i j => Fin.cons (α := fun _ => ℝ → ℝ) (fun _ => d) f i (x j)))ᵀ =
      Matrix.of (fun i j => Fin.cons d (fun l => f l (x i)) j) := by
    ext i j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [hm,← det_firstColumn_one_consecutive f x]
  let w : Fin (n+1) → ℝ := Fin.cons d (fun _ => 1)
  have he : (Matrix.of (fun i j => Fin.cons d (fun l => f l (x i)) j)) =
      Matrix.of (fun i j => w j * (Matrix.of (fun i => Fin.cons 1 (fun j => f j (x i)))) i j) := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [w]
  rw [he,Matrix.det_mul_row,Fin.prod_univ_succ]
  simp [w]

private theorem scale_weight_spectralScaleFlux_det_eq {a b : ℝ → ℝ}
    {c k : ℝ} (hk : 0 < k) {n : ℕ} (f : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    (∏ i, scalarScaleDensity a b c k (x i)) *
      spectralDeterminant (fun j => scalarScaleFlux a b c k (f j)) x =
        spectralDeterminant (fun j => deriv (f j)) x := by
  rw [scalarScaleFlux_det_eq,← mul_assoc,← Finset.prod_mul_distrib]
  simp [mul_inv_cancel₀ (scalarScaleDensity_pos a b c hk _).ne']

/-- Integrating the speed-weighted scale-derivative determinant yields
exactly the primal determinant divided by its constant first eigenfunction. -/
theorem spectralScaleFlux_fibre_integral {n : ℕ} {I : Set ℝ}
    {a b : ℝ → ℝ} {c k : ℝ} (R : ScalarDiffusionRegularOn a b I) (hk : 0 < k)
    {φ : Fin (n+1) → ℝ → ℝ} (hφ : ∀ j : Fin n, ContDiffOn ℝ 1 (φ j.succ) I)
    {d : ℝ} (hd : d ≠ 0) (hFirst : EqOn (φ 0) (fun _ => d) I)
    {x : Fin (n+1) → ℝ} (hx : ∀ j, x j∈I) (hmono : Monotone x) :
    (∫ y in fibre x, (∏ i, scalarScaleDensity a b c k (y i)) *
      spectralDeterminant (fun j : Fin n => scalarScaleFlux a b c k (φ j.succ)) y) =
        spectralDeterminant φ x / d := by
  let g (j : Fin n) := deriv (φ j.succ)
  have hg (j : Fin n) : ContinuousOn (g j) I :=
    (hφ j).continuousOn_deriv_of_isOpen R.isOpen le_rfl
  have he : spectralDeterminant φ x = spectralDeterminant (Fin.cons (fun _ => d)
      (fun j : Fin n => φ j.succ)) x := by
    unfold spectralDeterminant
    congr 1
    ext i j
    refine Fin.cases ?_ (fun j => rfl) i
    exact hFirst (hx j)
  rw [he,det_const_first_at_positions, mul_div_cancel_left₀ _ hd]
  simp_rw [scale_weight_spectralScaleFlux_det_eq hk]
  have hEval (i j : Fin n) : φ j.succ (x i.succ) - φ j.succ (x i.castSucc) =
      ∫ y in Icc (lower x i) (upper x i), g j y := by
    have hd (y : ℝ) (hy : y∈I) : HasDerivAt (φ j.succ) (g j y) y :=
      (((hφ j).contDiffAt (R.isOpen.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hy := hmono (Fin.castSucc_le_succ i)
    have hsub := R.ordConnected.uIcc_subset (hx i.castSucc) (hx i.succ)
    change _ = ∫ y in Icc (x i.castSucc) (x i.succ), g j y
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy' => hd y (hsub hy'))
      (((hg j).mono hsub).intervalIntegrable)).symm
  simp_rw [hEval]
  conv_lhs =>
    arg 2
    intro y
    rw [spectralDeterminant,← Matrix.det_transpose]
    change (Matrix.of (fun i j => g j (y i))).det
  simpa only [one_mul,Finset.prod_const_one] using
    integral_weightedDet_fibre_eq_det R.ordConnected (fun _ => 1) g continuousOn_const hg x hx

/-- The actual nonnegative link normalizer from (24) is the stated
positive multiple of the primal spectral determinant. -/
theorem weightedNormalizer_spectralScaleFlux_eq {n : ℕ} {I : Set ℝ}
    {a b : ℝ → ℝ} {c k : ℝ} (R : ScalarDiffusionRegularOn a b I) (hk : 0 < k)
    {φ : Fin (n+1) → ℝ → ℝ} (hφ : ∀ j, ContDiffOn ℝ n (φ j) I)
    (h : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    {x : Fin (n+1) → ℝ} (hx : ∀ j, x j∈I) (hmono : StrictMono x) :
    weightedNormalizer (fun y => ENNReal.ofReal (scalarScaleDensity a b c k y))
      (fun y => ENNReal.ofReal (spectralDeterminant
        (fun j : Fin n => scalarScaleFlux a b c k (φ j.succ)) y)) x =
          ENNReal.ofReal (spectralDeterminant φ x / d) := by
  let μ := volume.restrict (fibre x)
  let J (y : Fin n → ℝ) := spectralDeterminant
    (fun j : Fin n => scalarScaleFlux a b c k (φ j.succ)) y
  let W (y : Fin n → ℝ) := ∏ i, scalarScaleDensity a b c k (y i)
  have h1 (j : Fin n) : ContDiffOn ℝ 1 (φ j.succ) I := by
    have hle : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    exact (hφ j.succ).of_le hle
  have hInt : Integrable (fun y => W y * J y) μ := by
    simp_rw [W,J,scale_weight_spectralScaleFlux_det_eq hk]
    exact integrableOn_spectralDeterminant_fibre R.ordConnected _
      (fun j => (h1 j).continuousOn_deriv_of_isOpen R.isOpen le_rfl) x hx
  have hJ : ∀ᵐ y ∂μ, 0 ≤ J y := by
    filter_upwards [ae_mem_strictFibre_restrict_volume x] with y hy
    have hfy := strictFibre_subset_fibre x hy
    exact (h.spectralScaleFlux_det_pos R hk hφ hd hFirst
      (fun j => R.ordConnected.out (hx j.castSucc) (hx j.succ) ⟨hfy.1 j,hfy.2 j⟩)
      (strictMono_of_mem_strictFibre hmono.monotone hy)).le
  have hw (y : Fin n → ℝ) : 0 ≤ W y := Finset.prod_nonneg fun j _ =>
    (scalarScaleDensity_pos a b c hk (y j)).le
  have hIntEq := spectralScaleFlux_fibre_integral (c := c) R hk h1 hd.ne' hFirst hx hmono.monotone
  change ∫⁻ y, (∏ i, ENNReal.ofReal (scalarScaleDensity a b c k (y i))) * ENNReal.ofReal (J y) ∂μ = _
  rw [← hIntEq,ofReal_integral_eq_lintegral_ofReal hInt (hJ.mono fun y hy => mul_nonneg (hw y) hy)]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_mul (hw y),show ENNReal.ofReal (W y) = _ from
    ENNReal.ofReal_prod_of_nonneg (fun j _ => (scalarScaleDensity_pos a b c hk (y j)).le)]

/-- The finite-positive h-transform premise holds for the
actual spectral link on every strict interior configuration. -/
theorem weightedNormalizer_spectralScaleFlux_finite_positive {n : ℕ} {I : Set ℝ}
    {a b : ℝ → ℝ} {c k : ℝ} (R : ScalarDiffusionRegularOn a b I) (hk : 0 < k)
    {φ : Fin (n+1) → ℝ → ℝ} (hφ : ∀ j, ContDiffOn ℝ n (φ j) I)
    (h : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I) :
    FinitePositiveNormalizer (weightedNormalizer (fun y => ENNReal.ofReal (scalarScaleDensity a b c k y))
      (fun y => ENNReal.ofReal (spectralDeterminant
        (fun j : Fin n => scalarScaleFlux a b c k (φ j.succ)) y)))
      {x | StrictMono x ∧ ∀ j, x j∈I} := by
  intro x hx
  rw [weightedNormalizer_spectralScaleFlux_eq R hk hφ h hd hFirst hx.2 hx.1]
  exact ⟨ENNReal.ofReal_pos.mpr (div_pos
    (h.spectralDeterminant_pos R.isOpen R.ordConnected hφ hx.2 hx.1) hd),ENNReal.ofReal_lt_top⟩

end InterlacingDiffusions.Analysis
