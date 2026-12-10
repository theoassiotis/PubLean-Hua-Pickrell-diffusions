module

public import InterlacingDiffusions.Analysis.WeightedEigenfunctionRecursion
public import InterlacingDiffusions.Analysis.SpectralGroundState

/-! The complete Wronskian criterion in §3.9.2 of arXiv:1607.07182v3.
The ordered determinant follows by integrating the lower-order system of
normalized derivatives over the literal interlacing fibre. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set MeasureTheory Matrix
open scoped BigOperators ContDiff

namespace InterlacingDiffusions.Analysis

/-- All initial Wronskians have positive sign on the interval. -/
def PositiveECTOn {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ k (hk : k ≤ n), ∀ x ∈ I,
    0 < (derivativeMatrix (fun j : Fin k => f (Fin.castLE hk j)) x).det

private theorem det_derivativeMatrix_congr {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {f g : Fin n → ℝ → ℝ} (he : ∀ j, EqOn (f j) (g j) I) {x : ℝ} (hx : x ∈ I) :
    (derivativeMatrix f x).det = (derivativeMatrix g x).det := by
  congr 1
  ext i j
  exact (he j).iteratedDeriv_of_isOpen hI i.val hx

/-- A constant first column peels off one derivative from each remaining
function and contributes only its own constant value. -/
theorem det_derivativeMatrix_const_cons {n : ℕ} (c : ℝ) (f : Fin n → ℝ → ℝ) (x : ℝ) :
    (derivativeMatrix (Fin.cons (fun _ => c) f) x).det =
      c * (derivativeMatrix (fun j => deriv (f j)) x).det := by
  let A := derivativeMatrix (Fin.cons (fun _ => c) f) x
  have hcol (i : Fin n) : A i.succ 0 = 0 := by
    simp [A,derivativeMatrix,iteratedDeriv_const]
  have hminor : A.submatrix Fin.succ Fin.succ = derivativeMatrix (fun j => deriv (f j)) x := by
    ext i j
    change iteratedDeriv (i.val+1) (f j) x = iteratedDeriv i.val (deriv (f j)) x
    rw [iteratedDeriv_succ']
  change A.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hcol,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,
    one_mul,Fin.succAbove_zero,hminor]
  simp [A,derivativeMatrix]

/-- The first entry of a positive ECT system is strictly positive. -/
theorem PositiveECTOn.first_pos {n : ℕ} {I : Set ℝ} {f : Fin (n+1) → ℝ → ℝ}
    (h : PositiveECTOn f I) {x : ℝ} (hx : x∈I) : 0 < f 0 x := by
  simpa [derivativeMatrix,Matrix.det_fin_one] using h 1 (by omega) x hx

/-- Dividing by the first function and differentiating the remaining
ones preserves positivity of all prefix Wronskians. -/
theorem PositiveECTOn.normalized_deriv {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {f : Fin (n+1) → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ n (f j) I)
    (h : PositiveECTOn f I) :
    PositiveECTOn (fun j : Fin n => deriv (fun y => f j.succ y / f 0 y)) I := by
  intro k hk x hx
  let F (j : Fin k) (y : ℝ) := f (Fin.castLE hk j).succ y / f 0 y
  let G : Fin (k+1) → ℝ → ℝ := Fin.cons (fun _ => 1) F
  have h0 (y : ℝ) (hy : y∈I) := (h.first_pos hy).ne'
  have hFk : ∀ j, ContDiffOn ℝ n (F j) I := fun j =>
    (hf (Fin.castLE hk j).succ).div (hf 0) h0
  have hG (j : Fin (k+1)) : ContDiffOn ℝ n (G j) I :=
    Fin.cases (by simpa [G] using (contDiffOn_const : ContDiffOn ℝ n (fun _ : ℝ => (1:ℝ)) I))
      (fun j => by simpa [G] using hFk j) j
  have hEq : ∀ j : Fin (k+1), EqOn
      (fun y => f 0 y * G j y) (f (Fin.castLE (Nat.succ_le_succ hk) j)) I := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · intro y hy
      simp [G]
    · intro y hy
      have hi : Fin.castLE (Nat.succ_le_succ hk) i.succ = (Fin.castLE hk i).succ := rfl
      simp only [G,Fin.cons_succ,F,hi]
      field_simp [h0 y hy]
  have hcast : ((k+1-1 : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast (show k+1-1 ≤ n by omega)
  have hW := h (k+1) (Nat.succ_le_succ hk) x hx
  rw [← det_derivativeMatrix_congr hI hEq hx,
    det_derivativeMatrix_mul _ _ x
      (((hf 0).contDiffAt (hI.mem_nhds hx)).of_le hcast)
      (fun j => ((hG j).contDiffAt (hI.mem_nhds hx)).of_le hcast),
    show G = Fin.cons (fun _ => 1) F from rfl,
    det_derivativeMatrix_const_cons,one_mul] at hW
  exact pos_of_mul_pos_right hW (pow_nonneg (h.first_pos hx).le _)

/-- If the first eigenfunction is a positive constant, peeling it off
gives the positive ECT system of the remaining derivatives. -/
theorem PositiveECTOn.deriv_of_constant_first {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {f : Fin (n+1) → ℝ → ℝ} (h : PositiveECTOn f I)
    {d : ℝ} (hd : 0 < d) (hFirst : EqOn (f 0) (fun _ => d) I) :
    PositiveECTOn (fun j : Fin n => deriv (f j.succ)) I := by
  intro k hk x hx
  let G : Fin (k+1) → ℝ → ℝ := Fin.cons (fun _ => d) (fun j => f (Fin.castLE hk j).succ)
  have he : ∀ j : Fin (k+1), EqOn (f (Fin.castLE (Nat.succ_le_succ hk) j)) (G j) I := by
    intro j
    exact Fin.cases hFirst (fun _ => fun _ _ => rfl) j
  have hW := h (k+1) (Nat.succ_le_succ hk) x hx
  rw [det_derivativeMatrix_congr hI he hx,show G=Fin.cons (fun _ => d)
    (fun j => f (Fin.castLE hk j).succ) from rfl, det_derivativeMatrix_const_cons] at hW
  exact pos_of_mul_pos_right hW hd.le

/-- Continuous evaluation determinants are integrable over every compact
interlacing fibre inside the state interval. -/
theorem integrableOn_spectralDeterminant_fibre {n : ℕ} {I : Set ℝ}
    (hIc : OrdConnected I) (f : Fin n → ℝ → ℝ) (hf : ∀ j, ContinuousOn (f j) I)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i∈I) :
    IntegrableOn (spectralDeterminant f) (fibre x) volume := by
  have he (y : Fin n → ℝ) : spectralDeterminant f y =
      (Matrix.of (fun i j => f j (y i))).det := by
    rw [spectralDeterminant,← Matrix.det_transpose]
    rfl
  rw [show spectralDeterminant f = (fun y => (Matrix.of (fun i j => f j (y i))).det) from
    funext he]
  rw [IntegrableOn,fibre,← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  exact integrable_det_rows_pi (fun i : Fin n => volume.restrict (Icc (lower x i) (upper x i)))
    (fun _ j => f j) (fun i j =>
      ((hf j).mono (hIc.out (hx i.castSucc) (hx i.succ))).integrableOn_compact isCompact_Icc)

/-- The positive ECT hypothesis gives a strictly positive evaluation
determinant on the strictly ordered chamber. -/
theorem PositiveECTOn.spectralDeterminant_pos {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I)
    {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ (n-1 : ℕ) (f j) I)
    (h : PositiveECTOn f I) {x : Fin n → ℝ} (hx : ∀ j, x j∈I) (hmono : StrictMono x) :
    0 < spectralDeterminant f x := by
  induction n with
  | zero => simp [spectralDeterminant]
  | succ n ih =>
    let F (j : Fin n) (y : ℝ) := f j.succ y / f 0 y
    let g (j : Fin n) := deriv (F j)
    have h0 (y : ℝ) (hy : y∈I) := (h.first_pos hy).ne'
    have hf' : ∀ j, ContDiffOn ℝ n (f j) I := by simpa using hf
    have hF : ∀ j, ContDiffOn ℝ n (F j) I := fun j => (hf' j.succ).div (hf' 0) h0
    have hg : ∀ j, ContDiffOn ℝ (n-1 : ℕ) (g j) I := by
      cases n with
      | zero => intro j; exact Fin.elim0 j
      | succ n =>
        intro j
        have hj : ContDiffOn ℝ ((n : ℕ∞ω)+1) (F j) I := by simpa using hF j
        exact ((contDiffOn_succ_iff_deriv_of_isOpen hI).mp hj).2.2
    have hge := h.normalized_deriv hI hf'
    have hpos : ∀ᵐ y ∂volume.restrict (fibre x), 0 < spectralDeterminant g y := by
      filter_upwards [ae_mem_strictFibre_restrict_volume x] with y hy
      have hfib := strictFibre_subset_fibre x hy
      exact ih hg hge (fun j => hIc.out (hx j.castSucc) (hx j.succ) ⟨hfib.1 j,hfib.2 j⟩)
        (strictMono_of_mem_strictFibre hmono.monotone hy)
    have hintpos : 0 < ∫ y in fibre x, spectralDeterminant g y := by
      apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ hy => hy.le)
        (integrableOn_spectralDeterminant_fibre hIc g (fun j => (hg j).continuousOn) x hx)).mpr
      have hsupp : Function.support (spectralDeterminant g) =ᵐ[volume.restrict (fibre x)] univ := by
        filter_upwards [hpos] with y hy
        simp [Function.mem_support,ne_of_gt hy]
      rw [measure_congr hsupp, Measure.restrict_apply_univ]
      exact volume_fibre_pos hmono
    have hfactor : spectralDeterminant f x = (∏ i, f 0 (x i)) *
        (Matrix.of (fun i => Fin.cons 1 (fun j => F j (x i)))).det := by
      rw [spectralDeterminant,← Matrix.det_transpose,← Matrix.det_mul_column]
      congr 1
      ext i j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [Matrix.transpose_apply,Matrix.of_apply,Fin.cons_succ,F]
        field_simp [h0 (x i) (hx i)]
    have hEval (i j : Fin n) : F j (x i.succ) - F j (x i.castSucc) =
        ∫ y in Icc (lower x i) (upper x i), g j y := by
      have hd (y : ℝ) (hy : y∈I) : HasDerivAt (F j) (g j y) y := by
        cases n with
        | zero => exact Fin.elim0 j
        | succ n =>
          exact (((hF j).contDiffAt (hI.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
      have hy := (hmono i.castSucc_lt_succ).le
      have hsub := hIc.out (hx i.castSucc) (hx i.succ)
      change F j (x i.succ) - F j (x i.castSucc) = ∫ y in Icc (x i.castSucc) (x i.succ), g j y
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy' => hd y (hsub (by rwa [uIcc_of_le hy] at hy')))
        (((hg j).continuousOn.mono (hIc.uIcc_subset (hx i.castSucc) (hx i.succ))).intervalIntegrable)).symm
    have hInt : (Matrix.of (fun i j : Fin n => ∫ y in Icc (lower x i) (upper x i), g j y)).det =
        ∫ y in fibre x, spectralDeterminant g y := by
      conv_rhs =>
        arg 2
        intro y
        rw [spectralDeterminant,← Matrix.det_transpose]
        change (Matrix.of (fun i j => g j (y i))).det
      simpa only [one_mul,Finset.prod_const_one] using
        (integral_weightedDet_fibre_eq_det hIc (fun _ => 1) g continuousOn_const
          (fun j => (hg j).continuousOn) x hx).symm
    rw [hfactor,det_firstColumn_one_consecutive F x]
    simp_rw [hEval]
    rw [hInt]
    exact mul_pos (Finset.prod_pos fun j _ => h.first_pos (hx j)) hintpos

end InterlacingDiffusions.Analysis
