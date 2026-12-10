module

public import InterlacingDiffusions.Analysis.ConfluentDividedDifference
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! The scalar Hermite interpolation remainder with one repeated node. -/

@[expose] public section
noncomputable section

open Set Finset Polynomial
open scoped ContDiff

namespace InterlacingDiffusions

/-- A zero with vanishing first derivative counts twice in repeated Rolle's
theorem. The other zeroes need only be distinct. -/
theorem exists_iteratedDeriv_eq_zero_of_repeated_node {f : ℝ → ℝ} {a b x : ℝ}
    {s : Finset ℝ} (hx : x ∈ s) (hs : (↑s : Set ℝ) ⊆ Icc a b)
    (hf : ∀ j ≤ s.card, ContinuousOn (iteratedDeriv j f) (Icc a b))
    (hzero : ∀ y ∈ s, f y = 0) (hderiv : deriv f x = 0) :
    ∃ c ∈ Icc a b, iteratedDeriv s.card f c = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨x, hx⟩)
  let z := s.orderEmbOfFin hk
  have hzI (i) : z i ∈ Icc a b := hs (s.orderEmbOfFin_mem hk i)
  have hz0 (i) : f (z i) = 0 := hzero _ (s.orderEmbOfFin_mem hk i)
  have hRolle (i : Fin k) : ∃ c, c ∈ Ioo (z i.castSucc) (z i.succ) ∧ deriv f c = 0 := by
    have hsub : Icc (z i.castSucc) (z i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (hzI i.castSucc).1 (hzI i.succ).2
    exact exists_deriv_eq_zero (z.strictMono Fin.castSucc_lt_succ)
      ((by simpa using hf 0 (Nat.zero_le _) : ContinuousOn f (Icc a b)).mono hsub)
      ((hz0 i.castSucc).trans (hz0 i.succ).symm)
  choose c hc hdc using hRolle
  have hcmono : StrictMono c := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact ((hc i).2.trans_le (z.monotone hle)).trans (hc j).1
  have hcI (i : Fin k) : c i ∈ Icc a b :=
    ⟨(hzI i.castSucc).1.trans (hc i).1.le, (hc i).2.le.trans (hzI i.succ).2⟩
  have hrange : x ∈ Set.range z := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨p, hp⟩ := hrange
  have hcx (i : Fin k) : c i ≠ x := by
    rw [← hp]
    rcases le_or_gt p i.castSucc with hle | hgt
    · exact ((z.monotone hle).trans_lt (hc i).1).ne'
    · have hle : i.succ ≤ p := by
        change i.val + 1 ≤ p.val
        exact hgt
      exact ((hc i).2.trans_le (z.monotone hle)).ne
  let d := Finset.univ.image c
  have hxd : x ∉ d := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hcx i hi
  have hcard : (insert x d).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hxd]
    simp [d, Finset.card_image_of_injective _ hcmono.injective]
  let w := (insert x d).orderEmbOfFin hcard
  have hw (i : Fin (k + 1)) : w i ∈ Icc a b ∧ deriv f (w i) = 0 := by
    rcases Finset.mem_insert.mp ((insert x d).orderEmbOfFin_mem hcard i) with hi | hi
    · exact ⟨hi ▸ hs hx, hi ▸ hderiv⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨hj ▸ hcI j, hj ▸ hdc j⟩
  have hdf (j : ℕ) (hj : j ≤ k) : ContinuousOn (iteratedDeriv j (deriv f)) (Icc a b) := by
    rw [← iteratedDeriv_succ']
    exact hf (j+1) (by omega)
  obtain ⟨y, hy, hd⟩ := exists_iteratedDeriv_eq_zero_of_nodes k hdf w w.strictMono
    (fun i => (hw i).1) (fun i => (hw i).2)
  exact ⟨y, hy, by rw [hk, iteratedDeriv_succ']; exact hd⟩

/-- The derivative error of interpolation at one node uses only as many
derivatives as there are distinct nodes in the interpolant. -/
theorem exists_deriv_eq_hermite_remainder {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {a b x : ℝ} {s : Finset ℝ} (hx : x ∈ s) (hs : (↑s : Set ℝ) ⊆ Icc a b)
    (hI : Icc a b ⊆ U) (hf : ContDiffOn ℝ s.card f U)
    (p : ℝ[X]) (hp : p.degree < s.card) (hvalues : ∀ y ∈ s, f y = p.eval y) :
    ∃ c ∈ Icc a b, deriv f x = p.derivative.eval x +
      (iteratedDeriv s.card f c / (s.card.factorial : ℝ)) * ∏ y ∈ s.erase x, (x - y) := by
  let q := Lagrange.nodal s (id : ℝ → ℝ)
  let D := ∏ y ∈ s.erase x, (x - y)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy =>
    sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
  have hqx : q.derivative.eval x = D := by
    simpa only [q, D, id_eq, Lagrange.eval_nodal] using
      (Lagrange.eval_nodal_derivative_eval_node_eq (v := (id : ℝ → ℝ)) hx)
  let A := (deriv f x - p.derivative.eval x) / D
  let g (y : ℝ) := f y - p.eval y - A * q.eval y
  have hpreg : ContDiff ℝ s.card (fun y => p.eval y) := by
    convert! p.contDiff_aeval (s.card : ℕ) using 1
  have hqreg : ContDiff ℝ s.card (fun y => q.eval y) := by
    convert! q.contDiff_aeval (s.card : ℕ) using 1
  have hAreg : ContDiff ℝ s.card (fun y => A * q.eval y) := contDiff_const.mul hqreg
  have hgreg : ContDiffOn ℝ s.card g U :=
    (hf.sub hpreg.contDiffOn).sub hAreg.contDiffOn
  have hcont (j : ℕ) (hj : j ≤ s.card) : ContinuousOn (iteratedDeriv j g) (Icc a b) := by
    intro y hy
    exact (continuousAt_iteratedDeriv_of_contDiffAt
      (((hgreg y (hI hy)).contDiffAt (hU.mem_nhds (hI hy))).of_le (by exact_mod_cast hj))).continuousWithinAt
  have hzero (y : ℝ) (hy : y ∈ s) : g y = 0 := by
    have hq0 : q.eval y = 0 := Lagrange.eval_nodal_at_node (v := (id : ℝ → ℝ)) hy
    simp [g, hvalues y hy, hq0]
  have hxU := hI (hs hx)
  have hfd : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne')
  have hgd : deriv g x = 0 := by
    have h := ((hfd.hasDerivAt.sub (p.hasDerivAt x)).sub ((q.hasDerivAt x).const_mul A)).deriv
    change deriv g x = _ at h
    rw [h, hqx]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hD).symm
  obtain ⟨c, hc, hgc⟩ := exists_iteratedDeriv_eq_zero_of_repeated_node hx hs hcont hzero hgd
  have hfc := hf.contDiffAt (hU.mem_nhds (hI hc))
  have hcq : iteratedDeriv s.card (fun y => q.eval y) c = (s.card.factorial : ℝ) := by
    rw [iteratedDeriv_polynomial_eval]
    have he := Polynomial.iterate_derivative_prod_X_sub_C (S := s) (Nat.le_refl s.card)
    simpa [q, Lagrange.nodal] using congrArg (Polynomial.eval c) he
  have hcp : iteratedDeriv s.card (fun y => p.eval y) c = 0 := by
    simp [iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_eq_zero_of_degree_lt hp]
  change iteratedDeriv s.card (fun y => f y - p.eval y - A * q.eval y) c = 0 at hgc
  rw [iteratedDeriv_fun_sub (hfc.sub hpreg.contDiffAt) hAreg.contDiffAt,
    iteratedDeriv_fun_sub hfc hpreg.contDiffAt, iteratedDeriv_const_mul_field, hcq, hcp, sub_zero] at hgc
  have hfact : (s.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hA : iteratedDeriv s.card f c / (s.card.factorial : ℝ) = A :=
    (div_eq_iff hfact).mpr (sub_eq_zero.mp hgc)
  refine ⟨c, hc, ?_⟩
  change deriv f x = p.derivative.eval x + (_ / _) * D
  rw [hA, show A = _ from rfl, div_mul_cancel₀ _ hD]
  ring

/-- A scalar function vanishing at every other interpolation node has a
one-term Lagrange interpolant. The derivative of that interpolant is bounded
by the inverse gaps and the Hermite remainder by the complementary gap product. -/
theorem abs_deriv_le_sum_inv_gaps_add_remainder {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {a b x : ℝ} {s : Finset ℝ} (hx : x ∈ s) (hs : (↑s : Set ℝ) ⊆ Icc a b)
    (hI : Icc a b ⊆ U) (hf : ContDiffOn ℝ s.card f U)
    (hzero : ∀ y ∈ s.erase x, f y = 0) {M : ℝ}
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv s.card f y| ≤ M) :
    |deriv f x| ≤ |f x| * (∑ y ∈ s.erase x, |x - y|⁻¹) +
      M / (s.card.factorial : ℝ) * ∏ y ∈ s.erase x, |x - y| := by
  let r := s.erase x
  let D := ∏ y ∈ r, (x - y)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy =>
    sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
  let q := Lagrange.nodal r (id : ℝ → ℝ)
  let p := C (f x / D) * q
  have hp : p.degree < s.card := by
    have hr : r.card < s.card := Finset.card_erase_lt_of_mem hx
    have hd : p.natDegree ≤ r.card := by
      simpa [p, q] using (Polynomial.natDegree_C_mul_le (f x / D) q)
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hd.trans_lt hr)
  have hpv : ∀ y ∈ s, f y = p.eval y := by
    intro y hy
    rcases eq_or_ne y x with rfl | hyx
    · simp only [p, q, eval_mul, eval_C, Lagrange.eval_nodal, id_eq]
      exact (div_mul_cancel₀ _ hD).symm
    · have hyr : y ∈ r := Finset.mem_erase.mpr ⟨hyx, hy⟩
      have hq0 : q.eval y = 0 := Lagrange.eval_nodal_at_node (v := (id : ℝ → ℝ)) hyr
      simp [p, hq0, hzero y hyr]
  have heval (y : ℝ) (hy : y ∈ r) :
      (Lagrange.nodal (r.erase y) (id : ℝ → ℝ)).eval x = D * (x - y)⁻¹ := by
    have hy0 : x - y ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
    rw [Lagrange.eval_nodal]
    simp only [id_eq]
    rw [show D = (x - y) * (∏ u ∈ r.erase y, (x - u)) from
      (Finset.mul_prod_erase r (fun u => x - u) hy).symm]
    rw [mul_comm (x - y), mul_assoc, mul_inv_cancel₀ hy0, mul_one]
  have hp' : p.derivative.eval x = f x * ∑ y ∈ r, (x - y)⁻¹ := by
    rw [show p = C (f x / D) * q from rfl, derivative_C_mul, eval_mul, eval_C,
      show q = Lagrange.nodal r id from rfl, Lagrange.derivative_nodal, eval_finsetSum]
    rw [Finset.sum_congr rfl heval, ← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ hD]
  obtain ⟨c, hc, heq⟩ := exists_deriv_eq_hermite_remainder hU hx hs hI hf p hp hpv
  have hfact : 0 < (s.card.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [heq, hp']
  calc
    _ ≤ |f x * (∑ y ∈ r, (x - y)⁻¹)| +
        |(iteratedDeriv s.card f c / (s.card.factorial : ℝ)) * ∏ y ∈ r, (x - y)| := abs_add_le _ _
    _ ≤ _ := by
      simp only [abs_mul, abs_div, abs_of_pos hfact, Finset.abs_prod]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [abs_inv] using (Finset.abs_sum_le_sum_abs (fun y => (x - y)⁻¹) r)
      · apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM c hc) hfact.le)
        exact Finset.prod_nonneg fun y _ => abs_nonneg _

end InterlacingDiffusions
