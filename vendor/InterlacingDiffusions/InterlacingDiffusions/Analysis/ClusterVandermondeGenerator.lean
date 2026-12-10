module

public import InterlacingDiffusions.Stochastic.BrownianBlockIto
public import InterlacingDiffusions.Analysis.RowDiffusionGenerator

/-! Generator identities for the ordinary Vandermonde in a compact
unit-diffusion cluster. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Matrix Set LaguerreGeneral.Internal
open scoped BigOperators ContDiff

namespace InterlacingDiffusions.Stochastic

/-- The same Vandermonde on the full coordinate space, including the
collision faces, is smooth. -/
theorem contDiff_clusterVandermonde (n : ℕ) :
    ContDiff ℝ ∞ (vandermonde : (Fin n → ℝ) → ℝ) := by
  change ContDiff ℝ ∞ (fun z : Fin n → ℝ => vandermonde z)
  simp only [vandermonde_eq_prod]
  exact contDiff_prod fun i _ => contDiff_prod fun j _ =>
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) j).sub (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

/-- The scalar Laplacian of the Vandermonde vanishes. The determinant
variation can be summed by rows or by columns. Each differentiated
column is zero or a multiple of an earlier column. -/
theorem clusterVandermonde_laplacian {n : ℕ} (z : Fin n → ℝ) :
    (∑ i, vectorSecondPartial vandermonde i i z) = 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde z
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    deriv (deriv (fun r : ℝ => r ^ j.val)) (z i)
  let A (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M i j+t*D i j
  have hA (i j : Fin n) : HasDerivAt (fun t => A t i j) (D i j) 0 := by
    simpa [A] using ((hasDerivAt_id (0 : ℝ)).mul_const (D i j)).const_add (M i j)
  have hA0 : A 0 = M := by ext i j; simp [A]
  have hRow (i : Fin n) : vectorSecondPartial vandermonde i i z = (M.updateRow i (D i)).det := by
    rw [vectorSecondPartial_diag_eq_deriv_deriv_update vandermonde
      ((contDiff_clusterVandermonde n).of_le (by simp))]
    let K (_ : Fin n) (_ : ℝ) (r : ℝ) (j : Fin n) := r^j.val
    exact deriv_deriv_rowKernelDet_update K 0 z i
      (fun r j => (hasDerivAt_pow j.val r).differentiableAt)
      (fun r j => by
        rw [show deriv (fun s : ℝ => s^j.val) = (fun s => (j.val : ℝ)*s^(j.val-1)) from
          funext fun _ => deriv_pow_field j.val]
        exact ((hasDerivAt_pow (j.val-1) r).const_mul (j.val : ℝ)).differentiableAt)
  have hDCol (j : Fin n) : (M.transpose.updateRow j (D.transpose j)).det = 0 := by
    have hEntry (i : Fin n) : D i j =
        ((j.val : ℝ)*((j.val-1 : ℕ) : ℝ))*(z i)^(j.val-1-1) := by
      change deriv (deriv (fun r : ℝ => r ^ j.val)) (z i) = _
      rw [show deriv (fun s : ℝ => s^j.val) = (fun s => (j.val : ℝ)*s^(j.val-1)) from
        funext fun _ => deriv_pow_field j.val]
      exact (((hasDerivAt_pow (j.val-1) (z i)).const_mul (j.val : ℝ)).deriv).trans (by ring)
    by_cases hj : j.val < 2
    · have hZero : D.transpose j = (0 : ℝ) • (M.transpose j) := by
        funext i
        change D i j = _
        rw [hEntry]
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h <;> simp [h]
      rw [hZero,Matrix.det_updateRow_smul,zero_mul]
    · let k : Fin n := ⟨j.val-1-1,by have h := j.isLt; omega⟩
      have hk : k ≠ j := by
        intro h
        have h' := congrArg Fin.val h
        dsimp [k] at h'
        omega
      have he : D.transpose j = (((j.val : ℝ)*((j.val-1 : ℕ) : ℝ)) : ℝ) • (M.transpose k) := by
        funext i
        exact hEntry i
      rw [he,Matrix.det_updateRow_smul,Matrix.det_updateRow_eq_zero hk,mul_zero]
  have hRows := hasDerivAt_det_rows A D 0 hA
  have hCols := hasDerivAt_det_rows (fun t => (A t).transpose) D.transpose 0 (fun i j => hA j i)
  have hTranspose : (fun t => (A t).transpose.det) = fun t => (A t).det :=
    funext fun t => Matrix.det_transpose (A t)
  rw [hTranspose,hA0] at hCols
  rw [hA0] at hRows
  simp only [hRow]
  rw [hRows.unique hCols]
  exact Finset.sum_eq_zero fun i _ => hDCol i

/-- The number of factors in the rank-n Vandermonde product. -/
def clusterPairCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card

private theorem orderedPairProduct_eq_vandermonde {n : ℕ} (w : Fin n → ℝ) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (w p.2-w p.1)) =
      vandermonde w := by
  rw [Finset.prod_filter,← Finset.univ_product_univ,Finset.prod_product,vandermonde_eq_prod]
  exact Finset.prod_congr rfl fun i _ => by
    have hI : Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by
      ext j
      simp
    rw [← hI,Finset.prod_filter]

/-- Uniform comparison of the ordered gaps compares the Vandermonde
products, including weakly ordered rows at a collision face. -/
theorem clusterVandermonde_le_of_pair_gaps {n : ℕ} (x y : Fin n → ℝ) (hy : Monotone y)
    (C : ℝ) (h : ∀ i j, i < j → y j-y i ≤ C*(x j-x i)) :
    vandermonde y ≤ C^clusterPairCount n*vandermonde x := by
  unfold clusterPairCount
  rw [← orderedPairProduct_eq_vandermonde y,← orderedPairProduct_eq_vandermonde x,
    ← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp
    exact sub_nonneg.mpr (hy (Finset.mem_filter.mp hp).2.le)
  · exact fun p hp => h _ _ (Finset.mem_filter.mp hp).2

/-- For a weakly ordered cluster, an upper bound on the difference of
each pair of drifts gives a bound by the Vandermonde itself. -/
theorem clusterVandermonde_drift_le {n : ℕ} (z β : Fin n → ℝ) (C : ℝ)
    (hz : Monotone z) (hβ : ∀ i j, i < j → β j-β i ≤ C*(z j-z i)) :
    (∑ i, β i * vectorPartial vandermonde i z) ≤
      (clusterPairCount n : ℝ)*C*vandermonde z := by
  let S := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  let d (p : Fin n × Fin n) : ℝ := z p.2-z p.1
  let b (p : Fin n × Fin n) : ℝ := β p.2-β p.1
  have hPairs (w : Fin n → ℝ) :
      (∏ p ∈ S, (w p.2-w p.1)) = vandermonde w := orderedPairProduct_eq_vandermonde w
  let q (t : ℝ) (i : Fin n) : ℝ := z i+t*β i
  have hQ : HasDerivAt q β 0 := hasDerivAt_pi.mpr fun i => by
    simpa only [q,id_eq,one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (β i)).const_add (z i)
  have hQ0 : q 0 = z := by funext i; simp [q]
  have hDir : HasDerivAt (fun t => vandermonde (q t))
      ((fderiv ℝ vandermonde z) β) 0 := by
    have hV' := ((contDiff_clusterVandermonde n).differentiable (by simp) (q 0)).hasFDerivAt
    simpa only [Function.comp_def,hQ0] using hV'.comp_hasDerivAt 0 hQ
  have hBasis : (∑ i, β i • (Pi.single i (1 : ℝ))) = β := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hLinear : (fderiv ℝ vandermonde z) β = ∑ i, β i * vectorPartial vandermonde i z := by
    calc
      _ = (fderiv ℝ vandermonde z) (∑ i, β i • Pi.single i (1 : ℝ)) :=
        congrArg (fun v => (fderiv ℝ vandermonde z) v) hBasis.symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have hEdge (p : Fin n × Fin n) : HasDerivAt (fun t => q t p.2-q t p.1) (b p) 0 :=
    (hasDerivAt_pi.mp hQ p.2).sub (hasDerivAt_pi.mp hQ p.1)
  have hProd := HasDerivAt.fun_finsetProd (u := S) (fun p _ => hEdge p)
  have he : (fun t => ∏ p ∈ S, (q t p.2-q t p.1)) = fun t => vandermonde (q t) :=
    funext fun t => hPairs (q t)
  have hDeriv : (∑ i, β i * vectorPartial vandermonde i z) =
      ∑ p ∈ S, (∏ j ∈ S.erase p, d j)*b p := by
    rw [← hLinear]
    rw [he] at hProd
    simpa only [hQ0,smul_eq_mul,d] using hDir.unique hProd
  rw [hDeriv]
  have hSum : (clusterPairCount n : ℝ)*C*vandermonde z =
      ∑ _ ∈ S, C*vandermonde z := by simp [clusterPairCount,S,nsmul_eq_mul,mul_assoc]
  rw [hSum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hNonneg : 0 ≤ ∏ j ∈ S.erase p, d j := Finset.prod_nonneg fun j hj =>
    sub_nonneg.mpr (hz ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.le))
  calc
    (∏ j ∈ S.erase p, d j) * b p ≤ (∏ j ∈ S.erase p, d j) * (C*d p) :=
      mul_le_mul_of_nonneg_left (hβ _ _ hp') hNonneg
    _ = C * (d p * ∏ j ∈ S.erase p, d j) := by ring
    _ = C * vandermonde z := by rw [Finset.mul_prod_erase _ _ hp, hPairs z]

end InterlacingDiffusions.Stochastic
