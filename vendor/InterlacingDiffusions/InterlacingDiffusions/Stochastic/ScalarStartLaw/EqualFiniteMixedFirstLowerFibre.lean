module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedNormalizedKernel
public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit
public import InterlacingDiffusions.Kernel.IndependentTilt
public import Mathlib.LinearAlgebra.Matrix.Block

/-! The truncated normalized fibre in the equal-size convention.
The first lower coordinate has a nonshrinking interval. A finite signed
sum of full fibres captures its distribution through coalescence. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace InterlacingDiffusions

attribute [local instance] Classical.propDecidable

private def precedingIndex {n : ℕ} (j : Fin n) : Fin n :=
  ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩

private theorem precedingIndex_lt {n : ℕ} (j : Fin n) (hj : 0 < j.val) : precedingIndex j < j := by
  change j.val - 1 < j.val
  omega

private theorem precedingIndex_succ {n : ℕ} (j : Fin n) :
    precedingIndex j.succ = j.castSucc := by
  ext
  simp [precedingIndex]

/-- Preserve the initial columns and subtract the previous column from
all columns starting with the specified positive index. -/
private def adjacentColumnTransform {n : ℕ} (first : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if first ≤ j.val then
    (Pi.single j (1 : ℝ) : Fin n → ℝ) i - (Pi.single (precedingIndex j) (1 : ℝ) : Fin n → ℝ) i
  else (Pi.single j (1 : ℝ) : Fin n → ℝ) i

private theorem det_adjacentColumnTransform {n first : ℕ} (hfirst : 0 < first) :
    (adjacentColumnTransform (n := n) first).det = 1 := by
  have hTri : (adjacentColumnTransform (n := n) first).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have h₁ : i ≠ j := hij.ne'
    have h₂ (hj : first ≤ j.val) : i ≠ precedingIndex j :=
      ((precedingIndex_lt j (hfirst.trans_le hj)).trans hij).ne'
    by_cases hj : first ≤ j.val
    · simp [adjacentColumnTransform, hj, Pi.single_apply, h₁, h₂ hj]
    · simp [adjacentColumnTransform, hj, Pi.single_apply, h₁]
  rw [Matrix.det_of_isUpperTriangular hTri]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : first ≤ i.val
  · have h := (precedingIndex_lt i (hfirst.trans_le hi)).ne'
    simp [adjacentColumnTransform, hi, Pi.single_apply, h]
  · simp [adjacentColumnTransform, hi, Pi.single_apply]

private theorem mul_adjacentColumnTransform_apply {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (first : ℕ) (i : Fin m) (j : Fin n) :
    (A * adjacentColumnTransform (n := n) first : Matrix (Fin m) (Fin n) ℝ) i j =
      if first ≤ j.val then A i j - A i (precedingIndex j) else A i j := by
  change A.row i ⬝ᵥ (adjacentColumnTransform first).col j = _
  by_cases hj : first ≤ j.val
  · have he : (adjacentColumnTransform first).col j =
        Pi.single j (1 : ℝ) - Pi.single (precedingIndex j) 1 := by
      ext k
      simp [adjacentColumnTransform, hj, Matrix.col]
    rw [he, dotProduct_sub]
    simp [hj, Matrix.row]
  · have he : (adjacentColumnTransform first).col j = Pi.single j (1 : ℝ) := by
      ext k
      simp [adjacentColumnTransform, hj, Matrix.col]
    rw [he]
    simp [hj, Matrix.row]

private def firstAndAdjacentColumns {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (v : Fin (n+1) → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  of fun i => Fin.cons (v i) (fun j => A i j.succ - A i j.castSucc)

private def firstAndOmittedColumns {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (v : Fin (n+1) → ℝ) (q : Fin (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  of fun i => Fin.cons (v i) (fun j => A i (q.succAbove j))

/-- Inserting a first column and taking consecutive differences is the
alternating sum of the column omissions. -/
private theorem det_firstAndAdjacentColumns {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (v : Fin (n+1) → ℝ) :
    (firstAndAdjacentColumns A v).det =
      ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (firstAndOmittedColumns A v i).det := by
  let M : Matrix (Fin (n+2)) (Fin (n+2)) ℝ := of (Fin.cons (Fin.cons 0 (fun _ => 1))
    (fun i => Fin.cons (v i) (A i)))
  have hMminor (i : Fin (n+1)) : M.submatrix Fin.succ i.succ.succAbove =
      firstAndOmittedColumns A v i := by
    ext q j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [M, firstAndOmittedColumns]
    · simp [M, firstAndOmittedColumns]
  have hM : M.det = -(∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (firstAndOmittedColumns A v i).det) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
      one_mul, zero_mul, zero_add, Fin.val_succ, pow_succ, mul_one]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (of (Fin.cons (Fin.cons (0 : ℝ) (fun _ : Fin (n+1) => 1))
      (fun i => Fin.cons (v i) (A i)))).submatrix Fin.succ i.succ.succAbove =
        firstAndOmittedColumns A v i from hMminor i]
    ring
  let N := M * adjacentColumnTransform (n := n+2) 2
  have hN : N.det = M.det := by
    rw [show N = M * adjacentColumnTransform 2 from rfl, Matrix.det_mul,
      det_adjacentColumnTransform (by decide), mul_one]
  have hFirst (j : Fin (n+2)) : N 0 j = if j = 1 then 1 else 0 := by
    change (M * adjacentColumnTransform (n := n+2) 2 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) 0 j = _
    rw [mul_adjacentColumnTransform_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [M]
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp [M, Fin.succ_zero_eq_one]
      · have hk : k.succ.succ ≠ (1 : Fin (n+2)) := by
          intro he
          have hv := congrArg Fin.val he
          simp at hv
        simp [M, hk, precedingIndex_succ, Fin.castSucc_succ]
  have hNminor : N.submatrix Fin.succ (1 : Fin (n+2)).succAbove = firstAndAdjacentColumns A v := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (M * adjacentColumnTransform (n := n+2) 2 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) i.succ ((1 : Fin (n+2)).succAbove 0) = _
      simp [M, firstAndAdjacentColumns, mul_adjacentColumnTransform_apply]
    · change (M * adjacentColumnTransform (n := n+2) 2 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) i.succ ((1 : Fin (n+2)).succAbove k.succ) = _
      simp [M, firstAndAdjacentColumns, Fin.one_succAbove_succ,
        mul_adjacentColumnTransform_apply, precedingIndex_succ, Fin.castSucc_succ]
  have hN' : N.det = -(firstAndAdjacentColumns A v).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (1 : Fin (n+2))]
    · rw [hFirst, ite_eq_left rfl, hNminor]
      simp
    · intro j _ hj
      rw [hFirst, ite_eq_right hj, mul_zero, zero_mul]
    · simp
  exact neg_injective (hN'.symm.trans (hN.trans hM))

/-- A strictly ordered vector can occupy a strictly ordered list of
intervals in just the original coordinate order. -/
theorem det_indicator_of_ordered_sets {n : ℕ} {y : Fin n → ℝ} (hy : StrictMono y)
    (J : Fin n → Set ℝ)
    (hJ : ∀ ⦃i j⦄, i < j → ∀ s ∈ J i, ∀ t ∈ J j, s < t) :
    (of (fun i j => if y i ∈ J j then (1 : ℝ) else 0)).det =
      if ∀ j, y j ∈ J j then 1 else 0 := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · by_cases hyJ : ∀ j, y j ∈ J j
    · simp [hyJ]
    · obtain ⟨j,hj⟩ := not_forall.mp hyJ
      simp only [hyJ, ite_false, Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, Matrix.of_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  · intro σ _ hσ
    have hFail : ∃ j, y (σ j) ∉ J j := by
      by_contra! hAll
      have hMono : StrictMono σ := fun i j hij => hy.lt_iff_lt.mp (hJ hij _ (hAll i) _ (hAll j))
      exact hσ (Equiv.ext fun i => congrFun hMono.eq_id i)
    obtain ⟨j,hj⟩ := hFail
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), smul_zero]
  · simp

/-- Cumulative indicator matrix for the lower row at upper thresholds. -/
def cumulativeThresholdMatrix {n : ℕ} (x y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if y i ≤ x j then 1 else 0

private def strictAdjacentLowerBounds {n : ℕ} (x y : Fin (n+1) → ℝ) (z : ℝ) : Prop :=
  y 0 ≤ z ∧ ∀ j : Fin n, x j.castSucc < y j.succ ∧ y j.succ ≤ x j.succ

private theorem det_firstAndAdjacentThresholdColumns {n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : Monotone x) (hy : StrictMono y) {z : ℝ} (hz : z ≤ x 0) :
    (firstAndAdjacentColumns (cumulativeThresholdMatrix x y)
      (fun i => if y i ≤ z then 1 else 0)).det =
      if strictAdjacentLowerBounds x y z then 1 else 0 := by
  classical
  let J : Fin (n+1) → Set ℝ := Fin.cons (Iic z) (fun j => Ioc (x j.castSucc) (x j.succ))
  have hJ : ∀ ⦃i j⦄, i < j → ∀ s ∈ J i, ∀ t ∈ J j, s < t := by
    intro i j hij s hs t ht
    revert hij hs ht
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j _ hs ht => ?_) j
      have hs' : s ≤ z := hs
      have ht' : x j.castSucc < t := ht.1
      exact ((hs'.trans hz).trans (hx (Fin.zero_le j.castSucc))).trans_lt ht'
    · refine Fin.cases (fun h => (not_lt_of_ge (Fin.zero_le _) h).elim) (fun j hij hs ht => ?_) j
      have hi : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact (Fin.succ_lt_succ_iff.mp hij : i < j)
      have hs' : s ≤ x i.succ := hs.2
      have ht' : x j.castSucc < t := ht.1
      exact (hs'.trans (hx hi)).trans_lt ht'
  have hMatrix : firstAndAdjacentColumns (cumulativeThresholdMatrix x y)
      (fun i => if y i ≤ z then 1 else 0) = of (fun i j => if y i ∈ J j then 1 else 0) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [J, firstAndAdjacentColumns]
    · simp only [J, firstAndAdjacentColumns, cumulativeThresholdMatrix, Matrix.of_apply, Fin.cons_succ]
      by_cases hp : y i ≤ x k.castSucc
      · have hq := hp.trans (hx k.castSucc_lt_succ.le)
        simp [hp, hq, not_lt_of_ge hp]
      · by_cases hq : y i ≤ x k.succ <;> simp [hp, hq, lt_of_not_ge hp]
  rw [hMatrix, det_indicator_of_ordered_sets hy J hJ]
  have hiff : (∀ j, y j ∈ J j) ↔ strictAdjacentLowerBounds x y z := by
    exact ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun h => Fin.cases h.1 h.2⟩
  simp [hiff]

private theorem det_cumulativeThresholdMatrix {n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : Monotone x) (hy : StrictMono y) :
    (cumulativeThresholdMatrix x y).det =
      if strictAdjacentLowerBounds x y (x 0) then 1 else 0 := by
  classical
  let A := cumulativeThresholdMatrix x y
  have hA : A * adjacentColumnTransform (n := n+1) 1 = firstAndAdjacentColumns A (fun i => A i 0) := by
    ext i j
    rw [mul_adjacentColumnTransform_apply]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [firstAndAdjacentColumns]
    · simp [firstAndAdjacentColumns, precedingIndex_succ]
  have he := congrArg Matrix.det hA
  rw [Matrix.det_mul, det_adjacentColumnTransform (by decide), mul_one] at he
  exact he.trans (det_firstAndAdjacentThresholdColumns hx hy le_rfl)

private def insertFirstOmit {n : ℕ} (x : Fin (n+1) → ℝ) (z : ℝ) (i : Fin (n+1)) :
    Fin (n+1) → ℝ := Fin.cons z (i.removeNth x)

private theorem strictMono_insertFirstOmit {n : ℕ} {x : Fin (n+1) → ℝ}
    (hx : StrictMono x) {z : ℝ} (hz : z < x 0) (i : Fin (n+1)) :
    StrictMono (insertFirstOmit x z i) := by
  apply Fin.strictMono_cons.mpr
  exact ⟨fun j => hz.trans_le (hx.monotone (Fin.zero_le (i.succAbove j))),
    hx.comp (Fin.strictMono_succAbove i)⟩

private theorem strictAdjacentLowerBounds_eq_fibre {n : ℕ} (x y : Fin (n+1) → ℝ)
    (hne : ∀ i j, y i ≠ x j) :
    strictAdjacentLowerBounds x y (x 0) ↔ equalInterlaces x y := by
  constructor
  · intro h
    refine ⟨Fin.cases h.1 (fun j => (h.2 j).2), fun i j hij => ?_⟩
    revert i hij
    refine Fin.cases (fun i hij => by simp at hij) (fun k i hij => ?_) j
    have he : i = k.castSucc := by apply Fin.ext; simpa using hij
    exact he.symm ▸ (h.2 k).1.le
  · intro h
    exact ⟨h.1 0, fun j => ⟨lt_of_le_of_ne (h.2 j.castSucc j.succ rfl) (hne _ _).symm,
      h.1 j.succ⟩⟩

/-- Off the finitely many cross-coordinate ties, the cumulative threshold
determinant is the exact indicator of the weak equal-size fibre. -/
theorem det_cumulativeThresholdMatrix_of_ne {n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : Monotone x) (hy : StrictMono y) (hne : ∀ i j, y i ≠ x j) :
    (cumulativeThresholdMatrix x y).det = if equalInterlaces x y then 1 else 0 := by
  rw [det_cumulativeThresholdMatrix hx hy, strictAdjacentLowerBounds_eq_fibre x y hne]

private theorem strictAdjacentLowerBounds_eq_truncated {n : ℕ} (x y : Fin (n+1) → ℝ)
    {z : ℝ} (hz : z ≤ x 0) (hne : ∀ i j, y i ≠ x j) :
    strictAdjacentLowerBounds x y z ↔ equalInterlaces x y ∧ y 0 ≤ z := by
  rw [← strictAdjacentLowerBounds_eq_fibre x y hne]
  unfold strictAdjacentLowerBounds
  exact ⟨fun h => ⟨⟨h.1.trans hz,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩

private theorem equalInterlaces_truncated_indicator {n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {z : ℝ} (hz : z < x 0)
    (hneX : ∀ i j, y i ≠ x j) (hneZ : ∀ i, y i ≠ z) :
    (if equalInterlaces x y ∧ y 0 ≤ z then (1 : ℝ) else 0) =
      ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (if equalInterlaces (insertFirstOmit x z i) y then 1 else 0) := by
  classical
  let A := cumulativeThresholdMatrix x y
  let v (i : Fin (n+1)) : ℝ := if y i ≤ z then 1 else 0
  have hLeft := det_firstAndAdjacentThresholdColumns hx.monotone hy hz.le
  simp only [strictAdjacentLowerBounds_eq_truncated x y hz.le hneX] at hLeft
  rw [← hLeft]
  change (firstAndAdjacentColumns A v).det = _
  rw [det_firstAndAdjacentColumns]
  apply Finset.sum_congr rfl
  intro i _
  have hMat : firstAndOmittedColumns A v i = cumulativeThresholdMatrix (insertFirstOmit x z i) y := by
    ext j k
    refine Fin.cases ?_ (fun q => ?_) k
    · rfl
    · rfl
  have hne : ∀ j k, y j ≠ insertFirstOmit x z i k := fun j =>
    Fin.cases (hneZ j) (fun q => hneX j (i.succAbove q))
  rw [hMat, det_cumulativeThresholdMatrix_of_ne (strictMono_insertFirstOmit hx hz i).monotone hy hne]

/-- The mass below an interior cut in the first lower coordinate is an
alternating sum of full equal-size fibres with the cut inserted as the
new first upper coordinate. Only the finitely many listed fibre masses
need to be finite. -/
theorem equalInitialFibre_measure_firstLower_le_eq_alternating_sum {n : ℕ}
    {μ : Measure (Fin (n+1) → ℝ)} (hμ : μ ≪ volume)
    {I : Set ℝ} (hI : MeasurableSet I) (x : interiorStrictChamber I (n+1))
    {z : ℝ} (hz : z < x.val 0)
    (hFinite : ∀ i : Fin (n+1), μ (equalInitialFibre I (Fin.cons z (i.removeNth x.val))) < ∞) :
    (μ (equalInitialFibre I x.val ∩ {y | y 0 ≤ z})).toReal =
      ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val *
        (μ (equalInitialFibre I (Fin.cons z (i.removeNth x.val)))).toReal := by
  let Row := Fin (n+1) → ℝ
  let A : Set Row := equalInitialFibre I x.val ∩ {y | y 0 ≤ z}
  let B (i : Fin (n+1)) : Set Row := equalInitialFibre I (insertFirstOmit x.val z i)
  have hAm : MeasurableSet A := (measurableSet_equalInitialFibre hI _).inter
    (measurableSet_le (measurable_pi_apply 0) measurable_const)
  have hBm (i : Fin (n+1)) : MeasurableSet (B i) := measurableSet_equalInitialFibre hI _
  have hInj : ∀ᵐ y ∂(volume : Measure Row), Function.Injective y := by
    rw [volume_pi]
    exact ae_injective_tuple volume (n+1)
  have hNo (v : ℝ) : ∀ᵐ y ∂(volume : Measure Row), ∀ i, y i ≠ v := by
    rw [volume_pi]
    exact ae_all_iff.mpr (fun i => Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) i v)
  have hNoX : ∀ᵐ y ∂(volume : Measure Row), ∀ j i, y i ≠ x.val j :=
    ae_all_iff.mpr (fun j => hNo (x.val j))
  have hPoint : (A.indicator (fun _ : Row => (1 : ℝ))) =ᵐ[μ]
      (fun y => ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (B i).indicator (fun _ => 1) y) := by
    apply hμ.ae_le
    filter_upwards [hInj, hNoX, hNo z] with y hInjY hNe hZ
    by_cases hInterior : ∀ i, y i ∈ I
    · by_cases hy : StrictMono y
      · have hMem (v : Row) : y ∈ equalInitialFibre I v ↔ equalInterlaces v y :=
          ⟨fun h => h.1, fun h => ⟨h,hInterior⟩⟩
        simpa only [A, B, Set.indicator_apply, Set.mem_inter_iff, hMem, Set.mem_ofPred_eq] using
          equalInterlaces_truncated_indicator x.property.1 hy hz (fun i j => hNe j i) hZ
      · have hOut (v : Row) : y ∉ equalInitialFibre I v := fun hs =>
          hy ((monotone_equalInterlaces_Y hs.1).strictMono_of_injective hInjY)
        simp [A, B, hOut]
    · have hOut (v : Row) : y ∉ equalInitialFibre I v := fun hs => hInterior hs.2
      simp [A, B, hOut]
  have hInt (i : Fin (n+1)) : Integrable ((B i).indicator (fun _ : Row => (1 : ℝ))) μ :=
    (integrable_indicator_iff (hBm i)).2 (integrableOn_const (hFinite i).ne)
  calc
    (μ A).toReal = ∫ y, A.indicator (fun _ : Row => (1 : ℝ)) y ∂μ :=
      (integral_indicator_one hAm).symm
    _ = ∫ y, ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (B i).indicator (fun _ => 1) y ∂μ :=
      integral_congr_ae hPoint
    _ = ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (μ (B i)).toReal := by
      rw [integral_finsetSum _ (fun i _ => (hInt i).const_mul _)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul]
      exact congrArg ((-1 : ℝ) ^ i.val * ·) (integral_indicator_one (hBm i))

private theorem det_firstAndAdjacentColumns_eq_shift_sub {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (v : Fin (n+1) → ℝ) :
    (firstAndAdjacentColumns A v).det =
      (A + of (fun i (_ : Fin (n+1)) => v i)).det - A.det := by
  let T := adjacentColumnTransform (n := n+1) 1
  let U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := of (fun i _ => v i)
  have hT : T.det = 1 := det_adjacentColumnTransform (by decide)
  have hUpdate (w : Fin (n+1) → ℝ) :
      (A * T).updateCol 0 w = firstAndAdjacentColumns A w := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [firstAndAdjacentColumns]
    · simp [T, firstAndAdjacentColumns, mul_adjacentColumnTransform_apply, precedingIndex_succ]
  have hKeep : (A * T).updateCol 0 (fun i => A i 0) = A * T := by
    have hFirst : (fun i => A i 0) = (fun i => (A * T) i 0) := by
      funext i
      simp [T, mul_adjacentColumnTransform_apply]
    rw [hFirst, Matrix.updateCol_eq_self]
  have hAU : (A + U) * T = (A * T).updateCol 0 ((fun i => A i 0) + v) := by
    rw [hUpdate]
    ext i j
    change ((A + U) * adjacentColumnTransform (n := n+1) 1) i j = _
    rw [mul_adjacentColumnTransform_apply]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [U, firstAndAdjacentColumns]
    · simp [U, firstAndAdjacentColumns, precedingIndex_succ]
  have he := congrArg Matrix.det hAU
  rw [Matrix.det_mul, hT, mul_one, Matrix.det_updateCol_add, hKeep, hUpdate,
    Matrix.det_mul, hT, mul_one] at he
  change _ = (A+U).det - A.det
  linarith only [he]

/-- The alternating omission sum equals the determinant change obtained by
adding the cut-evaluation vector to every starting row. -/
theorem evaluationDeterminant_cutShift_sub_eq_alternating_sum {n : ℕ}
    (g : Fin (n+1) → ℝ → ℝ) (x : Fin (n+1) → ℝ) (z : ℝ) :
    evaluationDeterminant (fun j t => g j t + g j z) x - evaluationDeterminant g x =
      ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * evaluationDeterminant g (Fin.cons z (i.removeNth x)) := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := of (fun i j => g i (x j))
  let v (i : Fin (n+1)) := g i z
  have hA : evaluationDeterminant g x = A.det := by
    change A.transpose.det = A.det
    exact Matrix.det_transpose A
  have hB : evaluationDeterminant (fun j t => g j t + g j z) x =
      (A + of (fun i (_ : Fin (n+1)) => v i)).det := by
    change (A + of (fun i (_ : Fin (n+1)) => v i)).transpose.det = _
    exact Matrix.det_transpose _
  rw [hA, hB, ← det_firstAndAdjacentColumns_eq_shift_sub, det_firstAndAdjacentColumns]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hTranspose : (firstAndOmittedColumns A v i).transpose =
      of (fun j k => g k ((Fin.cons z (i.removeNth x) : Fin (n+1) → ℝ) j)) := by
    ext j k
    refine Fin.cases ?_ (fun r => ?_) j <;> rfl
  rw [evaluationDeterminant, ← hTranspose, Matrix.det_transpose]

/-- Cofactor ratio for a cut in the first lower coordinate, before
clamping the cut to the physical interval. -/
def firstLowerConfluentWronskianRatio {n : ℕ}
    (g : Fin (n+1) → ℝ → ℝ) (x₀ z : ℝ) : ℝ :=
  ((of fun i j : Fin (n+1) => iteratedDeriv i.val (g j) x₀).updateRow 0
    (fun j => g j z)).det / derivativeDeterminant g x₀

private theorem derivativeDeterminant_cutShift_sub {n : ℕ}
    (g : Fin (n+1) → ℝ → ℝ) (x₀ z : ℝ) :
    derivativeDeterminant (fun j t => g j t + g j z) x₀ - derivativeDeterminant g x₀ =
      ((of fun i j : Fin (n+1) => iteratedDeriv i.val (g j) x₀).updateRow 0 (fun j => g j z)).det := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := of (fun i j => iteratedDeriv i.val (g j) x₀)
  have hShift : (of fun i j : Fin (n+1) => iteratedDeriv i.val (fun t => g j t + g j z) x₀) =
      A.updateRow 0 (A 0 + (fun j => g j z)) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [A]
    · have hk : 0 < k.val+1 := Nat.succ_pos _
      have he : (fun t => g j t + g j z) = (fun t => g j z + g j t) := funext fun _ => add_comm _ _
      simp [A, he, iteratedDeriv_const_add hk]
  unfold derivativeDeterminant
  rw [hShift, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  change A.det + (A.updateRow 0 (fun j => g j z)).det - A.det = _
  exact add_sub_cancel_left _ _

/-- The first lower cut ratio converges along the full strict coalescence
filter, with no assumptions on the relative speeds of the gaps. -/
theorem tendsto_evaluationDeterminant_firstLower_cutRatio {n : ℕ}
    {g : Fin (n+1) → ℝ → ℝ} {x₀ : ℝ} (z : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0) :
    Tendsto (fun x => (evaluationDeterminant (fun j t => g j t + g j z) x -
      evaluationDeterminant g x) / evaluationDeterminant g x) (coalescingStarts (n+1) x₀)
      (𝓝 (firstLowerConfluentWronskianRatio g x₀ z)) := by
  let shift (j : Fin (n+1)) (t : ℝ) := g j t + g j z
  have hShift : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (shift j) x₀ :=
    fun j => (hg j).add contDiffAt_const
  have hBase := tendsto_evaluationDeterminant_div_vandermonde hg
  have hCut := tendsto_evaluationDeterminant_div_vandermonde hShift
  have hf := (coalescenceFactorials_pos (n+1)).ne'
  have ht := (hCut.sub hBase).div hBase (div_ne_zero hW hf)
  rw [← sub_div, div_div_div_cancel_right₀ hf] at ht
  change Tendsto _ _ (𝓝 ((derivativeDeterminant (fun j t => g j t + g j z) x₀ -
    derivativeDeterminant g x₀) / derivativeDeterminant g x₀)) at ht
  rw [derivativeDeterminant_cutShift_sub] at ht
  apply ht.congr'
  filter_upwards [eventually_coalescingStarts_strictMono (n := n+1) x₀] with x hx
  change (evaluationDeterminant (fun j t => g j t + g j z) x / vandermonde x -
    evaluationDeterminant g x / vandermonde x) / (evaluationDeterminant g x / vandermonde x) = _
  rw [← sub_div, div_div_div_cancel_right₀ (vandermonde_pos hx).ne']

namespace Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw InterlacingDiffusions.Analysis

variable {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}

local notation "I" => Ioo l u
local notation "Row" => Fin (n+1) → ℝ
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "weak" => {z : Row × Row | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "H" => actualFiniteMixedEqualNormalizer (n := n)
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n)

/-- One absolutely continuous reference measure gives the lower marginals
of all normalized finite mixed equal-size links by restriction to the
actual physical fibre and division by its mass. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_lower_reference
    (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (h : Xi → ℝ≥0∞) (hh : Measurable h) :
    ∃ μ : Measure Row, μ ≪ volume ∧
      (∀ x : Xi, μ (equalInitialFibre I x.val) = H R h x) ∧
      ∀ x : Xi, (Λ R h x).map (fun z : Live => z.val.2) =
        (H R h x)⁻¹ • μ.restrict (equalInitialFibre I x.val) := by
  obtain ⟨hbar,hbarM,hbarH,hNorm⟩ := actualFiniteMixedEqualNormalizer_eq_lintegral R h hh
  let speed := actualPhysicalDualSpeed I a b ((l+u)/2) 1
  let weight (y : Row) := ∏ i, speed (y i)
  have hSpeed : Measurable speed := measurable_actualPhysicalDualSpeed R
    (show (l+u)/2 ∈ I from ⟨by linarith,by linarith⟩) 1
  have hSpeedFin (z : ℝ) : speed z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
  have hW : Measurable weight := Finset.measurable_fun_prod _
    (fun i _ => hSpeed.comp (measurable_pi_apply i))
  let μ := (volume : Measure Row).withDensity (fun y => weight y * hbar y)
  refine ⟨μ,withDensity_absolutelyContinuous _ _,?_,?_⟩
  · intro x
    change (volume.withDensity (fun y => weight y * hbar y)) (equalInitialFibre I x.val) = _
    rw [withDensity_apply _ (measurableSet_equalInitialFibre R.isOpen.measurableSet x.val)]
    exact (hNorm x).symm
  · intro x
    let L₀ := physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed
    let : IsSFiniteKernel L₀ := physicalWeightedFibreKernel_isSFinite R.isOpen
      (isClosed_equalInterlacing (n+1)) hSpeedFin
    let read (z : Live) := z.val.2
    have hRead : Measurable read := measurable_snd.comp measurable_subtype_coe
    let ν : Measure Row := volume.restrict (equalInitialFibre I x.val)
    have hMap : (L₀ x).map read = ν.withDensity weight := by
      have hm := congrArg (Measure.map (Prod.snd : Row × Row → Row))
        (map_physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1))
          hSpeed hSpeedFin x)
      have hLift : Measurable (Prod.mk x.val : Row → Row × Row) := measurable_const.prodMk measurable_id
      change Measure.map Prod.snd (Measure.map Subtype.val (L₀ x)) = _ at hm
      rw [Measure.map_map measurable_snd measurable_subtype_coe, Measure.map_map measurable_snd hLift,
        show (Prod.snd : Row × Row → Row) ∘ Prod.mk x.val = id from rfl, Measure.map_id,
        restrict_physicalLiveYFibre_equal_eq x] at hm
      exact hm
    let d (y : Row) := hbar y / H R h x
    have hd : Measurable d := hbarM.div_const _
    have hDensity : (fun z : Live => h (liveYProjection z) / H R h x) = d ∘ read := by
      funext z
      change h (liveYProjection z) / H R h x = hbar z.val.2 / H R h x
      rw [← hbarH (liveYProjection z)]
      rfl
    have hNormMap : (Λ R h x).map read = ν.withDensity (fun y => weight y * d y) := by
      unfold actualFiniteMixedEqualNormalizedLink
      rw [normalizedLink_apply _ (hh.comp measurable_liveYProjection)]
      change ((L₀ x).withDensity (fun z : Live => h (liveYProjection z) / H R h x)).map read = _
      rw [hDensity, map_withDensity_observable _ _ _ hRead hd, hMap, ← withDensity_mul _ hW hd]
      rfl
    rw [hNormMap]
    change _ = (H R h x)⁻¹ • ((volume : Measure Row).withDensity
      (fun y => weight y * hbar y)).restrict (equalInitialFibre I x.val)
    rw [restrict_withDensity (measurableSet_equalInitialFibre R.isOpen.measurableSet x.val)]
    change _ = (H R h x)⁻¹ • ν.withDensity (weight * hbar)
    rw [← withDensity_smul _ (hW.mul hbarM)]
    congr 1
    funext y
    change weight y * (hbar y / H R h x) = (H R h x)⁻¹ * (weight y * hbar y)
    rw [div_eq_mul_inv]
    ac_rfl

/-- The first lower marginal of the actual normalized finite mixed equal
link has this determinant CDF at all interior cuts below the first upper
coordinate. The denominator is the actual finite positive normalizer. -/
theorem actualFiniteMixedEqualNormalizedLink_firstLower_cdf
    (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hH : ∀ x : Xi, 0 < H R h x ∧ H R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x)
    (x : Xi) {z : ℝ} (hzI : z ∈ I) (hz : z < x.val 0) :
    (((Λ R h x).map (fun p : Live => p.val.2 0)) (Iic z)).toReal =
      (evaluationDeterminant (fun j s => g j s + g j z) x.val -
        evaluationDeterminant g x.val) / evaluationDeterminant g x.val := by
  obtain ⟨μ,hμ,hF,hMap⟩ := exists_actualFiniteMixedEqualNormalizedLink_lower_reference R hlu h hh
  let xc (i : Fin (n+1)) : Xi := ⟨insertFirstOmit x.val z i,
    strictMono_insertFirstOmit x.property.1 hz i, Fin.cases hzI (fun j => x.property.2 (i.succAbove j))⟩
  have hMass (i : Fin (n+1)) : μ (equalInitialFibre I (Fin.cons z (i.removeNth x.val))) = H R h (xc i) :=
    hF (xc i)
  have hSplit := equalInitialFibre_measure_firstLower_le_eq_alternating_sum hμ R.isOpen.measurableSet x hz
    (fun i => (hMass i).symm ▸ (hH (xc i)).2)
  have hPos (y : Xi) : 0 < evaluationDeterminant g y.val :=
    ENNReal.ofReal_pos.mp ((hDet y).symm ▸ (hH y).1)
  have hReal (y : Xi) : (H R h y).toReal = evaluationDeterminant g y.val := by
    rw [← hDet y, ENNReal.toReal_ofReal (hPos y).le]
  have hTruncEq : (μ (equalInitialFibre I x.val ∩ {y | y 0 ≤ z})).toReal =
      evaluationDeterminant (fun j s => g j s + g j z) x.val - evaluationDeterminant g x.val := by
    rw [hSplit, evaluationDeterminant_cutShift_sub_eq_alternating_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hMass i, hReal (xc i)]
    rfl
  let read (p : Live) := p.val.2
  let read₀ (y : Row) := y 0
  have hRead : Measurable read := measurable_snd.comp measurable_subtype_coe
  have hRead₀ : Measurable read₀ := measurable_pi_apply 0
  change (((Λ R h x).map (read₀ ∘ read)) (Iic z)).toReal = _
  rw [← Measure.map_map hRead₀ hRead, hMap x, Measure.map_apply hRead₀ measurableSet_Iic,
    Measure.smul_apply, Measure.restrict_apply (hRead₀ measurableSet_Iic)]
  change ((H R h x)⁻¹ * μ ({y | y 0 ≤ z} ∩ equalInitialFibre I x.val)).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, inter_comm, hTruncEq, hReal x, inv_mul_eq_div]

/-- The actual dual-speed factor has a positive lower bound throughout
the finite physical interior, including points arbitrarily close to the
reflecting endpoint. -/
theorem exists_actualFiniteMixedDualSpeed_lower_bound
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) :
    ∃ m > 0, ∀ x ∈ I, m ≤ (actualPhysicalDualSpeed I a b ((l+u)/2) 1 x).toReal := by
  let c := (l+u)/2
  have hc : c ∈ Icc l u := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  let s := scalarScaleDensity E.diffusion E.drift c 1
  have hCont : ContinuousOn s (Icc l u) :=
    (E.regular.scaleDensity_continuousOn (mem_univ c) 1).mono (subset_univ _)
  obtain ⟨z,hz,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlu.le) hCont
  have hPos (x : ℝ) : 0 < s x := scalarScaleDensity_pos E.diffusion E.drift c zero_lt_one x
  refine ⟨s z,hPos z,fun x hx => ?_⟩
  have hxc : x ∈ Icc l u := Ioo_subset_Icc_self hx
  change s z ≤ (actualPhysicalDualSpeed I a b c 1 x).toReal
  rw [actualPhysicalDualSpeed, indicator_of_mem hx, ← E.scaleDensity_eq hc hxc 1,
    ENNReal.toReal_ofReal (hPos x).le]
  exact hMin hxc

/-- The same original dual speed is uniformly bounded above on the
physical interior. -/
theorem exists_actualFiniteMixedDualSpeed_upper_bound
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) :
    ∃ M > 0, ∀ x ∈ I, (actualPhysicalDualSpeed I a b ((l+u)/2) 1 x).toReal ≤ M := by
  let c := (l+u)/2
  have hc : c ∈ Icc l u := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  let s := scalarScaleDensity E.diffusion E.drift c 1
  have hCont : ContinuousOn s (Icc l u) :=
    (E.regular.scaleDensity_continuousOn (mem_univ c) 1).mono (subset_univ _)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun x hx => ?_⟩
  have hxc : x ∈ Icc l u := Ioo_subset_Icc_self hx
  have hPos : 0 < s x := scalarScaleDensity_pos E.diffusion E.drift c zero_lt_one x
  change (actualPhysicalDualSpeed I a b c 1 x).toReal ≤ max 1 B
  rw [actualPhysicalDualSpeed, indicator_of_mem hx, ← E.scaleDensity_eq hc hxc 1,
    ENNReal.toReal_ofReal hPos.le]
  exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hB x hxc : |s x| ≤ B).trans
    (le_max_right _ _))

end Stochastic.ScalarTwoRegularMixedSiegmundFamily

end InterlacingDiffusions
