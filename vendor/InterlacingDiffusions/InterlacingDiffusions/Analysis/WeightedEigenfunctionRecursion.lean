module

public import InterlacingDiffusions.Analysis.WeightedWronskian
public import InterlacingDiffusions.Analysis.IidVandermonde
public import InterlacingDiffusions.Analysis.ExponentialDeterminant

/-! The literal nested-integral weight update and fibre determinant
identity in Proposition 3.40, arXiv:1607.07182v3, (47)–(51). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Matrix MeasureTheory
open scoped BigOperators Topology ContDiff
namespace InterlacingDiffusions.Analysis

/-- Evaluation determinant (44), with points as rows and functions as columns. -/
def weightedDet {n : ℕ} (w : Fin n → ℝ → ℝ) (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j => weightedSystem n w c j (x i))).det

/-- Only the first weight is multiplied when a common multiplier is
inserted in the old nested-integral system. -/
def mulFirstWeight {n : ℕ} (m : ℝ → ℝ) (w : Fin n → ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun i x => if i.val=0 then m x*w i x else w i x

/-- Source (49)–(51): prefix h, multiply old weight zero by the dual
speed density, and shift the other old weights unchanged. -/
def weightedRecursionWeights {n : ℕ} (h m : ℝ → ℝ) (w : Fin n → ℝ → ℝ) :
    Fin (n+1) → ℝ → ℝ := Fin.cons h (mulFirstWeight m w)

/-- The dual speed density of the scalar h-transform, literally as in (50). -/
def transformedDualSpeed (h scaleDensity : ℝ → ℝ) : ℝ → ℝ :=
  fun x => (h x)^(-2 : ℤ)*scaleDensity x

@[simp] theorem weightedRecursionWeights_zero {n : ℕ} (h m : ℝ → ℝ) (w : Fin n → ℝ → ℝ) :
    weightedRecursionWeights h m w 0=h := rfl

@[simp] theorem weightedRecursionWeights_one {n : ℕ} (h m : ℝ → ℝ) (w : Fin (n+1) → ℝ → ℝ) :
    weightedRecursionWeights h m w (0 : Fin (n+1)).succ=fun x => m x*w 0 x := by
  funext x
  simp [weightedRecursionWeights,mulFirstWeight]

@[simp] theorem weightedRecursionWeights_succ_succ {n : ℕ}
    (h m : ℝ → ℝ) (w : Fin (n+1) → ℝ → ℝ) (i : Fin n) :
    weightedRecursionWeights h m w i.succ.succ=w i.succ := by
  funext x
  simp [weightedRecursionWeights,mulFirstWeight]

theorem weightedSystem_mulFirstWeight {n : ℕ} (m : ℝ → ℝ)
    (w : Fin n → ℝ → ℝ) (c : ℝ) (j : Fin n) (x : ℝ) :
    weightedSystem n (mulFirstWeight m w) c j x=m x*weightedSystem n w c j x := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    have ht : (fun i : Fin n => mulFirstWeight m w i.succ)=(fun i => w i.succ) := by
      funext i y
      simp [mulFirstWeight]
    simp only [weightedSystem,ht,mulFirstWeight,Fin.val_zero,ite_true]
    ring

/-- Formula (47) at the level of its actual individual nested integrals. -/
theorem weightedSystem_recursion {n : ℕ} (h m : ℝ → ℝ) (w : Fin n → ℝ → ℝ)
    (c : ℝ) (j : Fin (n+1)) (x : ℝ) :
    weightedSystem (n+1) (weightedRecursionWeights h m w) c j x=
      h x*primitiveSystem (fun i y => m y*weightedSystem n w c i y) c j x := by
  simp only [weightedSystem,weightedRecursionWeights,Fin.cons_zero,Fin.cons_succ]
  congr 2
  funext i y
  exact weightedSystem_mulFirstWeight m w c i y

/-- Consecutive row subtraction turns the prefixed constant column
into one and zeroes; expansion leaves the interval-increment minor. -/
theorem det_firstColumn_one_consecutive {n : ℕ}
    (f : Fin n → ℝ → ℝ) (x : Fin (n+1) → ℝ) :
    (Matrix.of (fun i => Fin.cons 1 (fun j => f j (x i)))).det=
      (Matrix.of (fun i j : Fin n => f j (x i.succ)-f j (x i.castSucc))).det := by
  let N : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of (fun i => Fin.cons 1 (fun j => f j (x i)))
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Fin.cons (N 0) (fun i j => N i.succ j-N i.castSucc j)
  have hd : N.det=D.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    · intro j; simp [D]
    · intro i j; simp [D]
  change N.det=_
  rw [hd,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [D,N]
  congr 1

/-- Box integration of the literal speed-weighted old determinant. -/
theorem integral_weightedDet_fibre_eq_det {n : ℕ} {I : Set ℝ}
    (hI : OrdConnected I) (m : ℝ → ℝ) (f : Fin n → ℝ → ℝ)
    (hm : ContinuousOn m I) (hf : ∀ j, ContinuousOn (f j) I)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i∈I) :
    (∫ y in fibre x, (∏ i, m (y i))*(Matrix.of (fun i j => f j (y i))).det)=
      (Matrix.of (fun i j => ∫ t in Icc (lower x i) (upper x i), m t*f j t)).det := by
  have he (y : Fin n → ℝ) :
      (∏ i, m (y i))*(Matrix.of (fun i j => f j (y i))).det=
        (Matrix.of (fun i j => m (y i)*f j (y i))).det :=
    (Matrix.det_mul_column (fun i => m (y i)) _).symm
  simp_rw [he]
  rw [fibre,← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  exact integral_det_rows_pi (fun i : Fin n => volume.restrict (Icc (lower x i) (upper x i)))
    (fun _ j t => m t*f j t) (fun i j =>
      ((hm.mul (hf j)).mono (hI.out (hx i.castSucc) (hx i.succ))).integrableOn_compact isCompact_Icc)

/-- The determinant of the prefixed primitives is exactly the fibre
integral; the reference point c disappears by taking consecutive differences. -/
theorem det_primitiveSystem_eq_fibre {n : ℕ} {I : Set ℝ}
    (hI : OrdConnected I) {c : ℝ} (hc : c∈I) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, ContinuousOn (f j) I) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, x i∈I) (hmono : Monotone x) :
    (Matrix.of (fun i j => primitiveSystem f c j (x i))).det=
      ∫ y in fibre x, (Matrix.of (fun i j => f j (y i))).det := by
  have he : Matrix.of (fun i j => primitiveSystem f c j (x i))=
      Matrix.of (fun i => Fin.cons 1 (fun j => ∫ t in c..x i, f j t)) := by
    ext i j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [he,det_firstColumn_one_consecutive (fun j y => ∫ t in c..y, f j t) x]
  have hd (i j : Fin n) : (∫ t in c..x i.succ, f j t)-(∫ t in c..x i.castSucc, f j t)=
      ∫ t in Icc (lower x i) (upper x i), f j t := by
    rw [intervalIntegral.integral_interval_sub_left
      (((hf j).mono (hI.uIcc_subset hc (hx i.succ))).intervalIntegrable)
      (((hf j).mono (hI.uIcc_subset hc (hx i.castSucc))).intervalIntegrable)]
    rw [intervalIntegral.integral_of_le (hmono (Fin.castSucc_le_succ i)),integral_Icc_eq_integral_Ioc]
    rfl
  simp_rw [hd]
  simpa only [one_mul,Finset.prod_const_one] using
    (integral_weightedDet_fibre_eq_det hI (fun _ => 1) f continuousOn_const hf x hx).symm

/-- Proposition 3.40, deterministic identity (47) with the exact
updated weights (49)–(51) and the literal unequal interlacing fibre. -/
theorem weightedDet_recursion {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) {c : ℝ} (hc : c∈I)
    (h m : ℝ → ℝ) (w : Fin n → ℝ → ℝ)
    (hm : ContinuousOn m I) (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i∈I) (hmono : Monotone x) :
    weightedDet (weightedRecursionWeights h m w) c x=
      (∏ i, h (x i))*∫ y in fibre x, (∏ i, m (y i))*weightedDet w c y := by
  have hf := weightedSystem_contDiffOn hI hIc hc w hw
  unfold weightedDet
  simp_rw [weightedSystem_recursion]
  rw [Matrix.det_mul_column]
  congr 1
  calc
    _ = ∫ y in fibre x, (Matrix.of (fun i j => m (y i)*weightedSystem n w c j (y i))).det :=
      det_primitiveSystem_eq_fibre hIc hc (fun j y => m y*weightedSystem n w c j y)
        (fun j => hm.mul (hf j).continuousOn) x hx hmono
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      exact Matrix.det_mul_column _ _

end InterlacingDiffusions.Analysis
