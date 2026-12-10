module

public import InterlacingDiffusions.Analysis.WeightedEigenfunctionRecursion

/-! Positivity and the explicitly required finite-order regularity of
the new source weights. Higher regularity is never inferred from continuity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Matrix MeasureTheory
open scoped BigOperators Topology ContDiff
namespace InterlacingDiffusions.Analysis

/-- The exact updates (49)–(51) preserve positive weights. -/
theorem weightedRecursionWeights_pos {n : ℕ} (h m : ℝ → ℝ) (w : Fin n → ℝ → ℝ)
    (x : ℝ) (hh : 0<h x) (hm : 0<m x) (hw : ∀ i, 0<w i x) :
    ∀ j, 0<weightedRecursionWeights h m w j x := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hh
  · by_cases hi : i.val=0
    · simpa only [weightedRecursionWeights,Fin.cons_succ,mulFirstWeight,hi,ite_true] using mul_pos hm (hw i)
    · simpa only [weightedRecursionWeights,Fin.cons_succ,mulFirstWeight,hi,ite_false] using hw i

/-- The source regularity orders of the updated weights follow when the
new h and speed factors have those actual orders. These are separate
from the weaker continuity assumptions used by the determinant identity. -/
theorem weightedRecursionWeights_contDiffOn {n : ℕ} {I : Set ℝ}
    (h m : ℝ → ℝ) (w : Fin n → ℝ → ℝ)
    (hh : ContDiffOn ℝ n h I) (hm : ContDiffOn ℝ (n-1 : ℕ) m I)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I) :
    ∀ j, ContDiffOn ℝ (n-j.val : ℕ) (weightedRecursionWeights h m w j) I := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using hh
  · by_cases hi : i.val=0
    · have hwi : ContDiffOn ℝ (n-1 : ℕ) (w i) I := by simpa only [hi,Nat.sub_zero] using hw i
      have he : weightedRecursionWeights h m w i.succ=fun x => m x*w i x := by
        funext x; simp [weightedRecursionWeights,mulFirstWeight,hi]
      rw [he]
      simpa only [Fin.val_succ,hi,zero_add] using hm.mul hwi
    · have he : weightedRecursionWeights h m w i.succ=w i := by
        funext x; simp [weightedRecursionWeights,mulFirstWeight,hi]
      rw [he]
      convert hw i using 1
      congr 1
      simp only [Fin.val_succ]
      omega

/-- The updated literal system has the positive Wronskian (46) under
its stated actual smoothness orders, rather than inferred smoothness. -/
theorem weightedRecursionWeights_wronskian_pos {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) {c x : ℝ} (hc : c∈I) (hx : x∈I)
    (h m : ℝ → ℝ) (w : Fin n → ℝ → ℝ)
    (hh : ContDiffOn ℝ n h I) (hm : ContDiffOn ℝ (n-1 : ℕ) m I)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (hhpos : 0<h x) (hmpos : 0<m x) (hwpos : ∀ i, 0<w i x) :
    0<(derivativeMatrix (weightedSystem (n+1) (weightedRecursionWeights h m w) c) x).det := by
  apply weightedSystem_wronskian_pos hI hIc hc hx
    (weightedRecursionWeights h m w)
  · simpa only [Nat.add_sub_cancel] using weightedRecursionWeights_contDiffOn h m w hh hm hw
  · exact weightedRecursionWeights_pos h m w x hhpos hmpos hwpos

end InterlacingDiffusions.Analysis
