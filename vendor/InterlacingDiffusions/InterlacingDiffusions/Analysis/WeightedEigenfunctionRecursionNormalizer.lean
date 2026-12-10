module

public import InterlacingDiffusions.Analysis.WeightedEigenfunctionRecursion
public import InterlacingDiffusions.Kernel.WeightedFibre

/-! The determinant recursion is the actual nonnegative unequal-fibre
normalizer, with the literal dual speed of the scalar h-transform. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Matrix MeasureTheory Filter
open scoped BigOperators ENNReal Topology ContDiff
namespace InterlacingDiffusions.Analysis

theorem integrableOn_weightedDet_fibre {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) {c : ℝ} (hc : c∈I)
    (m : ℝ → ℝ) (w : Fin n → ℝ → ℝ) (hm : ContinuousOn m I)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i∈I) :
    IntegrableOn (fun y => (∏ i, m (y i))*weightedDet w c y) (fibre x) volume := by
  have hf := weightedSystem_contDiffOn hI hIc hc w hw
  have he (y : Fin n → ℝ) : (∏ i, m (y i))*weightedDet w c y=
      (Matrix.of (fun i j => m (y i)*weightedSystem n w c j (y i))).det :=
    (Matrix.det_mul_column _ _).symm
  simp_rw [he]
  rw [IntegrableOn,fibre,← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  exact integrable_det_rows_pi (fun i : Fin n => volume.restrict (Icc (lower x i) (upper x i)))
    (fun _ j t => m t*weightedSystem n w c j t) (fun i j =>
      ((hm.mul (hf j).continuousOn).mono (hIc.out (hx i.castSucc) (hx i.succ))).integrableOn_compact isCompact_Icc)

/-- The input positive determinant is nonnegative almost everywhere on
its literal weak fibre; ties form a Lebesgue null set. -/
theorem ae_nonneg_weightedDet_fibre {n : ℕ} {I : Set ℝ} (hIc : OrdConnected I)
    (w : Fin n → ℝ → ℝ) (c : ℝ)
    (hOld : ∀ y, StrictMono y → (∀ i, y i∈I) → 0<weightedDet w c y)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i∈I) (hmono : Monotone x) :
    0≤ᵐ[volume.restrict (fibre x)] weightedDet w c := by
  filter_upwards [ae_mem_strictFibre_restrict_volume x] with y hy
  have hyF := strictFibre_subset_fibre x hy
  exact (hOld y (strictMono_of_mem_strictFibre hmono hy)
    (fun i => hIc.out (hx i.castSucc) (hx i.succ) ⟨hyF.1 i,hyF.2 i⟩)).le

/-- The literal nonnegative normalizer is the Bochner fibre integral in
Proposition 3.40, before the external scalar h factors are restored. -/
theorem weightedNormalizer_eq_ofReal_integral {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) {c : ℝ} (hc : c∈I)
    (m : ℝ → ℝ) (w : Fin n → ℝ → ℝ) (hm : ContinuousOn m I)
    (hmpos : ∀ y∈I, 0≤m y)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (hOld : ∀ y, StrictMono y → (∀ i, y i∈I) → 0<weightedDet w c y)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i∈I) (hmono : Monotone x) :
    weightedNormalizer (fun y => ENNReal.ofReal (m y)) (fun y => ENNReal.ofReal (weightedDet w c y)) x=
      ENNReal.ofReal (∫ y in fibre x, (∏ i, m (y i))*weightedDet w c y) := by
  have hnn := ae_nonneg_weightedDet_fibre hIc w c hOld x hx hmono
  have hInt := integrableOn_weightedDet_fibre hI hIc hc m w hm hw x hx
  rw [ofReal_integral_eq_lintegral_ofReal hInt]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_fibre x)] with y hy
    have hp (i : Fin n) : 0≤m (y i) := hmpos _ (hIc.out (hx i.castSucc) (hx i.succ) ⟨hy.1 i,hy.2 i⟩)
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hp i),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hp i)]
  · filter_upwards [ae_restrict_mem (measurableSet_fibre x),hnn] with y hy hdet
    exact mul_nonneg (Finset.prod_nonneg fun i _ =>
      hmpos _ (hIc.out (hx i.castSucc) (hx i.succ) ⟨hy.1 i,hy.2 i⟩)) hdet

/-- The precise nonnegative form of (47), using the actual source
normalizer rather than an existential or supplied integral identity. -/
theorem weightedDet_recursion_normalizer {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) {c : ℝ} (hc : c∈I)
    (h m : ℝ → ℝ) (w : Fin n → ℝ → ℝ) (hh : ∀ x∈I, 0≤h x)
    (hm : ContinuousOn m I) (hmpos : ∀ y∈I, 0≤m y)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (hOld : ∀ y, StrictMono y → (∀ i, y i∈I) → 0<weightedDet w c y)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i∈I) (hmono : Monotone x) :
    ENNReal.ofReal (weightedDet (weightedRecursionWeights h m w) c x)=
      (∏ i, ENNReal.ofReal (h (x i)))*
        weightedNormalizer (fun y => ENNReal.ofReal (m y)) (fun y => ENNReal.ofReal (weightedDet w c y)) x := by
  rw [weightedDet_recursion hI hIc hc h m w hm hw x hx hmono,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hh _ (hx i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hh _ (hx i)),
    weightedNormalizer_eq_ofReal_integral hI hIc hc m w hm hmpos hw hOld x hx hmono]

/-- Proposition 3.40 with the printed h-transformed dual speed h⁻²s′. -/
theorem weightedDet_hTransform_recursion {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) {c : ℝ} (hc : c∈I)
    (h scaleDensity : ℝ → ℝ) (w : Fin n → ℝ → ℝ)
    (hm : ContinuousOn (transformedDualSpeed h scaleDensity) I)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i∈I) (hmono : Monotone x) :
    weightedDet (weightedRecursionWeights h (transformedDualSpeed h scaleDensity) w) c x=
      (∏ i, h (x i))*∫ y in fibre x,
        (∏ i, (h (y i))^(-2 : ℤ)*scaleDensity (y i))*weightedDet w c y :=
  weightedDet_recursion hI hIc hc h (transformedDualSpeed h scaleDensity) w hm hw x hx hmono

end InterlacingDiffusions.Analysis
