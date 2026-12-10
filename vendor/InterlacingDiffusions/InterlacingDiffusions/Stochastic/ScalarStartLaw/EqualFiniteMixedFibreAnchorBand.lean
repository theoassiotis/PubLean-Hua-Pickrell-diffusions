module

public import InterlacingDiffusions.Analysis.AnchoredDeterminantDerivatives
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFibreBoxDensity
public import Mathlib.GroupTheory.Perm.Fin

/-! Ordered anchor intervals above a band recover the determinant
functions on that band from finite absolutely continuous fibre marginals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory Matrix
open scoped ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions

private theorem exists_separated_anchorIntervals {c u : ℝ} (hcu : c < u) (m : ℕ) :
    ∃ A B : Fin m → ℝ, (∀ i, c < A i ∧ A i < B i ∧ B i < u) ∧
      ∀ ⦃i j⦄, i < j → B i < A j := by
  let v (x : ℝ) := c + ((u-c)/((m:ℝ)*2+1))*x
  have hs : 0 < (u-c)/((m:ℝ)*2+1) := div_pos (sub_pos.mpr hcu) (by positivity)
  have hv : StrictMono v := fun _ _ hab => add_lt_add_right (mul_lt_mul_of_pos_left hab hs) _
  have h0 : v 0 = c := by simp [v]
  have ht : v ((m:ℝ)*2+1) = u := by
    have hden : (m:ℝ)*2+1 ≠ 0 := by positivity
    simp only [v,div_mul_cancel₀ _ hden]
    ring
  refine ⟨fun i => v (2*(i.val:ℝ)+1),fun i => v (2*(i.val:ℝ)+2),?_,?_⟩
  · intro i
    have hi : (i.val:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast i.isLt
    exact ⟨h0 ▸ hv (by positivity),hv (by linarith), ht ▸ hv (by linarith)⟩
  · intro i j hij
    have h : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast hij
    exact hv (by linarith)

private theorem coordinateBoxIoc_cons_mem {n : ℕ} (v : Fin (n+1) → ℝ)
    (a b : ℝ) (A B : Fin n → ℝ) :
    v ∈ coordinateBoxIoc (Fin.cons a A) (Fin.cons b B) ↔
      v 0 ∈ Ioc a b ∧ ∀ k : Fin n, v k.succ ∈ Ioc (A k) (B k) := by
  unfold coordinateBoxIoc
  rw [mem_univ_pi,Fin.forall_fin_succ]
  rfl

private theorem cons_boxes_separated {n : ℕ} {c : ℝ} {A B : Fin (n+1) → ℝ}
    (hA : ∀ i, c < A i) (hsep : ∀ ⦃i j⦄, i < j → B i < A j)
    (i : Fin (n+1)) (s t : ℝ) (ht : t ≤ c) :
    ∀ ⦃j k⦄, j < k →
      (Fin.cons t (i.removeNth B) : Fin (n+1) → ℝ) j <
        (Fin.cons s (i.removeNth A) : Fin (n+1) → ℝ) k := by
  intro j k hjk
  refine Fin.cases ?_ (fun j' => ?_) j hjk
  · intro h
    obtain ⟨k',rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt h)
    simpa only [Fin.cons_zero,Fin.cons_succ,Fin.removeNth_apply] using
      ht.trans_lt (hA (i.succAbove k'))
  · intro h
    obtain ⟨k',rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt (Fin.zero_le j'.succ |>.trans_lt h))
    simpa only [Fin.cons_succ,Fin.removeNth_apply] using
      hsep (i.strictMono_succAbove (Fin.succ_lt_succ_iff.mp h))

private theorem det_updateRow_anchor_box {n : ℕ} (g : Fin (n+1) → ℝ → ℝ)
    (A B : Fin (n+1) → ℝ) (i : Fin (n+1)) (s t : ℝ) :
    ((of fun j k => g k (B j)-g k (A j)).updateRow i (fun k => g k t-g k s)).det =
      (Equiv.Perm.sign i.cycleRange : ℝ) *
        (of fun j k => g k ((Fin.cons t (i.removeNth B) : Fin (n+1) → ℝ) j) -
          g k ((Fin.cons s (i.removeNth A) : Fin (n+1) → ℝ) j)).det := by
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := of fun j k =>
    g k ((Fin.cons t (i.removeNth B) : Fin (n+1) → ℝ) j) -
      g k ((Fin.cons s (i.removeNth A) : Fin (n+1) → ℝ) j)
  have he : (of fun j k => g k (B j)-g k (A j)).updateRow i (fun k => g k t-g k s) =
      D.submatrix i.cycleRange id := by
    ext j k
    refine Fin.succAboveCases i ?_ (fun j => ?_) j
    · simp [D,updateRow_apply]
    · simp [D,updateRow_apply,Fin.succAbove_ne,Fin.removeNth_apply]
  rw [he,det_permute]

/-- Finite genuine fibre masses and their separated rectangle formula
recover integrable primitives on any band below the top endpoint. -/
theorem exists_primitive_of_equalFiniteMixedFibreBoxMeasures {l c u : ℝ}
    (hlc : l < c) (hcu : c < u) {n : ℕ} (g : Fin (n+1) → ℝ → ℝ)
    (μ : Measure (Fin (n+1) → ℝ)) (hac : μ ≪ volume)
    (hspace : ∀ᵐ y ∂μ, y ∈ interiorStrictChamber (Ioo l u) (n+1))
    (hFib : ∀ x : interiorStrictChamber (Ioo l u) (n+1),
      μ (equalInitialFibre (Ioo l u) x.val) ≠ ∞)
    (hBox : ∀ A B : Fin (n+1) → ℝ, (∀ i, A i < B i) →
      (∀ ⦃i j⦄, i < j → B i < A j) →
      (∀ i, A i ∈ Ioo l u) → (∀ i, B i ∈ Ioo l u) →
      0 < μ.real (coordinateBoxIoc A B) ∧
      μ.real (coordinateBoxIoc A B) = (of fun i j => g i (B j)-g i (A j)).det) :
    ∃ f : Fin (n+1) → ℝ → ℝ, (∀ j, Measurable (f j) ∧ Integrable (f j)) ∧
      (∀ s ∈ Ioo l c, ∀ t ∈ Ioo l c, ∀ j, g j t = g j s + ∫ x in s..t, f j x) ∧
      (∀ᵐ x : ℝ, x ∈ Ioo l c → ∀ j, HasDerivAt (g j) (f j x) x) := by
  obtain ⟨A,B,hInterval,hSep⟩ := exists_separated_anchorIntervals hcu (n+1)
  have hAi (i : Fin (n+1)) : A i ∈ Ioo l u :=
    ⟨hlc.trans (hInterval i).1,(hInterval i).2.1.trans (hInterval i).2.2⟩
  have hBi (i : Fin (n+1)) : B i ∈ Ioo l u :=
    ⟨(hAi i).1.trans (hInterval i).2.1,(hInterval i).2.2⟩
  let E : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := of fun j k => g k (B j)-g k (A j)
  have hE : E.det ≠ 0 := by
    have h := hBox A B (fun i => (hInterval i).2.1) hSep hAi hBi
    have hPos : 0 < Eᵀ.det := h.2 ▸ h.1
    rw [det_transpose] at hPos
    exact hPos.ne'
  let lo (i : Fin (n+1)) (s : ℝ) : Fin (n+1) → ℝ := Fin.cons s (i.removeNth A)
  let hi (i : Fin (n+1)) (t : ℝ) : Fin (n+1) → ℝ := Fin.cons t (i.removeNth B)
  let box (i : Fin (n+1)) := coordinateBoxIoc (lo i l) (hi i c)
  have hSep' (i : Fin (n+1)) (s t : ℝ) (ht : t ≤ c) :
      ∀ ⦃j k⦄, j < k → hi i t j < lo i s k :=
    cons_boxes_separated (fun j => (hInterval j).1) hSep i s t ht
  have hLo (i : Fin (n+1)) {s : ℝ} (hs : s ∈ Ioo l u) : ∀ j, lo i s j ∈ Ioo l u :=
    Fin.cases hs (fun j => hAi (i.succAbove j))
  have hHi (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Ioo l u) : ∀ j, hi i t j ∈ Ioo l u :=
    Fin.cases ht (fun j => hBi (i.succAbove j))
  have hAB (i : Fin (n+1)) {s t : ℝ} (hst : s < t) : ∀ j, lo i s j < hi i t j :=
    Fin.cases hst (fun j => (hInterval (i.succAbove j)).2.1)
  have hFinite (i : Fin (n+1)) : μ (box i) ≠ ∞ := by
    have hStrict : StrictMono (hi i c) := fun j k hjk =>
      (hSep' i l c le_rfl hjk).trans ((hAB i hlc) k)
    exact equalInitialFibre_measure_box_ne_top μ hspace (lo i l) (hi i c)
      (hSep' i l c le_rfl) (hFib ⟨hi i c,hStrict,hHi i ⟨hlc,hcu⟩⟩)
  let read (y : Fin (n+1) → ℝ) := y 0
  have hRead : Measurable read := measurable_pi_apply 0
  let marg (i : Fin (n+1)) := (μ.restrict (box i)).map read
  let (i : Fin (n+1)) : IsFiniteMeasure (μ.restrict (box i)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (hFinite i)⟩
  let (i : Fin (n+1)) : IsFiniteMeasure (marg i) :=
    Measure.isFiniteMeasure_map (μ := μ.restrict (box i)) (f := read)
  have hMargAC (i : Fin (n+1)) : marg i ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk (fun s hs hzero => ?_)
    have hv : (volume : Measure (Fin (n+1) → ℝ)) (read ⁻¹' s) = 0 := by
      rw [volume_pi]
      exact Measure.pi_eval_preimage_null _ (i := 0) hzero
    rw [Measure.map_apply hRead hs,Measure.restrict_apply (hRead hs)]
    exact measure_mono_null inter_subset_left (hac hv)
  have hMarg (i : Fin (n+1)) {s t : ℝ} (hs : l < s) (ht : t < c) :
      (marg i).real (Ioc s t) = μ.real (coordinateBoxIoc (lo i s) (hi i t)) := by
    rw [measureReal_def,Measure.map_apply hRead measurableSet_Ioc,Measure.restrict_apply
      (hRead measurableSet_Ioc),measureReal_def]
    congr 2
    ext y
    change (y 0 ∈ Ioc s t ∧ y ∈ coordinateBoxIoc (Fin.cons l (i.removeNth A))
      (Fin.cons c (i.removeNth B))) ↔ _
    rw [coordinateBoxIoc_cons_mem,coordinateBoxIoc_cons_mem]
    constructor
    · exact fun hy => ⟨hy.1,hy.2.2⟩
    · exact fun hy => ⟨hy.1,⟨hs.trans hy.1.1,hy.1.2.trans ht.le⟩,hy.2⟩
  apply exists_integrable_primitive_of_anchoredDeterminantMeasures hlc g E hE
    (fun i => (Equiv.Perm.sign i.cycleRange : ℝ)) marg hMargAC
  intro s hs t ht hst i
  have hb := hBox (lo i s) (hi i t) (hAB i hst) (hSep' i s t ht.2.le)
    (hLo i ⟨hs.1,hs.2.trans hcu⟩) (hHi i ⟨ht.1,ht.2.trans hcu⟩)
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    of fun j k => g k (hi i t j)-g k (lo i s j)
  have hBD : μ.real (coordinateBoxIoc (lo i s) (hi i t)) = D.det :=
    (show _ = Dᵀ.det from hb.2).trans (det_transpose D)
  rw [hMarg i hs.1 ht.2,hBD]
  exact det_updateRow_anchor_box g A B i s t

open Stochastic.ScalarTwoRegularMixedSiegmundFamily in
/-- The actual source normalizer forces the determinant functions to
have integrable derivatives up to the lower endpoint on every band
ending strictly below the upper endpoint. -/
theorem exists_actualFiniteMixedEqual_primitive_on_lowerBand
    {a b : ℝ → ℝ} {l c u : ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (hlc : l < c) (hcu : c < u) {n : ℕ}
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hpos : ∀ y, 0 < h y)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (n+1),
      0 < actualFiniteMixedEqualNormalizer R h x ∧ actualFiniteMixedEqualNormalizer R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (n+1),
      ENNReal.ofReal (evaluationDeterminant g x.val) = actualFiniteMixedEqualNormalizer R h x) :
    ∃ f : Fin (n+1) → ℝ → ℝ, (∀ j, Measurable (f j) ∧ Integrable (f j)) ∧
      (∀ s ∈ Ioo l c, ∀ t ∈ Ioo l c, ∀ j, g j t = g j s + ∫ x in s..t, f j x) ∧
      (∀ᵐ x : ℝ, x ∈ Ioo l c → ∀ j, HasDerivAt (g j) (f j x) x) := by
  obtain ⟨μ,hac,hspace,hFib,hBox⟩ := exists_equalFiniteMixedNormalizer_positive_box_measure
    R (hlc.trans hcu) h hh hpos hH g hDet
  apply exists_primitive_of_equalFiniteMixedFibreBoxMeasures hlc hcu g μ hac hspace
    (fun x => (hFib x).trans_ne (hH x).2.ne)
  intro A B hab hsep hA hB
  exact (hBox A B hab hsep hA hB).2

end InterlacingDiffusions
