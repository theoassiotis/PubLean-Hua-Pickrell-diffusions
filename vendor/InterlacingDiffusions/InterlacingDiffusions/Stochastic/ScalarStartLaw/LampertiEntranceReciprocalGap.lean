module

public import InterlacingDiffusions.Kernel.LampertiChamberJacobian
public import InterlacingDiffusions.Analysis.BrownianEntranceGapMomentScaling
public import Mathlib.MeasureTheory.Integral.Prod

/-! Transfer a Brownian entrance inverse-gap estimate through a compact
Lamperti chart under a supplied upper bound on the terminal measures. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {n : ℕ}

/-- The compact Lamperti chart has a finite deterministic upper slope. -/
theorem exists_lipschitzOnWith_lampertiPrimitive_Icc
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) {l u : ℝ} (hseg : Icc l u ⊆ I) :
    ∃ K : ℝ≥0, LipschitzOnWith K (scalarLampertiPrimitive a c) (Icc l u) :=
  ((R.lampertiPrimitive_contDiffOn hc).mono hseg).exists_lipschitzOnWith
    (by norm_num) (convex_Icc l u) isCompact_Icc

/-- A physical inverse gap is at most the inverse chart gap times the
upper Lipschitz constant of the Lamperti primitive. -/
theorem inverseGap_le_mul_lampertiInverseGap
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    {l u : ℝ} {K : ℝ≥0} (hK : LipschitzOnWith K (scalarLampertiPrimitive a c) (Icc l u))
    (z : interiorStrictChamber I n) {i j : Fin n} (hij : i < j)
    (hi : z.val i ∈ Icc l u) (hj : z.val j ∈ Icc l u) :
    (z.val j-z.val i)⁻¹ ≤ (K : ℝ) *
      ((lampertiChamber R hc z).val j-(lampertiChamber R hc z).val i)⁻¹ := by
  let v := lampertiChamber R hc z
  have hp : 0 < z.val j-z.val i := sub_pos.mpr (z.property.1 hij)
  have hq : 0 < v.val j-v.val i := sub_pos.mpr (v.property hij)
  have hdist := hK.dist_le_mul _ hj _ hi
  change dist (v.val j) (v.val i) ≤ (K : ℝ) * dist (z.val j) (z.val i) at hdist
  rw [Real.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos hq] at hdist
  change (z.val j-z.val i)⁻¹ ≤ (K : ℝ) * (v.val j-v.val i)⁻¹
  rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ hp hq,one_mul]
  exact hdist

private theorem measurable_chamberInverseGap {n : ℕ} {S : Set (Fin n → ℝ)} (i j : Fin n) :
    Measurable (fun z : S => (z.val j-z.val i)⁻¹) :=
  (((measurable_pi_apply j).comp measurable_subtype_coe).sub
    ((measurable_pi_apply i).comp measurable_subtype_coe)).inv

/-- A chart-supported positive-time law dominated by a constant times
the Brownian entrance has an actual integrable physical inverse gap. -/
theorem lampertiEntrance_inverseGap_bound
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    {l u : ℝ} {K : ℝ≥0} (hK : LipschitzOnWith K (scalarLampertiPrimitive a c) (Icc l u))
    (μ : Measure (interiorStrictChamber I n)) (x : ℝ) (t : PositiveBrownianTime)
    (C : ℝ≥0) {i j : Fin n} (hij : i < j)
    (hSupport : ∀ᵐ z ∂μ, ∀ k, z.val k ∈ Icc l u)
    (hDom : μ.map (lampertiChamber R hc) ≤
      (C : ℝ≥0∞) • translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x) t) :
    Integrable (fun z : interiorStrictChamber I n => (z.val j-z.val i)⁻¹) μ ∧
      (∫ z : interiorStrictChamber I n, (z.val j-z.val i)⁻¹ ∂μ) ≤
        (K : ℝ) * (C : ℝ) * ∫ y : StrictY n, (y.val j-y.val i)⁻¹
          ∂translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x) t := by
  let e := lampertiChamber (n := n) R hc
  let g (y : StrictY n) := (y.val j-y.val i)⁻¹
  let f (z : interiorStrictChamber I n) := (z.val j-z.val i)⁻¹
  let ν := translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x) t
  have hg : Measurable g := measurable_chamberInverseGap i j
  have hf : Measurable f := measurable_chamberInverseGap i j
  have he := (measurableEmbedding_lampertiChamber (n := n) R hc).measurable
  have hν : Integrable g ν := integrable_inverse_gap_translatedBrownianEntranceMeasure i j hij _ t
  have hνC : Integrable g ((C : ℝ≥0∞) • ν) := hν.smul_measure_nnreal
  have hμe := hνC.mono_measure hDom
  have hμ : Integrable (g ∘ e) μ := (integrable_map_measure hg.aestronglyMeasurable he.aemeasurable).mp hμe
  have hPos : ∀ y : StrictY n, 0 ≤ g y := fun y => inv_nonneg.mpr (sub_nonneg.mpr (y.property hij).le)
  have hfPos : ∀ z, 0 ≤ f z := fun z => inv_nonneg.mpr (sub_nonneg.mpr (z.property.1 hij).le)
  have hLe : ∀ᵐ z ∂μ, f z ≤ (K : ℝ) * (g ∘ e) z := hSupport.mono fun z hz =>
    inverseGap_le_mul_lampertiInverseGap R hc hK z hij (hz i) (hz j)
  have hI := hμ.const_mul (K : ℝ)
  have hfI : Integrable f μ := hI.mono_nonneg hf.aestronglyMeasurable (ae_of_all _ hfPos) hLe
  refine ⟨hfI,?_⟩
  change (∫ z, f z ∂μ) ≤ (K : ℝ)*(C : ℝ)*∫ y, g y ∂ν
  calc
    _ ≤ ∫ z, (K : ℝ) * (g ∘ e) z ∂μ := integral_mono_ae hfI hI hLe
    _ = (K : ℝ) * ∫ y, g y ∂μ.map e := by
      rw [integral_const_mul,integral_map he.aemeasurable hg.aestronglyMeasurable]
      rfl
    _ ≤ (K : ℝ) * ∫ y, g y ∂((C : ℝ≥0∞) • ν) := by
      exact mul_le_mul_of_nonneg_left (integral_mono_measure hDom (ae_of_all _ hPos) hνC) K.coe_nonneg
    _ = _ := by
      rw [integral_smul_measure]
      change (K : ℝ) * ((C : ℝ) * ∫ y, g y ∂ν) = _
      exact (mul_assoc _ _ _).symm

/-- If the killed terminal laws of a jointly measurable physical path
obey a uniform chart bound, the inverse gap accumulated before killing
is integrable all the way from the common initial time. -/
theorem lampertiEntrance_inverseGap_timeIntegral_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    {l u : ℝ} {K : ℝ≥0} (hK : LipschitzOnWith K (scalarLampertiPrimitive a c) (Icc l u))
    (X : ℝ → Ω → interiorStrictChamber I n) (hX : Measurable (Function.uncurry X))
    (D : ℝ → Set Ω) (hD : MeasurableSet {q : ℝ × Ω | q.2 ∈ D q.1})
    (x : ℝ) {T : ℝ} (hT : 0 < T) (C : ℝ≥0) {i j : Fin n} (hij : i < j)
    (hSupport : ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂P.restrict (D t), ∀ k, (X t ω).val k ∈ Icc l u)
    (hDom : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T),
      ((P.restrict (D t)).map (lampertiChamber R hc ∘ X t)) ≤
        (C : ℝ≥0∞) • translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x)
          ⟨t.toNNReal,Real.toNNReal_pos.mpr ht.1⟩) :
    Integrable (fun q : ℝ × Ω =>
      (D q.1).indicator (fun w => ((X q.1 w).val j-(X q.1 w).val i)⁻¹) q.2)
      ((volume.restrict (Ioc 0 T)).prod P) ∧
      Integrable (fun ω => ∫ t in Ioc 0 T,
        (D t).indicator (fun w => ((X t w).val j-(X t w).val i)⁻¹) ω) P ∧
      (∫ ω, (∫ t in Ioc 0 T, (D t).indicator
        (fun w => ((X t w).val j-(X t w).val i)⁻¹) ω) ∂P) ≤
        (K : ℝ)*(C : ℝ) * ∫ t in Ioc 0 T,
          brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a c x) t := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let e := lampertiChamber (n := n) R hc
  let f (z : interiorStrictChamber I n) := (z.val j-z.val i)⁻¹
  let g (t : ℝ) := brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a c x) t
  let Y (t : ℝ) (ω : Ω) := (D t).indicator (fun w => f (X t w)) ω
  have hf : Measurable f := measurable_chamberInverseGap i j
  have he := (measurableEmbedding_lampertiChamber (n := n) R hc).measurable
  have hXm (t : ℝ) : Measurable (X t) := hX.comp (measurable_const.prodMk measurable_id)
  have hDm (t : ℝ) : MeasurableSet (D t) := hD.preimage (measurable_const.prodMk measurable_id)
  have hY : Measurable (Function.uncurry Y) := by
    change Measurable (({q : ℝ × Ω | q.2 ∈ D q.1}).indicator (f ∘ Function.uncurry X))
    exact (hf.comp hX).indicator hD
  have hYpos (t : ℝ) (ω : Ω) : 0 ≤ Y t ω :=
    indicator_nonneg (fun w _ => inv_nonneg.mpr (sub_nonneg.mpr ((X t w).property.1 hij).le)) _
  have hTime : ∀ᵐ t ∂ν, Integrable (Y t) P ∧
      (∫ ω, Y t ω ∂P) ≤ (K : ℝ)*(C : ℝ)*g t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    let μ := (P.restrict (D t)).map (X t)
    have hChart : MeasurableSet {z : interiorStrictChamber I n | ∀ k, z.val k ∈ Icc l u} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun k => measurableSet_Icc.preimage
        ((measurable_pi_apply k).comp measurable_subtype_coe)
    have hS : ∀ᵐ z ∂μ, ∀ k, z.val k ∈ Icc l u :=
      (ae_map_iff (hXm t).aemeasurable hChart).mpr (hSupport t ht)
    have ht0 : 0 < t := ht.1
    let s : PositiveBrownianTime := ⟨t.toNNReal,Real.toNNReal_pos.mpr ht0⟩
    have hMapDom : μ.map e ≤ (C : ℝ≥0∞) •
        translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x) s := by
      rw [show μ.map e = ((P.restrict (D t)).map (e ∘ X t)) from Measure.map_map he (hXm t)]
      exact hDom t ht
    have hBound := lampertiEntrance_inverseGap_bound R hc hK μ x s C hij hS hMapDom
    have hInt := (integrable_map_measure hf.aestronglyMeasurable (hXm t).aemeasurable).mp hBound.1
    refine ⟨(integrable_indicator_iff (hDm t)).mpr hInt,?_⟩
    change (∫ ω, (D t).indicator (f ∘ X t) ω ∂P) ≤ _
    rw [integral_indicator (hDm t)]
    change (∫ ω, f (X t ω) ∂P.restrict (D t)) ≤ _
    rw [← integral_map (hXm t).aemeasurable hf.aestronglyMeasurable]
    simpa only [g,brownianEntranceInverseGapExpectation,dite_eq_left ht0] using hBound.2
  have hBg : Integrable (fun t => (K : ℝ)*(C : ℝ)*g t) ν :=
    (integrableOn_brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a c x) hT).const_mul _
  have hProd : Integrable (Function.uncurry Y) (ν.prod P) := by
    apply (integrable_prod_iff hY.aestronglyMeasurable).mpr
    refine ⟨hTime.mono fun _ h => h.1,?_⟩
    apply hBg.mono_nonneg hY.norm.aestronglyMeasurable.integral_prod_right'
      (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _)
    filter_upwards [hTime] with t h
    change (∫ y, ‖Y t y‖ ∂P) ≤ _
    simpa only [Real.norm_of_nonneg (hYpos t _)] using h.2
  refine ⟨hProd,hProd.integral_prod_right,?_⟩
  change (∫ ω, (∫ t, Y t ω ∂ν) ∂P) ≤ (K : ℝ)*(C : ℝ)*∫ t, g t ∂ν
  rw [← integral_integral_swap hProd,← integral_const_mul]
  exact integral_mono_ae hProd.integral_prod_left hBg (hTime.mono fun _ h => h.2)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
