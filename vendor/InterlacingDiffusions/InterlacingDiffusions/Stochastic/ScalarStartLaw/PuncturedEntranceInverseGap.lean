module

public import InterlacingDiffusions.Stochastic.PositiveTimeChartMeasurability
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LampertiEntranceReciprocalGap
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! The genuine physical inverse gap on the surviving part of a
continuous positive-time entrance path. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw

/-- A punctured path under the stopped Gaussian entrance domination
has an integrable physical inverse gap through time zero, up to first
chart exit. The observable retains the exact physical coordinates. -/
theorem puncturedEntrance_inverseGap_timeIntegral_bound
    {H : Type*} [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure C(PositiveTime,H)) [IsFiniteMeasure P]
    {n : ℕ} (read : C(H,Fin n → ℝ))
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c : ℝ} (hc : c ∈ I) {l u : ℝ} (hseg : Icc l u ⊆ I)
    {K : ℝ≥0} (hK : LipschitzOnWith K (scalarLampertiPrimitive a c) (Icc l u))
    (fallback : interiorStrictChamber I n)
    {g : (Fin n → ℝ) → Fin n → ℝ}
    (hG : ∀ y : interiorStrictChamber I n, g y.val = (lampertiChamber R hc y).val)
    (x : ℝ) (C : ℝ≥0)
    (hDom : ∀ s : PositiveTime, s.val < 1 →
      ((P.restrict (puncturedChartSurvival read (interiorStrictChamber (Ioo l u) n) s)).map
        (fun p => g (read (p s)))) ≤
        (C : ℝ≥0∞) • (translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x) s).map Subtype.val)
    {T : ℝ} (hT : 0 < T) (hT₁ : T < 1) {i j : Fin n} (hij : i < j) :
    let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) n)
    let W (t : ℝ) (p : C(PositiveTime,H)) := (D t).indicator (fun q =>
      (read (q (positiveTimeOfReal t)) j - read (q (positiveTimeOfReal t)) i)⁻¹) p
    Integrable (fun q : ℝ × C(PositiveTime,H) => W q.1 q.2) ((volume.restrict (Ioc 0 T)).prod P) ∧
      Integrable (fun p => ∫ t in Ioc 0 T, W t p) P ∧
      (∫ p, (∫ t in Ioc 0 T, W t p) ∂P) ≤
        (K : ℝ)*(C : ℝ) * ∫ t in Ioc 0 T,
          brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a c x) t := by
  let Ω := C(PositiveTime,H)
  let J := interiorStrictChamber I n
  let V := interiorStrictChamber (Ioo l u) n
  let D := puncturedChartSurvivalReal read V
  let X (t : ℝ) (p : Ω) := observationIn fallback id (read (p (positiveTimeOfReal t)))
  have hJ : MeasurableSet J := (isOpen_interiorStrictChamber R.isOpen n).measurableSet
  have hV : IsOpen V := isOpen_interiorStrictChamber isOpen_Ioo n
  have hD : MeasurableSet {q : ℝ × Ω | q.2 ∈ D q.1} :=
    measurableSet_puncturedChartSurvivalReal read hV
  have hDm (t : ℝ) : MeasurableSet (D t) := hD.preimage (measurable_const.prodMk measurable_id)
  have hX : Measurable (Function.uncurry X) :=
    (measurable_observationIn hJ fallback measurable_id).comp
      (read.continuous.measurable.comp (measurable_positiveTime_eval.comp
        ((measurable_positiveTimeOfReal.comp measurable_fst).prodMk measurable_snd)))
  have hRead (t : ℝ) (p : Ω) (hp : p ∈ D t) : read (p (positiveTimeOfReal t)) ∈ V :=
    hp.2 _ le_rfl
  have hXVal (t : ℝ) (p : Ω) (hp : p ∈ D t) : (X t p).val = read (p (positiveTimeOfReal t)) := by
    have hVJ : V ⊆ J := fun _ h => ⟨h.1,fun k => hseg (Ioo_subset_Icc_self (h.2 k))⟩
    exact observationIn_coe_of_mem fallback id _ (hVJ (hRead t p hp))
  have hSupport (t : ℝ) (_ : t ∈ Ioc 0 T) :
      ∀ᵐ p ∂P.restrict (D t), ∀ k, (X t p).val k ∈ Icc l u := by
    filter_upwards [ae_restrict_mem (hDm t)] with p hp k
    rw [hXVal t p hp]
    exact Ioo_subset_Icc_self ((hRead t p hp).2 k)
  have hTyped (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ((P.restrict (D t)).map (lampertiChamber R hc ∘ X t)) ≤
        (C : ℝ≥0∞) • translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x)
          ⟨t.toNNReal,Real.toNNReal_pos.mpr ht.1⟩ := by
    let s := positiveTimeOfReal t
    have ht₀ : 0 < t := ht.1
    have hs : s = ⟨t.toNNReal,Real.toNNReal_pos.mpr ht₀⟩ := positiveTimeOfReal_of_pos ht₀
    have hst : s.val < 1 := by
      rw [hs]
      exact (Real.toNNReal_lt_iff_lt_coe ht₀.le).mpr (by
        simpa only [NNReal.coe_one] using ht.2.trans_lt hT₁)
    have hDExact : D t = puncturedChartSurvival read V s := by
      ext p
      exact ⟨fun h => h.2,fun h => ⟨ht.1,h⟩⟩
    let f := lampertiChamber R hc ∘ X t
    have hf : Measurable f := (measurableEmbedding_lampertiChamber R hc).measurable.comp
      (hX.comp (measurable_const.prodMk measurable_id))
    have hEq : (Subtype.val ∘ f) =ᵐ[P.restrict (D t)] fun p => g (read (p s)) := by
      filter_upwards [ae_restrict_mem (hDm t)] with p hp
      change (lampertiChamber R hc (X t p)).val = g (read (p s))
      rw [← hXVal t p hp,hG]
    have hAmb := hDom s hst
    rw [← hDExact, ← Measure.map_congr hEq,
      ← Measure.map_map measurable_subtype_coe hf] at hAmb
    apply Measure.le_iff.mpr
    intro S hS
    let e : StrictY n → Fin n → ℝ := Subtype.val
    have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe (measurableSet_strictChamber n)
    have hImage := he.measurableSet_image.mpr hS
    have h := Measure.le_iff.mp hAmb (e '' S) hImage
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply he.measurable hImage,
      Measure.map_apply he.measurable hImage,he.injective.preimage_image] at h
    have hsLaw := congrArg (translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x)) hs
    rw [hsLaw] at h
    rw [Measure.smul_apply,smul_eq_mul]
    change ((P.restrict (D t)).map f) S ≤ (C : ℝ≥0∞) *
      translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x)
        ⟨t.toNNReal,Real.toNNReal_pos.mpr ht₀⟩ S
    exact h
  have hBound := lampertiEntrance_inverseGap_timeIntegral_bound P R hc hK X hX D hD
    x hT C hij hSupport hTyped
  have hSome (t : ℝ) (p : Ω) :
      (D t).indicator (fun q => ((X t q).val j - (X t q).val i)⁻¹) p =
        (D t).indicator (fun q =>
          (read (q (positiveTimeOfReal t)) j - read (q (positiveTimeOfReal t)) i)⁻¹) p := by
    by_cases hp : p ∈ D t
    · rw [indicator_of_mem hp,indicator_of_mem hp,hXVal t p hp]
    · rw [indicator_of_notMem hp,indicator_of_notMem hp]
  simp only [hSome] at hBound
  dsimp only
  simpa only [D,V] using hBound

end InterlacingDiffusions.Stochastic.ScalarStartLaw
