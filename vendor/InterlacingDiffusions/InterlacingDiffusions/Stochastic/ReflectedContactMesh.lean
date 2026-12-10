module

public import InterlacingDiffusions.Stochastic.ContactWeightItoLimit
public import InterlacingDiffusions.Stochastic.ReflectedWeightedMesh
public import InterlacingDiffusions.Reflection.IntervalPushContactIntegrals
public import InterlacingDiffusions.Stochastic.OneWallGlobalExistenceUpper

/-! Each separate inward push is determined by iterated limits of
weighted mesh sums read from the actual position and its wall. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)
open MatrixBougerol.CanonicalItoLeftSum (randomLeftSum_measurable)
open MatrixBougerol.JointInMeasureConvergence

namespace InterlacingDiffusions.Stochastic

private theorem contactWeight_mul_integral_tendsto
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (D A : S → ℝ) (hD : Measurable D) (hA : Integrable A μ) :
    Tendsto (fun n => ∫ x, contactWeight n (D x) * A x ∂μ) atTop
      (𝓝 (∫ x, (if D x = 0 then 1 else 0) * A x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖A x‖)
  · intro n
    exact (((continuous_contactWeight n).measurable.comp hD).aestronglyMeasurable).mul hA.aestronglyMeasurable
  · exact hA.norm
  · intro n
    exact Eventually.of_forall fun x => by
      rw [norm_mul,Real.norm_of_nonneg (contactWeight_nonneg_le_one n _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (contactWeight_nonneg_le_one n _).2
  · exact Eventually.of_forall fun x => (contactWeight_tendsto (D x)).mul_const (A x)

/-- Zero probability of contact at each strictly positive deterministic
time implies zero contact for Lebesgue time, jointly and pathwise. -/
theorem ae_noContact_product_and_sections
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (D : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hDm : Measurable (fun p : ℝ × Ω => D p.1.toNNReal p.2))
    (hNoContact : ∀ t > 0, ∀ᵐ ω ∂P, D t ω ≠ 0) :
    (∀ᵐ p : ℝ × Ω ∂volume.prod P, p.1 ∈ Ioc (0 : ℝ) T → D p.1.toNNReal p.2 ≠ 0) ∧
    (∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) T), D r.toNNReal ω ≠ 0) := by
  have hSet : MeasurableSet {p : ℝ × Ω | p.1 ∈ Ioc (0 : ℝ) T → D p.1.toNNReal p.2 ≠ 0} := by
    have he :
        {p : ℝ × Ω | p.1 ∈ Ioc (0 : ℝ) T → D p.1.toNNReal p.2 ≠ 0} =
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (T : ℝ))ᶜ ∪ {p : ℝ × Ω | D p.1.toNNReal p.2 = (0 : ℝ)}ᶜ := by
      ext p
      change (_ → _) ↔ (¬ _ ∨ ¬ _)
      tauto
    rw [he]
    exact (measurable_fst measurableSet_Ioc).compl.union (measurableSet_eq_fun hDm measurable_const).compl
  have hTime : ∀ᵐ r ∂(volume : Measure ℝ), ∀ᵐ ω ∂P, r ∈ Ioc (0 : ℝ) T → D r.toNNReal ω ≠ 0 :=
    Eventually.of_forall fun r => by
      by_cases hr : r ∈ Ioc (0 : ℝ) T
      · exact (hNoContact r.toNNReal (Real.toNNReal_pos.mpr hr.1)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ hh => (hr hh).elim
  exact ⟨(Measure.ae_prod_iff_ae_ae hSet).2 hTime,
    ((Measure.ae_ae_comm hSet).1 hTime).mono fun _ h =>
      (ae_restrict_iff' measurableSet_Ioc).2 h⟩

/-- The lower push is the iterated in-probability limit of the contact
mesh sums. The upper push vanishes in this limit because its contact set
is separated from the lower wall. For an upper wall, reverse the signs. -/
theorem exists_reflectedLowerPush_contactMesh_limits
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (X A D K : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hDa : StronglyAdapted ℱ D) (hKa : StronglyAdapted ℱ K)
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω) ∧ kL ω 0 = 0)
    (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hEq : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω) + (kL ω t-kU ω t) +
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω)
    (T : ℝ≥0)
    (hDm : Measurable (fun p : ℝ × Ω => D p.1.toNNReal p.2))
    (hNoContact : ∀ t > 0, ∀ᵐ ω ∂P, D t ω ≠ 0)
    (hLower : ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL ω).measure, D t ω = 0)
    (hUpper : ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU ω).measure, D t ω ≠ 0) :
    ∃ G : ℕ → Ω → ℝ, (∀ n, AEMeasurable (G n) P) ∧
      (∀ n, TendstoInMeasure P (randomLeftSum X (fun t ω => contactWeight n (D t ω)) T)
        atTop (G n)) ∧
      TendstoInMeasure P G atTop (fun ω => kL ω T) := by
  let L (n : ℕ) (t : ℝ≥0) (ω : Ω) := contactWeight n (D t ω)
  have hLa (n : ℕ) : StronglyAdapted ℱ (L n) := fun t =>
    (continuous_contactWeight n).comp_stronglyMeasurable (hDa t)
  have hLc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => L n t ω) :=
    hDc.mono fun _ h => (continuous_contactWeight n).comp h
  let J (n : ℕ) := continuousLocalIto hB ℱ hBa hind (fun t ω => L n t ω * K t ω)
    (adapted_contactWeight_mul ℱ D K hDa hKa n) (ae_continuous_contactWeight_mul D K hDc hKc n)
  let V (n : ℕ) := reflectedWeightedVariation A (L n) kL kU T
  let G (n : ℕ) (ω : Ω) := J n T ω + V n ω
  have hA (ω : Ω) (hω : Continuous (fun t => A t ω)) :
      ∀ s t, IntervalIntegrable (fun r : ℝ => A r.toNNReal ω) volume s t :=
    fun _ _ => (hω.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hG (n : ℕ) : TendstoInMeasure P (randomLeftSum X (L n) T) atTop (G n) :=
    reflectedWeightedLeftSum_tendstoInMeasure hB ℱ hBa hind X A (L n) K hXa (hLa n) hKa
      (hLc n) hKc (hAc.mono hA) kL kU (hkL.mono fun _ h => h.1) hkU hEq T
  have hJa (n : ℕ) : AEStronglyMeasurable (J n T) P :=
    (((continuousLocalIto_spec hB ℱ hBa hind _ _ _).1 T).mono (ℱ.le T)).aestronglyMeasurable
  have hGa (n : ℕ) : AEStronglyMeasurable (G n) P := by
    obtain ⟨φ,_,hφ⟩ := (hG n).exists_seq_tendsto_ae
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (randomLeftSum_measurable ℱ hXa (L n) (hLa n) T (φ i)).aestronglyMeasurable) hφ
  have hVa (n : ℕ) : AEStronglyMeasurable (V n) P := by
    exact ((hGa n).sub (hJa n)).congr (Eventually.of_forall fun ω => add_sub_cancel_left (J n T ω) (V n ω))
  obtain ⟨hProd,hTime⟩ := ae_noContact_product_and_sections P D T hDm hNoContact
  have hJ : TendstoInMeasure P (fun n => J n T) atTop 0 :=
    contactWeight_localIto_tendsto_zero hB ℱ hBa hind D K hDa hKa hDc hKc T hProd
  have hVae : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (kL ω T)) := by
    filter_upwards [hAc,hDc,hkL,hLower,hUpper,hTime] with ω ha hd hkl hlo hup htime
    let μ₀ := volume.restrict (Ioc (0 : ℝ) T)
    let μ₁ := (kL ω).measure.restrict (Icc 0 T)
    let μ₂ := (kU ω).measure.restrict (Icc 0 T)
    have hμ₁ : IsFiniteMeasure μ₁ := ⟨by
      rw [Measure.restrict_apply_univ,StieltjesFunction.measure_Icc]
      exact ENNReal.ofReal_lt_top⟩
    have hμ₂ : IsFiniteMeasure μ₂ := ⟨by
      rw [Measure.restrict_apply_univ,StieltjesFunction.measure_Icc]
      exact ENNReal.ofReal_lt_top⟩
    have ha' : Integrable (fun r : ℝ => A r.toNNReal ω) μ₀ := by
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0:ℝ) ≤ (T:ℝ) from T.coe_nonneg)).1 (hA ω ha 0 T)
    have h0 := contactWeight_mul_integral_tendsto μ₀ (fun r => D r.toNNReal ω) _
      (hd.comp continuous_real_toNNReal).measurable ha'
    have h1 := contactWeight_mul_integral_tendsto μ₁ (fun t => D t ω) (fun _ => (1 : ℝ))
      hd.measurable (integrable_const 1)
    have h2 := contactWeight_mul_integral_tendsto μ₂ (fun t => D t ω) (fun _ => (1 : ℝ))
      hd.measurable (integrable_const 1)
    have he0 : (∫ r, (if D r.toNNReal ω = 0 then 1 else 0) * A r.toNNReal ω ∂μ₀) = 0 := by
      trans ∫ _ : ℝ, (0 : ℝ) ∂μ₀
      swap
      · simp
      apply integral_congr_ae
      filter_upwards [htime] with r hr
      simp only [ite_eq_right hr,zero_mul]
    have he1 : (∫ t, (if D t ω = 0 then 1 else 0) * (1 : ℝ) ∂μ₁) = kL ω T := by
      have hp : (fun t => (if D t ω = 0 then 1 else 0) * (1 : ℝ)) =ᵐ[μ₁] fun _ => 1 :=
        (ae_restrict_of_ae hlo).mono fun t ht => by simp only [ht,ite_true,mul_one]
      rw [integral_congr_ae hp]
      change (∫ t in Icc 0 T, (1 : ℝ) ∂(kL ω).measure) = kL ω T
      rw [setIntegral_const, Reflection.stieltjes_real_Icc_of_zero (kL ω) hkl.1 hkl.2 T,
        smul_eq_mul,mul_one]
    have he2 : (∫ t, (if D t ω = 0 then 1 else 0) * (1 : ℝ) ∂μ₂) = 0 := by
      trans ∫ _ : ℝ≥0, (0 : ℝ) ∂μ₂
      swap
      · simp
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := Icc 0 T) hup] with t ht
      simp only [ite_eq_right ht,zero_mul]
    rw [he0] at h0
    rw [he1] at h1
    rw [he2] at h2
    simpa only [V,reflectedWeightedVariation,L,μ₀,μ₁,μ₂,mul_one,zero_add,sub_zero]
      using h0.add (h1.sub h2)
  have hV := tendstoInMeasure_of_tendsto_ae hVa hVae
  have hBoth := prod_tendstoInMeasure _ _ _ _ hJa hVa hJ hV
  refine ⟨G,fun n => (hGa n).aemeasurable,hG,?_⟩
  simpa only [G,Pi.zero_apply,zero_add] using continuous_comp_tendstoInMeasure _ _
    (fun n => (hJa n).prodMk (hVa n)) hBoth (fun p : ℝ × ℝ => p.1+p.2) (continuous_fst.add continuous_snd)

/-- Negating the position turns the inward upper push into a lower
push and retains the same observed gap and actual Stieltjes measure. -/
theorem exists_reflectedUpperPush_contactMesh_limits
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (X A D K : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hDa : StronglyAdapted ℱ D) (hKa : StronglyAdapted ℱ K)
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω))
    (hkU : ∀ᵐ ω ∂P, Continuous (kU ω) ∧ kU ω 0 = 0)
    (hEq : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω) + (kL ω t-kU ω t) +
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω)
    (T : ℝ≥0)
    (hDm : Measurable (fun p : ℝ × Ω => D p.1.toNNReal p.2))
    (hNoContact : ∀ t > 0, ∀ᵐ ω ∂P, D t ω ≠ 0)
    (hLower : ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL ω).measure, D t ω ≠ 0)
    (hUpper : ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU ω).measure, D t ω = 0) :
    ∃ G : ℕ → Ω → ℝ, (∀ n, AEMeasurable (G n) P) ∧
      (∀ n, TendstoInMeasure P (randomLeftSum (fun t ω => -X t ω)
        (fun t ω => contactWeight n (D t ω)) T) atTop (G n)) ∧
      TendstoInMeasure P G atTop (fun ω => kU ω T) := by
  refine exists_reflectedLowerPush_contactMesh_limits hB ℱ hBa hind
    (fun t ω => -X t ω) (fun t ω => -A t ω) D (fun t ω => -K t ω)
    (fun t => (hXa t).neg) hDa (fun t => (hKa t).neg)
    (hAc.mono fun _ h => h.neg) hDc (hKc.mono fun _ h => h.neg) kU kL hkU hkL ?_
    T hDm hNoContact hUpper hLower
  filter_upwards [hEq,continuousLocalIto_neg (hB := hB) (hBa := hBa) (hind := hind) K hKa hKc]
    with ω he hn t
  rw [integral_neg,hn t]
  linarith only [he t]

end InterlacingDiffusions.Stochastic
