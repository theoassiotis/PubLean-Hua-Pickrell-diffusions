module

public import HuaPickrell.MultilevelLocalTimeIto

/-! The tests for the literal local-time window and the square-root contact
test have the same limit at every bounded stop. The difference of their
slopes tends to zero even on the contact set. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
open LaguerreGeneral.Internal

namespace HuaPickrell.ContactLocalTime

private theorem tendstoInMeasure_add_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (hf : TendstoInMeasure μ f atTop a) (hg : TendstoInMeasure μ g atTop b) :
    TendstoInMeasure μ (fun n ω => f n ω + g n ω) atTop (fun ω => a ω + b ω) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have hlim := (hf _ (half_pos hε)).add (hg _ (half_pos hε))
  rw [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
  intro n
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro ω hω
  simp only [mem_union, mem_ofPred_eq] at hω ⊢
  by_contra! h
  exact (not_lt_of_ge hω) ((dist_add_add_le _ _ _ _).trans_lt (by linarith only [h.1, h.2]))

private theorem tendstoInMeasure_finset_sum_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (L : Finset ι) (f : ι → ℕ → Ω → ℝ)
    (hf : ∀ i ∈ L, TendstoInMeasure μ (f i) atTop 0) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ L, f i n ω) atTop 0 := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [not_le.mpr hε]
  | insert i L hi ih =>
    change TendstoInMeasure μ (fun n ω => ∑ j ∈ insert i L, f j n ω) atTop (fun _ => 0)
    simpa only [Finset.sum_insert hi, Pi.zero_apply, zero_add] using
      tendstoInMeasure_add_real (hf i (Finset.mem_insert_self ..))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem integral_slopeDifference_tendsto_zero {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (upper : Bool) (Z A : α → ℝ) (hZ : Measurable Z) (hA : Integrable A ν)
    (hNonneg : ∀ᵐ x ∂ν, 0 ≤ Z x) :
    Tendsto (fun n => ∫ x, slopeDifference upper n (Z x) * A x ∂ν) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => ∫ x, slopeDifference upper n (Z x) * A x ∂ν) atTop
      (𝓝 (∫ _ : α, (0 : ℝ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => 6 * ‖A x‖)
    · intro n
      exact (((continuous_slopeDifference upper n).measurable.comp hZ).aestronglyMeasurable).mul
        hA.aestronglyMeasurable
    · exact hA.norm.const_mul _
    · intro n
      exact Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_slopeDifference_le upper n (Z x)) (norm_nonneg _)
    · exact hNonneg.mono fun x hx => by simpa using (slopeDifference_tendsto upper hx).mul_const (A x)
  simpa using hr

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [DecidableEq ι] in
private theorem stoppedProfileOccupation_aeStronglyMeasurable (S : Data (ι := ι) m μ)
    (c : ι → ℝ) (d : ℝ) (q : Ω → Time)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop Time))) (upper : Bool) (n : ℕ) :
    AEStronglyMeasurable (profileOccupation (fun t ω => trace c d (S.X t ω))
      (fun t ω => quadratic c (S.K t ω)) q upper n) μ := by
  let W := fun z => profile upper n z / width n
  have hW : Continuous W := (continuous_profile upper n).div_const _
  exact stopped_timeIntegral_aestronglyMeasurable S.filtration
    (fun t ω => W (trace c d (S.X t ω)) * quadratic c (S.K t ω))
    (fun t => StronglyMeasurable.aestronglyMeasurable
      ((hW.comp_stronglyMeasurable (((traceCLM c).continuous.comp_stronglyMeasurable
        ((S.hXa t).mono (S.filtration.le t))).sub stronglyMeasurable_const)).mul
      (Finset.stronglyMeasurable_fun_sum _ fun i _ => stronglyMeasurable_const.mul
        (((S.hKa i t).mono (S.filtration.le t)).pow 2))))
    (by
      filter_upwards [S.hXc, ae_all_iff.mpr S.hKc] with ω hx hk
      apply (hW.comp (((traceCLM c).continuous.comp hx).sub continuous_const)).mul
      exact continuous_finsetSum _ fun i _ => continuous_const.mul ((hk i).pow 2)) q hq

omit [DecidableEq ι] in
private theorem stoppedIto_slopeDifference_tendsto_zero (S : Data (ι := ι) m μ)
    (c : ι → ℝ) (d : ℝ) (upper : Bool) (i : ι) (T : Time) (q : Ω → Time)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop Time)))
    (hT : ∀ᵐ ω ∂μ, q ω ≤ T)
    (hNonneg : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, 0 ≤ trace c d (S.X t ω))
    (hOccupation : ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (q ω : ℝ)),
      trace c d (S.X r.toNNReal ω) ≠ 0)
    (J : ℕ → Time → Ω → ℝ)
    (hJ : ∀ n, CanonicalLocalItoSpec (hB := S.hB i) (hBa := S.hBa i) (hind := S.hind i)
      (fun t ω => slopeDifference upper n (trace c d (S.X t ω)) * (c i * S.K t ω i)) (J n)) :
    TendstoInMeasure μ (fun n ω => J n (q ω) ω) atTop 0 := by
  let Z := fun t ω => trace c d (S.X t ω)
  let K := fun t ω => c i * S.K t ω i
  have hZa : StronglyAdapted S.filtration Z := fun t =>
    ((traceCLM c).continuous.comp_stronglyMeasurable (S.hXa t)).sub stronglyMeasurable_const
  have hKa : StronglyAdapted S.filtration K := fun t => stronglyMeasurable_const.mul (S.hKa i t)
  have hZc : ∀ᵐ ω ∂μ, Continuous (fun t => Z t ω) :=
    S.hXc.mono fun _ hx => ((traceCLM c).continuous.comp hx).sub continuous_const
  have hKc : ∀ᵐ ω ∂μ, Continuous (fun t => K t ω) :=
    (S.hKc i).mono fun _ hx => continuous_const.mul hx
  have hqm : Measurable q := by
    simpa only [Function.comp_def, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
      WithTop.measurable_untopA.comp hq.measurable'
  have h := continuousWeight_localIto_stopped_tendsto_zero_of_zero_occupation
    (S.hB i) S.filtration (S.hBa i) (S.hind i) (slopeDifference upper) (continuous_slopeDifference upper)
    Z K hZa hKa hZc hKc 6 T (norm_slopeDifference_le upper)
    (fun _ hx => slopeDifference_tendsto upper hx.le) q hqm hq hT hNonneg hOccupation
  apply h.congr_left
  intro n
  have hEq := scalar_canonicalLocalItoSpec_eq (S.hB i) S.filtration (S.hBa i) (S.hind i)
    (fun t ω => slopeDifference upper n (Z t ω) * K t ω) (J n)
    (adapted_continuousWeight_mul S.filtration _ (continuous_slopeDifference upper) Z K hZa hKa n)
    (ae_continuous_continuousWeight_mul _ (continuous_slopeDifference upper) Z K hZc hKc n) (hJ n)
  exact hEq.mono fun ω he => (he (q ω)).symm

omit [DecidableEq ι] in
private theorem stoppedVariation_slopeDifference_tendsto_zero (S : Data (ι := ι) m μ)
    (c : ι → ℝ) (d : ℝ) (upper : Bool) (ω : Ω) (T : Time)
    (hX : Continuous (fun t => S.X t ω))
    (hA : ∀ i, IntervalIntegrable (fun r => S.a r.toNNReal ω i) volume 0 T)
    (hNonneg : ∀ t ≤ T, 0 ≤ trace c d (S.X t ω)) :
    Tendsto (fun n =>
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        slopeDifference upper n (trace c d (S.X r.toNNReal ω)) * (c i * S.a r.toNNReal ω i)) +
      (∑ i, ((∫ t in Icc (0 : Time) T, slopeDifference upper n (trace c d (S.X t ω)) * c i ∂(S.kL i ω).measure) -
        (∫ t in Icc (0 : Time) T, slopeDifference upper n (trace c d (S.X t ω)) * c i ∂(S.kU i ω).measure))))
      atTop (𝓝 0) := by
  let Z := fun t => trace c d (S.X t ω)
  have hZ : Continuous Z := ((traceCLM c).continuous.comp hX).sub continuous_const
  have hDrift (i : ι) := integral_slopeDifference_tendsto_zero
    (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) upper (Z ∘ Real.toNNReal)
    (fun r => c i * S.a r.toNNReal ω i) (hZ.measurable.comp measurable_real_toNNReal)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hA i)).const_mul (c i))
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hNonneg _
      (Real.toNNReal_le_iff_le_coe.mpr hr.2))
  have hPush (i : ι) (k : StieltjesFunction Time) := by
    let ν := k.measure.restrict (Icc 0 T)
    letI : IsFiniteMeasure ν := ⟨by
      rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Icc]
      exact ENNReal.ofReal_lt_top⟩
    exact integral_slopeDifference_tendsto_zero ν upper Z (fun _ => c i) hZ.measurable
      (integrable_const _) ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hNonneg t ht.2)
  have hD := tendsto_finsetSum Finset.univ fun i _ => hDrift i
  have hP := tendsto_finsetSum Finset.univ fun i _ => (hPush i (S.kL i ω)).sub (hPush i (S.kU i ω))
  simpa only [sub_zero, Finset.sum_const_zero, zero_add, Function.comp_def] using hD.add hP

/-- The actual bracket occupation of each smoothed window has the same
limit as the square-root contact approximation. The proof allows every
signed finite-variation term of the trace, including other regulators. -/
theorem profileOccupation_tendsto_of_contactOccupationApprox (S : Data (ι := ι) m μ)
    (c : ι → ℝ) (d : ℝ) (T : Time) (q : Ω → Time)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop Time)))
    (hT : ∀ᵐ ω ∂μ, q ω ≤ T)
    (hNonneg : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, 0 ≤ trace c d (S.X t ω))
    (hOccupation : ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (q ω : ℝ)),
      trace c d (S.X r.toNNReal ω) ≠ 0)
    (upper : Bool) (L : Ω → ℝ)
    (hL : TendstoInMeasure μ (contactOccupationApprox S c d q) atTop L) :
    TendstoInMeasure μ (fun n => profileOccupation (fun t ω => trace c d (S.X t ω))
      (fun t ω => quadratic c (S.K t ω)) q upper n) atTop L := by
  let A := fun n => profileOccupation (fun t ω => trace c d (S.X t ω))
    (fun t ω => quadratic c (S.K t ω)) q upper n
  let B := contactOccupationApprox S c d q
  choose J hJ hIto using fun n => profileDifference_ito S c d upper n
  have hM := tendstoInMeasure_finset_sum_zero Finset.univ
    (fun i n ω => J n i (q ω) ω) (fun i _ =>
      stoppedIto_slopeDifference_tendsto_zero S c d upper i T q hq hT hNonneg hOccupation
       (fun n => J n i) (fun n => hJ n i))
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    stoppedProfileOccupation_aeStronglyMeasurable S c d q hq upper n)).mpr
  intro ns hns
  obtain ⟨ms, hms, hB⟩ := (hL.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hMlim⟩ := (hM.comp (hns.comp hms).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms ∘ ks, hms.comp hks, ?_⟩
  filter_upwards [hMlim, hB, hNonneg, S.hXc, ae_all_iff.mpr S.ha, ae_all_iff.mpr hIto]
      with ω hωM hωB hn hx ha hi
  let u := ns ∘ ms ∘ ks
  have hu : Tendsto u atTop atTop := (hns.comp (hms.comp hks)).tendsto_atTop
  have hV := (stoppedVariation_slopeDifference_tendsto_zero S c d upper ω (q ω) hx
    (fun i => ha i 0 (q ω)) hn).comp hu
  have hTest := (((differenceTest_tendsto_zero c d upper (S.X (q ω) ω) (hn _ le_rfl)).sub
    (differenceTest_tendsto_zero c d upper (S.X 0 ω) (hn _ bot_le))).comp hu)
  have hLimit := (hωB.comp hks.tendsto_atTop).add
    ((((hωM.add hV).sub hTest)).const_mul 2)
  simp only [Pi.zero_apply, sub_zero, mul_zero, add_zero] at hLimit
  convert hLimit using 1
  funext n
  have h := hi (u n) (q ω)
  change A (u n) ω = _
  change (1 / 2 : ℝ) * (A (u n) ω - B (u n) ω) = _ at h
  dsimp only [u, Function.comp_apply] at h ⊢
  linarith only [h]

end HuaPickrell.ContactLocalTime
