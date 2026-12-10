module

public import InterlacingDiffusions.Stochastic.LinearTraceHalfContactIto
public import InterlacingDiffusions.Stochastic.HalfContactSlopeItoLimit
public import InterlacingDiffusions.Analysis.ScalarDiffusionUnreflectedTransform

/-! Actual own-contact regulator identified by the smooth curvature of
its affine trace at a bounded stopping time. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.LinearTraceOccupation

private theorem tendstoInMeasure_add_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun n ω => f n ω+g n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have hε₂ : 0 < ε/2 := half_pos hε
  have hlim := (hf _ hε₂).add (hg _ hε₂)
  rw [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
  intro n
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro ω hω
  simp only [mem_ofPred_eq, Pi.zero_apply, dist_zero_right,Real.norm_eq_abs] at hω ⊢
  simp only [mem_union,mem_ofPred_eq]
  by_contra! h
  exact (not_lt_of_ge hω) ((abs_add_le _ _).trans_lt (by linarith only [h.1,h.2]))

private theorem tendstoInMeasure_finsetSum_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (L : Finset ι) (f : ι → ℕ → Ω → ℝ) (hf : ∀ i ∈ L, TendstoInMeasure P (f i) atTop 0) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ L, f i n ω) atTop 0 := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simpa only [Finset.sum_empty,Pi.zero_apply,dist_self,not_le_of_gt hε,Set.ofPred_false,measure_empty]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  | insert i L hi ih =>
    simpa only [Finset.sum_insert hi] using tendstoInMeasure_add_zero
      (hf i (Finset.mem_insert_self ..)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [DecidableEq ι] in
/-- Measurability of the bracket-weighted actual curvature at the stop. -/
theorem Data.curvatureIntegral_aestronglyMeasurable (S : Data (ι := ι) m P)
    (c : ι → ℝ) (d : ℝ) (q : Ω → ℝ≥0)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop ℝ≥0))) (ε : ℝ) (hε : 0 < ε) :
    AEStronglyMeasurable (curvatureIntegral (fun t ω => trace c d (S.X t ω))
      (fun t ω => quadratic c (S.K t ω)) q ε) P := by
  let Z := fun t ω => trace c d (S.X t ω)
  let Q := fun t ω => quadratic c (S.K t ω)
  have hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    S.hXc.mono fun ω h => ((traceCLM c).continuous.comp h).sub continuous_const
  have hQ : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := by
    filter_upwards [ae_all_iff.mpr S.hKc] with ω h
    exact continuous_finsetSum _ fun i _ => continuous_const.mul ((h i).pow 2)
  change AEStronglyMeasurable (fun ω => ∫ r in Ioc (0 : ℝ) (q ω : ℝ),
    softAbsoluteCurvature ε (Z r.toNNReal ω)*Q r.toNNReal ω) P
  refine stopped_timeIntegral_aestronglyMeasurable S.filtration
    (fun t ω => softAbsoluteCurvature ε (Z t ω)*Q t ω) ?_ ?_ q hq
  · intro t
    apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.mul
    · exact (continuous_curvature ε hε).comp_stronglyMeasurable
        (((traceCLM c).continuous.comp_stronglyMeasurable ((S.hXa t).mono (S.filtration.le t))).sub stronglyMeasurable_const)
    · exact Finset.stronglyMeasurable_fun_sum _ fun i _ => stronglyMeasurable_const.mul
        (((S.hKa i t).mono (S.filtration.le t)).pow 2)
  · filter_upwards [hZ,hQ] with ω hz hq
    exact ((continuous_curvature ε hε).comp hz).mul hq

/-- The genuine smooth curvature converges in measure to the selected
signed regulator. Its coefficient determines the orientation of the
trace, and the support conditions apply only to contributing coordinates. -/
theorem Data.curvature_tendsto_selectedPush (S : Data (ι := ι) m P)
    (c : ι → ℝ) (d : ℝ) (T : ℝ≥0) (q : Ω → ℝ≥0)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop ℝ≥0)))
    (hT : ∀ᵐ ω ∂P, q ω ≤ T)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t ≤ q ω, 0 ≤ trace c d (S.X t ω))
    (hOccupation : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (q ω : ℝ)),
      trace c d (S.X r.toNNReal ω) ≠ 0)
    (i : ι) (lower : Bool)
    (hContact : ∀ᵐ ω ∂P,
      (∀ᵐ t ∂((if lower then S.kL else S.kU) i ω).measure.restrict (Icc 0 (q ω)),
        trace c d (S.X t ω) = 0) ∧
      (∀ j, c j ≠ 0 → ¬ (lower = true ∧ j = i) →
        ∀ᵐ t ∂(S.kL j ω).measure.restrict (Icc 0 (q ω)), trace c d (S.X t ω) ≠ 0) ∧
      (∀ j, c j ≠ 0 → ¬ (lower = false ∧ j = i) →
        ∀ᵐ t ∂(S.kU j ω).measure.restrict (Icc 0 (q ω)), trace c d (S.X t ω) ≠ 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (1/2:ℝ)*curvatureIntegral (fun t ω => trace c d (S.X t ω))
      (fun t ω => quadratic c (S.K t ω)) q (1 / (n+1 : ℝ)) ω) atTop
      (fun ω => (if lower then c i else -c i)*((if lower then S.kL else S.kU) i ω) (q ω)) := by
  let ε (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose J hJs hIto using fun n => S.halfContactIto c d (ε n) (hε n)
  have hqM : Measurable q := by
    simpa only [Function.comp_def,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using
      WithTop.measurable_untopA.comp hq.measurable'
  have hJ (n : ℕ) (j : ι) : ∀ᵐ ω ∂P, ∀ t,
      J n j t ω = halfContactTraceIto S c d j n t ω :=
    scalar_canonicalLocalItoSpec_eq (S.hB j) S.filtration (S.hBa j) (S.hind j)
      (halfContactTraceIntegrand S c d j n) (J n j) (adapted_halfContactTraceIntegrand S c d j n)
      (ae_continuous_halfContactTraceIntegrand S c d j n) (hJs n j)
  have hMart (j : ι) : TendstoInMeasure P (fun n ω => J n j (q ω) ω) atTop 0 :=
    (halfContactTraceIto_stopped_tendsto_zero S c d j T q hqM hq hT hNonneg hOccupation).congr_left
      (fun n => (hJ n j).mono fun ω he => (he (q ω)).symm)
  have hSum := tendstoInMeasure_finsetSum_zero Finset.univ (fun j n ω => J n j (q ω) ω) (fun j _ => hMart j)
  have hkC : ∀ᵐ ω ∂P, Continuous ((if lower then S.kL else S.kU) i ω) := by
    cases lower <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact S.hkL i | exact S.hkU i
  have hk₀ : ∀ᵐ ω ∂P, (if lower then S.kL else S.kU) i ω 0 = 0 := by
    cases lower <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact S.hkL0 i | exact S.hkU0 i
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (S.curvatureIntegral_aestronglyMeasurable c d q hq (ε n) (hε n)).const_mul (1/2 : ℝ))).2
  intro ns hns
  obtain ⟨ms,hms,hMartLimit⟩ := (hSum.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hMartLimit,hNonneg,hOccupation,hContact,S.hXc,ae_all_iff.mpr S.ha,hkC,hk₀,
      ae_all_iff.mpr hIto] with ω hm hn ho hC hx ha hc h0 hi
  let D (t : ℝ≥0) := trace c d (S.X t ω)
  have hD : Continuous D := ((traceCLM c).continuous.comp hx).sub continuous_const
  have hAd (j : ι) : IntegrableOn (fun r : ℝ => S.a r.toNNReal ω j) (Ioc 0 (q ω : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (q ω).coe_nonneg).mp (ha j 0 (q ω))
  have hV := halfContactWeight_coordinate_finiteVariation_tendsto D hD.measurable (q ω)
    (fun j r => S.a r.toNNReal ω j) c hAd hn ho (fun j => S.kL j ω) (fun j => S.kU j ω)
    i lower (by cases lower <;> simpa using hc) (by cases lower <;> simpa using h0)
    (by cases lower <;> simpa using hC.1) hC.2.1 hC.2.2
  have ht (t : ℝ≥0) (htq : t ≤ q ω) : Tendsto (fun n => halfContactTest c d (ε n) (S.X t ω)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (halfContactTest_bounds c d (ε n) (hε n) _ (hn t htq)).1)
      (fun n => (halfContactTest_bounds c d (ε n) (hε n) _ (hn t htq)).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hMap := hns.tendsto_atTop.comp hms.tendsto_atTop
  have hEnd := (((ht _ le_rfl).sub (ht 0 bot_le)).comp hMap)
  rw [sub_zero] at hEnd
  have hlim := (hm.add (hV.comp hMap)).sub hEnd
  simp only [Pi.zero_apply,zero_add,sub_zero] at hlim
  convert hlim using 1
  · funext k
    have h := hi (ns (ms k)) (q ω)
    rw [show curvatureIntegral (fun t ω => trace c d (S.X t ω))
      (fun t ω => quadratic c (S.K t ω)) (fun _ => q ω) (ε (ns (ms k))) ω =
      curvatureIntegral (fun t ω => trace c d (S.X t ω))
        (fun t ω => quadratic c (S.K t ω)) q (ε (ns (ms k))) ω from rfl] at h
    dsimp only [halfContactWeight,Function.comp_def,D,ε] at h ⊢
    linarith only [h]
  · cases lower <;> rfl

end InterlacingDiffusions.Stochastic.LinearTraceOccupation
