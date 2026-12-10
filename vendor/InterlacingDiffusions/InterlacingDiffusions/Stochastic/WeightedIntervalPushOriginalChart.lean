module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushActualUncapped
public import InterlacingDiffusions.Stochastic.WeightedIntervalPushStageLimit
public import InterlacingDiffusions.Stochastic.WeightedIntervalPushOccupation

/-! Physical push estimate on the original strict-row basis, stopped by a
fixed chart of its continuous horizon observation. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

section FixedChartStages

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → ι → ℝ}
  (A : ℕ → TwoLevelPhysicalPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU)

local notation "J" => (ι ⊕ Fin (n+1))
local notation "B" => Sum.elim XB YB
local notation "Pair" => ((ι → ℝ) × (Fin (n+1) → ℝ))
local notation "φ" => scalarLampertiPrimitive a c

set_option maxHeartbeats 3500000 in
/-- A physical chart-majorant of the exact weighted interval test controls
each actual stopped physical push. The weight and Brownian increments
remain on the original filtration. Auxiliary chart-stage clocks are removed
under terminal survival. -/
theorem lintegral_middle_stoppedChartPush_le_of_stages
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hcross : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
    (hjoint : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω))
        inferInstance) (ℱ s) P)
    (D : ℝ≥0 → Ω → ℝ) (hDM : Martingale D ℱ P) (hDp : IsStronglyProgressive ℱ D)
    (hD0 : D 0 =ᵐ[P] 1)
    (T M : ℝ≥0) (hTM : T ≤ M) (hDM₀ : 0 ≤ᵐ[P] D M)
    (Q : Measure Ω) (hQ : Q = P.withDensity (fun ω => ENNReal.ofReal (D M ω)))
    (p : Ω → C(ℝ≥0,Pair)) (hp : Measurable p)
    (hRead : ∀ᵐ ω ∂Q, ∀ t ≤ T, p ω t = Z t ω)
    (L U : ℝ) (hLU : L ≤ U) (hSeg : Icc L U ⊆ I)
    (s : ℕ → Ω → ℝ≥0)
    (hStop : ∀ j, IsStoppingTime ℱ (fun ω => (s j ω : WithTop ℝ≥0)))
    (hStageCut : ∀ j ω, s j ω ≤ (A j).clock ω ∧ s j ω ≤ T)
    (hStageChart : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ s j ω, 0 ≤ jointIntervalChartSensor L U (Z t ω))
    (hStageExit : ∀ j, ∀ᵐ ω ∂Q, s j ω ≤ continuousChartExit (jointIntervalChartSensor L U) T (p ω))
    (hEventually : ∀ᵐ ω ∂Q, ∀ᶠ j in atTop,
      s j ω = continuousChartExit (jointIntervalChartSensor L U) T (p ω))
    (i : ι) {l r : Fin (n+1)} (hlr : l < r)
    (hLower : w.lower i = some l) (hUpper : w.upper i = some r)
    (g : ℝ → ℝ) (H : (Fin (n+1) → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H)
    (rate h₀ : ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hInitialGap : ∀ᵐ ω ∂P, ε ≤ φ ((Z 0 ω).2 r) - φ ((Z 0 ω).2 l))
    (m₀ : ℝ) (hm : 0 < m₀) (hSlope : ∀ x ∈ Icc L U, m₀ ≤ scalarLampertiSlope a x)
    (cost : Pair → ℝ) (hCost : Measurable cost) (hCost₀ : ∀ q, 0 ≤ cost q)
    (hLocal : ∀ (j : ℕ) (S : TwoLevelLampertiStageData (A j)) (s : Ω → ℝ≥0),
      (∀ ω, s ω ≤ (A j).clock ω) →
      (∀ᵐ ω ∂P, ∀ t ≤ s ω, 0 ≤ jointIntervalChartSensor L U (Z t ω)) →
      ∀ᵐ ω ∂P, ∀ t ≤ s ω,
        let W := lowerDiscountWeight (X := ι) g H rate h₀
        let v := timeSpaceState S.path t ω
        W v = D t ω ∧ 0 < W v ∧ unitItoGenerator (S.drift t ω) W v = 0 ∧
          ContinuousAt (fun u => D u ω) t ∧
          unitMiddlePushCost i l r S.path (unitDensityShiftedDrift W S.drift S.path) t ω ≤ cost (Z t ω))
    (lower : Bool) :
    let stop (ω : Ω) := continuousChartExit (jointIntervalChartSensor L U) T (p ω)
    let F (ω : Ω) := ENNReal.ofReal (if lower then pL (stop ω) ω i-pL 0 ω i
      else pU (stop ω) ω i-pU 0 ω i)
    let Cst := ENNReal.ofReal (m₀⁻¹ * ((φ U - φ L) / 4))
    (∫⁻ ω, F ω ∂Q) ≤ Cst + ENNReal.ofReal m₀⁻¹ *
      ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) (stop ω : ℝ), ENNReal.ofReal (cost (p ω t.toNNReal))) ∂Q := by
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor L U
  let stop (ω : Ω) := continuousChartExit sensor T (p ω)
  let W := lowerDiscountWeight (X := ι) g H rate h₀
  let d := φ U - φ L
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (T : ℝ))
  let Cprod (q : ℝ × Ω) := (Ioo (0 : ℝ) (stop q.2 : ℝ)).indicator
    (fun t => cost (p q.2 t.toNNReal)) q.1
  let Occ (ω : Ω) := ∫⁻ t in Ioo (0 : ℝ) (stop ω : ℝ), ENNReal.ofReal (cost (p ω t.toNNReal))
  have hQabs : Q ≪ P := hQ.symm ▸ withDensity_absolutelyContinuous _ _
  have : IsProbabilityMeasure Q := by
    rw [hQ]
    exact isProbabilityMeasure_terminalMartingaleDensity hDM M hDM₀ (by
      rw [integral_congr_ae hD0]
      simp)
  have hStopMeas : Measurable stop := (measurable_continuousChartExit sensor T).comp hp
  have hProductMeas : Measurable Cprod := by
    have hA : MeasurableSet {q : ℝ × Ω | q.1 ∈ Ioo (0 : ℝ) (stop q.2 : ℝ)} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst
          (NNReal.continuous_coe.measurable.comp (hStopMeas.comp measurable_snd)))
    have hEval : Measurable (fun q : ℝ × Ω => p q.2 q.1.toNNReal) :=
      continuous_eval.measurable.comp ((hp.comp measurable_snd).prodMk
        (continuous_real_toNNReal.measurable.comp measurable_fst))
    exact (hCost.comp hEval).indicator hA
  have hProductNonneg (q : ℝ × Ω) : 0 ≤ Cprod q := by
    by_cases hq : q.1 ∈ Ioo (0 : ℝ) (stop q.2 : ℝ) <;> simp [Cprod,hq,hCost₀]
  have hProductIntegral :
      (∫⁻ q, ENNReal.ofReal (Cprod q) ∂μ.prod Q) = ∫⁻ ω, Occ ω ∂Q := by
    rw [lintegral_prod_symm _ hProductMeas.ennreal_ofReal.aemeasurable]
    apply lintegral_congr
    intro ω
    have he (t : ℝ) : ENNReal.ofReal (Cprod (t,ω)) =
        (Ioo 0 (stop ω : ℝ)).indicator (fun u => ENNReal.ofReal (cost (p ω u.toNNReal))) t := by
      by_cases ht : t ∈ Ioo (0 : ℝ) (stop ω : ℝ) <;> simp [Cprod,ht]
    have hsub : Ioo (0 : ℝ) (stop ω : ℝ) ⊆ Ioc 0 (T : ℝ) := fun _ ht =>
      ⟨ht.1,ht.2.le.trans (continuousChartExit_le sensor T (p ω))⟩
    simp only [he,lintegral_indicator measurableSet_Ioo,μ,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr hsub,Occ]
  by_cases hInf : (∫⁻ ω, Occ ω ∂Q) = ∞
  · have hFactor : ENNReal.ofReal m₀⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne'
    change _ ≤ _ + ENNReal.ofReal m₀⁻¹ * (∫⁻ ω, Occ ω ∂Q)
    simp [hInf,hFactor]
  have hProductI : Integrable Cprod (μ.prod Q) :=
    ⟨hProductMeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ hProductNonneg)).mpr (hProductIntegral ▸ lt_top_iff_ne_top.mpr hInf)⟩
  have hProductReal := ofReal_integral_eq_lintegral_ofReal hProductI (ae_of_all _ hProductNonneg)
  rw [hProductIntegral] at hProductReal
  have hMono := (R.lampertiPrimitive_strictMonoOn hc).monotoneOn
  have hd : 0 ≤ d :=
    sub_nonneg.mpr (hMono (hSeg ⟨le_rfl,hLU⟩) (hSeg ⟨hLU,le_rfl⟩) hLU)
  let Cb : ℝ := m₀⁻¹ * (d / 4 + ∫ q, Cprod q ∂μ.prod Q)
  have hStage (j : ℕ) (s : Ω → ℝ≥0)
      (hσ : IsStoppingTime ℱ (fun ω => (s ω : WithTop ℝ≥0)))
      (hσκ : ∀ ω, s ω ≤ (A j).clock ω) (hσT : ∀ ω, s ω ≤ T)
      (hσChart : ∀ᵐ ω ∂P, ∀ t ≤ s ω, 0 ≤ sensor (Z t ω))
      (hσExit : ∀ᵐ ω ∂Q, s ω ≤ stop ω) :
      Integrable (fun ω => (pL (s ω) ω i-pL 0 ω i) + (pU (s ω) ω i-pU 0 ω i)) Q ∧
      (∫ ω, ((pL (s ω) ω i-pL 0 ω i) + (pU (s ω) ω i-pU 0 ω i)) ∂Q) ≤ Cb := by
    obtain ⟨S⟩ := (A j).exists_lampertiPrefixData R hc (fun N _ => hNull N)
    let γ := unitDensityShiftedDrift W S.drift S.path
    let cst (t : ℝ) (ω : Ω) := unitMiddlePushCost i l r S.path γ t.toNNReal ω
    have hdW := hLocal j S s hσκ hσChart
    have hA : ∀ᵐ ω ∂P, ∀ t ≤ s ω, (∀ k, (Z t ω).1 k ∈ Icc L U) ∧
        (∀ k, (Z t ω).2 k ∈ Icc L U) := by
      filter_upwards [hσChart] with ω hω t ht
      exact (jointIntervalChartSensor_nonneg_iff L U (Z t ω)).mp (hω t ht)
    have hWidth : ∀ᵐ ω ∂P, ∀ t ≤ s ω,
        S.path t ω (.inr r) - S.path t ω (.inr l) ≤ d := by
      filter_upwards [hA,S.physical_path] with ω hAω hP t ht
      rw [hP t (ht.trans (hσκ ω))]
      have hY := (hAω t ht).2
      exact sub_le_sub (hMono (hSeg (hY r)) (hSeg ⟨hLU,le_rfl⟩) (hY r).2)
        (hMono (hSeg ⟨le_rfl,hLU⟩) (hSeg (hY l)) (hY l).1)
    have hSlope' : ∀ᵐ ω ∂P, ∀ t ≤ s ω, ∀ k, m₀ ≤ scalarLampertiSlope a ((Z t ω).1 k) :=
      hA.mono fun _ hω t ht k => hSlope _ ((hω t ht).1 k)
    have hStart : ∀ᵐ ω ∂P, ε ≤ S.path 0 ω (.inr r) - S.path 0 ω (.inr l) ∧
        ε ≤ W (timeSpaceState S.path 0 ω) := by
      filter_upwards [hInitialGap,S.physical_path,hdW,hD0] with ω hG hP hWω hDω
      refine ⟨by simpa only [hP 0 zero_le,Sum.elim_inr] using hG,?_⟩
      change ε ≤ lowerDiscountWeight g H rate h₀ (timeSpaceState S.path 0 ω)
      rw [(hWω 0 zero_le).1,hDω]
      exact hε1
    have hcostP := unitMiddlePushCost_stronglyProgressive i l r hlr.ne S.path_progressive
      (unitDensityShiftedDrift_stronglyProgressive S.drift_progressive S.path_progressive
        (contDiff_lowerDiscountWeight hg hH rate h₀))
    have hcostM : Measurable (Function.uncurry cst) :=
      (measurable_uncurry_of_stronglyProgressive hcostP).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
    have hσm : Measurable s := by
      have ht := hσ.measurable_of_le (i := T) (fun ω => WithTop.coe_le_coe.mpr (hσT ω))
      exact ht.untopA.mono (ℱ.le T) le_rfl
    have hDom : ∀ᵐ ω ∂Q, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (s ω : ℝ)),
        0 ≤ cst t ω ∧ cst t ω ≤ Cprod (t,ω) := by
      filter_upwards [hQabs.ae_le hdW,hRead,hσExit,hQabs.ae_le S.lower_strict]
        with ω hω hP hExit hStrict
      have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (s ω : ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hn] with t ht hne
      have hts : t.toNNReal ≤ s ω := Real.toNNReal_le_iff_le_coe.mpr ht.2
      have hbefore : t ∈ Ioo (0 : ℝ) (stop ω : ℝ) :=
        ⟨ht.1,(lt_of_le_of_ne ht.2 hne).trans_le hExit⟩
      have hgap : 0 < S.path t.toNNReal ω (.inr r)-S.path t.toNNReal ω (.inr l) :=
        sub_pos.mpr (hStrict _ (hts.trans (hσκ ω)) hlr)
      refine ⟨add_nonneg (div_nonneg (by norm_num) hgap.le) (by positivity),?_⟩
      simpa only [Cprod,indicator_of_mem hbefore,hP _ (hts.trans (hσT ω))] using
        (hω _ hts).2.2.2.2
    obtain ⟨hOcc,hOccLe⟩ := integrable_stopped_occupation_le_of_majorant
      Q s hσm T hσT cst hcostM Cprod hProductMeas hProductNonneg hProductI hDom
    obtain ⟨hI,hBnd⟩ := S.integral_middle_physicalPush_bound R hc hNull hcross hjoint
      s hσ M (fun ω => (hσT ω).trans hTM) (ae_of_all _ hσκ) i hlr hLower hUpper D hDM hDp hDM₀
      (hdW.mono fun ω he => (he (s ω) le_rfl).2.2.2.1.continuousWithinAt)
      g H hg hH rate h₀
      (hdW.mono fun _ he t ht => (he t ht).1)
      (hdW.mono fun _ he t ht => (he t ht).2.1)
      (hdW.mono fun _ he t ht => (he t ht).2.2.1)
      ε hε hStart d hWidth m₀ hm hSlope' (hQ ▸ hOcc)
    refine ⟨hQ.symm ▸ hI,?_⟩
    rw [← hQ] at hBnd
    have hC0 : (∫ _ω : Ω, d / 4 ∂Q) = d / 4 := by simp
    rw [hC0] at hBnd
    exact hBnd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hOccLe) (inv_nonneg.mpr hm.le))
  let totalAt (q : Ω → ℝ≥0) (ω : Ω) := (pL (q ω) ω i-pL 0 ω i) + (pU (q ω) ω i-pU 0 ω i)
  have hStageBound (j : ℕ) : Integrable (totalAt (s j)) Q ∧ (∫ ω, totalAt (s j) ω ∂Q) ≤ Cb :=
    hStage j (s j) (hStop j) (fun ω => (hStageCut j ω).1) (fun ω => (hStageCut j ω).2)
      (hStageChart j) (hStageExit j)
  have hStageNonneg : ∀ᵐ ω ∂Q, ∀ j,
      0 ≤ pL (s j ω) ω i-pL 0 ω i ∧ 0 ≤ pU (s j ω) ω i-pU 0 ω i := by
    apply hQabs.ae_le
    filter_upwards [ae_all_iff.mpr fun j => (A j).upper_eq] with ω he j
    have hEnd := he j (s j ω) (hStageCut j ω).1 i
    have hZero := he j 0 zero_le i
    rw [← hEnd.2.1,← hEnd.2.2,← hZero.2.1,← hZero.2.2]
    exact ⟨sub_nonneg.mpr (((A j).upperEquation i).lowerPush ω |>.mono zero_le),
      sub_nonneg.mpr (((A j).upperEquation i).upperPush ω |>.mono zero_le)⟩
  have hFinalNonneg : ∀ᵐ ω ∂Q, 0 ≤ pL (stop ω) ω i-pL 0 ω i ∧ 0 ≤ pU (stop ω) ω i-pU 0 ω i := by
    filter_upwards [hEventually,hStageNonneg] with ω he hn
    obtain ⟨j,hj⟩ := he.exists
    simpa only [hj] using hn j
  have hL := hFinalNonneg.mono fun _ h => h.1
  have hU := hFinalNonneg.mono fun _ h => h.2
  have hTotalNonneg (j : ℕ) : 0 ≤ᵐ[Q] totalAt (s j) :=
    hStageNonneg.mono fun _ h => add_nonneg (h j).1 (h j).2
  have hLim : ∀ᵐ ω ∂Q, Tendsto (fun j => totalAt (s j) ω) atTop (𝓝 (totalAt stop ω)) := by
    filter_upwards [hEventually] with ω he
    exact tendsto_const_nhds.congr' (he.mono fun j hj => by simp only [totalAt,hj,stop,sensor])
  obtain ⟨hI,hBnd⟩ := integrable_nonneg_limit_of_integral_le
    (fun j => (hStageBound j).1) hTotalNonneg hLim (fun j => (hStageBound j).2)
  let total := totalAt stop
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (total ω) ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [hL,hU] with ω hLω hUω
      apply ENNReal.ofReal_le_ofReal
      cases lower
      · exact le_add_of_nonneg_left hLω
      · exact le_add_of_nonneg_right hUω
    _ = ENNReal.ofReal (∫ ω, total ω ∂Q) :=
      (ofReal_integral_eq_lintegral_ofReal hI (by
        filter_upwards [hL,hU] with ω hl hu
        exact add_nonneg hl hu)).symm
    _ ≤ ENNReal.ofReal Cb := ENNReal.ofReal_le_ofReal hBnd
    _ = _ := by
      have hA : 0 ≤ d / 4 := div_nonneg hd (by norm_num)
      have hB : 0 ≤ ∫ q, Cprod q ∂μ.prod Q := integral_nonneg hProductNonneg
      dsimp only [Cb]
      rw [mul_add,ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hm.le) hA)
        (mul_nonneg (inv_nonneg.mpr hm.le) hB),
        ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),
        ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),hProductReal]

end FixedChartStages

section LifetimeExhaustion

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → ι → ℝ} {τ : Ω → WithTop ℝ≥0}
  (A : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU τ)

local notation "J" => (ι ⊕ Fin (n+1))
local notation "B" => Sum.elim XB YB
local notation "Pair" => ((ι → ℝ) × (Fin (n+1) → ℝ))
local notation "φ" => scalarLampertiPrimitive a c

set_option maxHeartbeats 3500000 in
/-- A physical chart-majorant of the exact weighted interval test controls
each actual stopped physical push. The weight and Brownian increments
remain on the original filtration. Auxiliary chart-stage clocks are removed
under terminal survival. -/
theorem TwoLevelInteriorPrefixData.lintegral_middle_stoppedChartPush_le
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hcross : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
    (hjoint : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω))
        inferInstance) (ℱ s) P)
    (D : ℝ≥0 → Ω → ℝ) (hDM : Martingale D ℱ P) (hDp : IsStronglyProgressive ℱ D)
    (hD0 : D 0 =ᵐ[P] 1)
    (T M : ℝ≥0) (hTM : T ≤ M) (hDM₀ : 0 ≤ᵐ[P] D M)
    (Q : Measure Ω) (hQ : Q = P.withDensity (fun ω => ENNReal.ofReal (D M ω)))
    (hAlive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω)
    (p : Ω → C(ℝ≥0,Pair)) (hp : Measurable p)
    (hRead : ∀ᵐ ω ∂Q, ∀ t ≤ T, p ω t = Z t ω)
    (L U : ℝ) (hLU : L ≤ U) (hSeg : Icc L U ⊆ I)
    (hInitChart : ∀ᵐ ω ∂P, 0 ≤ jointIntervalChartSensor L U (Z 0 ω))
    (i : ι) {l r : Fin (n+1)} (hlr : l < r)
    (hLower : w.lower i = some l) (hUpper : w.upper i = some r)
    (g : ℝ → ℝ) (H : (Fin (n+1) → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H)
    (rate h₀ : ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hInitialGap : ∀ᵐ ω ∂P, ε ≤ φ ((Z 0 ω).2 r) - φ ((Z 0 ω).2 l))
    (m₀ : ℝ) (hm : 0 < m₀) (hSlope : ∀ x ∈ Icc L U, m₀ ≤ scalarLampertiSlope a x)
    (cost : Pair → ℝ) (hCost : Measurable cost) (hCost₀ : ∀ q, 0 ≤ cost q)
    (hLocal : ∀ (j : ℕ) (S : TwoLevelLampertiPrefixData A j) (s : Ω → ℝ≥0),
      (∀ ω, s ω ≤ A.clock j ω) →
      (∀ᵐ ω ∂P, ∀ t ≤ s ω, 0 ≤ jointIntervalChartSensor L U (Z t ω)) →
      ∀ᵐ ω ∂P, ∀ t ≤ s ω,
        let W := lowerDiscountWeight (X := ι) g H rate h₀
        let v := timeSpaceState S.path t ω
        W v = D t ω ∧ 0 < W v ∧ unitItoGenerator (S.drift t ω) W v = 0 ∧
          ContinuousAt (fun u => D u ω) t ∧
          unitMiddlePushCost i l r S.path (unitDensityShiftedDrift W S.drift S.path) t ω ≤ cost (Z t ω))
    (lower : Bool) :
    let s (ω : Ω) := continuousChartExit (jointIntervalChartSensor L U) T (p ω)
    let F (ω : Ω) := ENNReal.ofReal (if lower then pL (s ω) ω i-pL 0 ω i
      else pU (s ω) ω i-pU 0 ω i)
    let Cst := ENNReal.ofReal (m₀⁻¹ * ((φ U - φ L) / 4))
    (∫⁻ ω, F ω ∂Q) ≤ Cst + ENNReal.ofReal m₀⁻¹ *
      ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) (s ω : ℝ), ENNReal.ofReal (cost (p ω t.toNNReal))) ∂Q := by
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor L U
  obtain ⟨s,hStop,hCut,hChart,hClamps⟩ := A.exists_actualChartStops (fun N _ => hNull N) sensor T
  have hQabs : Q ≪ P := hQ.symm ▸ withDensity_absolutelyContinuous _ _
  have hStageChart (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ s j ω, 0 ≤ sensor (Z t ω) := by
    filter_upwards [hChart,hInitChart] with ω hω h0 t ht
    exact hω h0 j t ht
  have hStageExit (j : ℕ) : ∀ᵐ ω ∂Q, s j ω ≤ continuousChartExit sensor T (p ω) := by
    filter_upwards [hRead,hQabs.ae_le hClamps] with ω hP hEq
    rw [hEq (p ω) hP j]
    exact min_le_right _ _
  have hEventually : ∀ᵐ ω ∂Q, ∀ᶠ j in atTop, s j ω = continuousChartExit sensor T (p ω) := by
    filter_upwards [hAlive,hRead,hQabs.ae_le hClamps,hQabs.ae_le A.clock_mono]
      with ω hLife hP hEq hMono
    obtain ⟨j,hj⟩ := (A.clock_covers ω T).mp hLife
    filter_upwards [eventually_ge_atTop j] with k hk
    rw [hEq (p ω) hP k]
    exact min_eq_right ((continuousChartExit_le sensor T (p ω)).trans (hj.le.trans (hMono hk)))
  exact lintegral_middle_stoppedChartPush_le_of_stages (A.physicalStage) R hc hNull hcross hjoint
    D hDM hDp hD0 T M hTM hDM₀ Q hQ p hp hRead L U hLU hSeg
    s hStop hCut hStageChart hStageExit hEventually i hlr hLower hUpper g H hg hH rate h₀
    ε hε hε1 hInitialGap m₀ hm hSlope cost hCost hCost₀ hLocal lower

end LifetimeExhaustion

end InterlacingDiffusions.Stochastic
