module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushActualPrefix
public import InterlacingDiffusions.Stochastic.WeightedIntervalPushCap
public import InterlacingDiffusions.Stochastic.WeightedIntervalPushLimit

/-! Remove auxiliary push, gap, and weight caps on a true compact stage.
The final estimate keeps one physical chart bound and the actual original
terminal tilt of the occupation. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.TwoLevelLampertiStageData

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {m : MeasurableSpace Ω} {n : ℕ}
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
  {C : TwoLevelPhysicalPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU}
  (L : TwoLevelLampertiStageData C)

local notation "J" => (ι ⊕ Fin (n+1))
local notation "κ" => C.clock
local notation "B" => Sum.elim XB YB

set_option maxHeartbeats 2500000 in
/-- The original physical pushes of an interior upper particle are
integrable on the specified actual compact chart stop. Only the uniform
chart size, lower Lamperti slope, and the full tilted occupation remain in
the bound. An initial positive lower bound initiates the localization. -/
theorem integral_middle_physicalPush_bound
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hcross : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
    (hjoint : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω))
        inferInstance) (ℱ s) P)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hCut : ∀ᵐ ω ∂P, ρ ω ≤ κ ω)
    (i : ι) {l r : Fin (n+1)} (hlr : l < r)
    (hLower : w.lower i = some l) (hUpper : w.upper i = some r)
    (D : ℝ≥0 → Ω → ℝ) (hDM : Martingale D ℱ P) (hDp : IsStronglyProgressive ℱ D)
    (hDT : 0 ≤ᵐ[P] D T)
    (hDr : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => D s ω) (Ici (ρ ω)) (ρ ω))
    (g : ℝ → ℝ) (H : (Fin (n+1) → ℝ) → ℝ)
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H) (rate h₀ : ℝ)
    (hMatch : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      lowerDiscountWeight g H rate h₀ (timeSpaceState L.path t ω) = D t ω)
    (hPositive : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      0 < lowerDiscountWeight g H rate h₀ (timeSpaceState L.path t ω))
    (hHarmonic : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      unitItoGenerator (L.drift t ω) (lowerDiscountWeight g H rate h₀) (timeSpaceState L.path t ω) = 0)
    (ε : ℝ) (hε : 0 < ε)
    (hInit : ∀ᵐ ω ∂P,
      ε ≤ L.path 0 ω (.inr r) - L.path 0 ω (.inr l) ∧
      ε ≤ lowerDiscountWeight g H rate h₀ (timeSpaceState L.path 0 ω))
    (d : ℝ) (hWidth : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, L.path t ω (.inr r) - L.path t ω (.inr l) ≤ d)
    (m₀ : ℝ) (hm : 0 < m₀)
    (hSlope : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ k, m₀ ≤ scalarLampertiSlope a ((Z t ω).1 k))
    (hOcc : Integrable (fun ω => ∫ s in Ioc (0 : ℝ) (ρ ω : ℝ),
      unitMiddlePushCost i l r L.path
        (unitDensityShiftedDrift (lowerDiscountWeight g H rate h₀) L.drift L.path) s.toNNReal ω)
      (P.withDensity (fun ω => ENNReal.ofReal (D T ω)))) :
    let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
    let γ := unitDensityShiftedDrift (lowerDiscountWeight g H rate h₀) L.drift L.path
    let physical (ω : Ω) := (pL (ρ ω) ω i - pL 0 ω i) + (pU (ρ ω) ω i - pU 0 ω i)
    Integrable physical Q ∧
      (∫ ω, physical ω ∂Q) ≤ m₀⁻¹ *
        ((∫ _ω : Ω, d / 4 ∂Q) + ∫ ω, (∫ s in Ioc (0 : ℝ) (ρ ω : ℝ),
          unitMiddlePushCost i l r L.path γ s.toNNReal ω) ∂Q) := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hDM.integrable T) hDT]
    exact ENNReal.ofReal_ne_top)
  let W := lowerDiscountWeight (X := ι) g H rate h₀
  have hW : ContDiff ℝ 2 W := contDiff_lowerDiscountWeight hg hH rate h₀
  let V := timeSpaceState L.path
  let γ := unitDensityShiftedDrift W L.drift L.path
  let gap (t : ℝ≥0) (ω : Ω) := L.path t ω (.inr r) - L.path t ω (.inr l)
  let small (t : ℝ≥0) (ω : Ω) := min (gap t ω) (W (V t ω))
  let cost := unitMiddlePushCost i l r L.path γ
  let kL := L.lowerPush (.inl i)
  let kU := L.upperPush (.inl i)
  have hGapMap : Continuous (fun x : J → ℝ => x (.inr r) - x (.inr l)) := by fun_prop
  have hSmallA : StronglyAdapted ℱ small := by
    intro t
    have hG : StronglyMeasurable[ℱ t] (gap t) :=
      hGapMap.comp_stronglyMeasurable (L.path_adapted t)
    have hW' := hW.continuous.comp_stronglyMeasurable
      (timeSpaceState_stronglyAdapted ℱ L.path L.path_adapted t)
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable (hG.prodMk hW')
  have hVcont (ω : Ω) : Continuous (fun t => V t ω) :=
    timeSpaceState_continuous L.path ω (L.path_continuous ω)
  have hGapCont (ω : Ω) : Continuous (fun t => gap t ω) :=
    hGapMap.comp (L.path_continuous ω)
  have hSmallC (ω : Ω) : Continuous (fun t => small t ω) :=
    (hGapCont ω).min (hW.continuous.comp (hVcont ω))
  have hGapPos : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 < gap t ω := by
    filter_upwards [L.lower_strict,hCut] with ω hs hCutω t ht
    exact sub_pos.mpr (hs t (ht.trans hCutω) hlr)
  have hSmallPos : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 < small t ω := by
    filter_upwards [hGapPos,hPositive] with ω hG hP t ht
    exact lt_min (hG t ht) (hP t ht)
  have hSmallInit : ∀ᵐ ω ∂P, ε ≤ small 0 ω :=
    hInit.mono fun _ hω => le_min hω.1 hω.2
  obtain ⟨σP,hσP,hσP_le,hσPEq,hFloor⟩ :=
    exists_positivePrefix_caps ρ hρ T hρT small hSmallA hSmallC ε hε hSmallInit hSmallPos
  let kSum (t : ℝ≥0) (ω : Ω) := kL ω t + kU ω t
  have hSumA : StronglyAdapted ℱ kSum := fun t =>
    (L.lower_adapted (.inl i) t).add (L.upper_adapted (.inl i) t)
  have hSumC (ω : Ω) : Continuous (fun t => kSum t ω) :=
    (L.lower_continuous (.inl i) ω).add (L.upper_continuous (.inl i) ω)
  obtain ⟨σK,hσK,hσK_le,hσKEq,hCap⟩ :=
    exists_stoppedRegulatorPair_caps ρ hρ T hρT kL kU
      (ae_of_all _ (L.lower_zero (.inl i))) (ae_of_all _ (L.upper_zero (.inl i)))
      kSum hSumA hSumC (ae_of_all _ fun _ _ _ => rfl)
  let σ (q : ℕ) (ω : Ω) := min (σP q ω) (σK q ω)
  have hσLe (q : ℕ) (ω : Ω) : σ q ω ≤ ρ ω :=
    (min_le_left _ _).trans (hσP_le q ω)
  have hσ (q : ℕ) : IsStoppingTime ℱ (fun ω => (σ q ω : WithTop ℝ≥0)) := by
    simpa only [σ,WithTop.coe_min] using (hσP q).min (hσK q)
  have hσEq : ∀ᵐ ω ∂P, ∀ᶠ q in atTop, σ q ω = ρ ω := by
    filter_upwards [hσPEq,hσKEq] with ω hP hK
    filter_upwards [hP,hK] with q hPq hKq
    simp [σ,hPq,hKq]
  have hσRightCont (q : ℕ) : ∀ᵐ ω ∂P,
      ContinuousWithinAt (fun t => D t ω) (Ici (σ q ω)) (σ q ω) := by
    filter_upwards [hDr,hMatch] with ω hD hM
    rcases lt_or_eq_of_le (hσLe q ω) with ht | he
    · apply ContinuousAt.continuousWithinAt
      apply ((hW.continuous.comp (hVcont ω)).continuousAt (x := σ q ω)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ht] with t ht'
      exact (hM t (mem_Iio.mp ht').le).symm
    · simpa only [he] using hD
  obtain ⟨M,hM⟩ := L.exists_compact_path_bound R hc
  obtain ⟨B₀,hB₀⟩ := L.exists_compact_drift_bound R hc
  have hEst (q : ℕ) :
      Integrable (fun ω => kL ω (σ q ω) + kU ω (σ q ω)) Q ∧
      Integrable (fun ω => gap (σ q ω) ω / 4) Q ∧
      Integrable (fun ω => ∫ s in Ioc (0 : ℝ) (σ q ω : ℝ), cost s.toNNReal ω) Q ∧
      (∫ ω, (kL ω (σ q ω) + kU ω (σ q ω)) ∂Q) ≤
        (∫ ω, gap (σ q ω) ω / 4 ∂Q) +
          ∫ ω, (∫ s in Ioc (0 : ℝ) (σ q ω : ℝ), cost s.toNNReal ω) ∂Q := by
    let δ : ℝ := ε / ((q : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hfloors : ∀ᵐ ω ∂P, ∀ t ≤ σ q ω, δ ≤ gap t ω ∧ δ ≤ W (V t ω) := by
      filter_upwards [hFloor q] with ω hω t ht
      exact le_min_iff.mp (hω t (ht.trans (min_le_left _ _)))
    have hKcap : ∀ᵐ ω ∂P, kL ω (σ q ω) ≤ (q : ℝ) + 1 ∧
        kU ω (σ q ω) ≤ (q : ℝ) + 1 := by
      filter_upwards [hCap q] with ω hω
      exact hω (σ q ω) (min_le_right _ _)
    have hσT (ω : Ω) : σ q ω ≤ T := (hσLe q ω).trans (hρT ω)
    have hσκ : ∀ᵐ ω ∂P, σ q ω ≤ κ ω :=
      hCut.mono fun ω hw => (hσLe q ω).trans hw
    have hMR : ∀ᵐ ω ∂P, ∀ t ≤ σ q ω, ‖L.path t ω‖ ≤ (M : ℝ) := by
      filter_upwards [hM,hσκ] with ω hp hq t ht
      exact hp t (ht.trans hq)
    have hBR : ∀ᵐ ω ∂P, ∀ t ≤ σ q ω, ‖L.drift t ω‖ ≤ (B₀ : ℝ) := by
      filter_upwards [hB₀,hσκ] with ω hp hq t ht
      exact hp t (ht.trans hq)
    obtain ⟨K,hK⟩ := exists_unitDensityShiftedDrift_bound L.path L.drift (σ q) T hσT hW M B₀ hMR hBR
      δ hδ (hfloors.mono fun ω h t ht => (h t ht).2)
    let A : ℝ≥0 := (q : ℝ≥0) + 1
    exact L.integral_middle_unitPushes_le_under_terminalDensity R hc hNull hcross hjoint
      (σ q) (hσ q) T hσT hσκ i hlr hLower hUpper D hDM hDp hDT (hσRightCont q) g H hg hH rate h₀
      (hMatch.mono fun ω h t ht => h t (ht.trans (hσLe q ω)))
      (hPositive.mono fun ω h t ht => h t (ht.trans (hσLe q ω)))
      (hHarmonic.mono fun ω h t ht => h t (ht.trans (hσLe q ω)))
      δ hδ (hfloors.mono fun ω h t ht => (h t ht).1) K A hK
      (hKcap.mono fun _ h => h.1) (hKcap.mono fun _ h => h.2)
  have hCostI : ∀ᵐ ω ∂Q, IntegrableOn (fun s : ℝ => cost s.toNNReal ω)
      (Ioc 0 (ρ ω : ℝ)) volume := by
    apply hQabs.ae_le
    filter_upwards [hGapPos,hPositive] with ω hGω hWω
    have hγ (k : J) : ContinuousOn (fun t => γ t ω k) (Icc 0 (ρ ω)) := by
      unfold γ unitDensityShiftedDrift
      apply (((continuous_apply k).comp (L.drift_continuous ω)).continuousOn).add
      exact ((vectorPartial_continuous W hW (.inr k)).comp (hVcont ω)).continuousOn.div
        (hW.continuous.comp (hVcont ω)).continuousOn
        (fun t ht => (hWω t ht.2).ne')
    have hc₁ : ContinuousOn (fun t => cost t ω) (Icc 0 (ρ ω)) := by
      unfold cost unitMiddlePushCost
      exact (continuousOn_const.div (hGapCont ω).continuousOn (fun t ht => (hGω t ht.2).ne')).add
        (((continuous_abs.comp_continuousOn (hγ (.inr l))).add
          (continuous_abs.comp_continuousOn (hγ (.inl i)))).add
          (continuous_abs.comp_continuousOn (hγ (.inr r))))
    have hmap : MapsTo Real.toNNReal (Icc 0 (ρ ω : ℝ)) (Icc 0 (ρ ω)) :=
      fun _ hs => ⟨zero_le,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    exact ((hc₁.comp continuous_real_toNNReal.continuousOn hmap).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hCostNonneg : ∀ᵐ ω ∂Q, ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)),
      0 ≤ cost s.toNNReal ω := by
    apply hQabs.ae_le
    filter_upwards [hGapPos] with ω hGω
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have ht := Real.toNNReal_le_iff_le_coe.mpr hs.2
    exact add_nonneg (div_nonneg (by norm_num) (hGω _ ht).le)
      (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
  have hWidthAll (q : ℕ) : (fun ω => gap (σ q ω) ω / 4) ≤ᵐ[Q] fun _ => d / 4 :=
    hQabs.ae_le (hWidth.mono fun ω h => div_le_div_of_nonneg_right (h _ (hσLe q ω)) (by norm_num))
  have hTendsto : ∀ᵐ ω ∂Q, Tendsto (fun q => σ q ω) atTop (𝓝 (ρ ω)) ∧ ∀ q, σ q ω ≤ ρ ω :=
    hQabs.ae_le (hσEq.mono fun ω he => by
      have heq : (fun _ : ℕ => ρ ω) =ᶠ[atTop] fun q => σ q ω :=
        he.mono fun _ hx => hx.symm
      exact ⟨tendsto_const_nhds.congr' heq,fun q => hσLe q ω⟩)
  obtain ⟨hPushI,hBound⟩ := integrable_stoppedRegulatorPair_of_occupation_envelope Q kL kU
    ρ σ hTendsto
    (ae_of_all _ fun ω => (L.lower_continuous (.inl i) ω).continuousAt)
    (ae_of_all _ fun ω => (L.upper_continuous (.inl i) ω).continuousAt)
    (ae_of_all _ (L.lower_zero (.inl i))) (ae_of_all _ (L.upper_zero (.inl i)))
    (fun _ => d / 4) (fun q ω => gap (σ q ω) ω / 4) (integrable_const _)
    (fun q => (hEst q).2.1) hWidthAll (fun s ω => cost s.toNNReal ω)
    hCostI hCostNonneg hOcc (fun q => (hEst q).2.2.1)
    (fun q => (hEst q).1) (fun q => (hEst q).2.2.2)
  obtain ⟨hp,hPB⟩ := L.integral_physicalPushIncrement_le_unitPushes R hNull
    ρ hρ T hρT hCut i m₀ hm hSlope Q hQabs hPushI
  exact ⟨hp,hPB.trans (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hm.le))⟩

end InterlacingDiffusions.Stochastic.TwoLevelLampertiStageData
