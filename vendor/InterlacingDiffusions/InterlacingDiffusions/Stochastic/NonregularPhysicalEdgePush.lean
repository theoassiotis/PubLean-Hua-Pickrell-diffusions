module

public import InterlacingDiffusions.Stochastic.RandomInitialTwoLevelPrefixData
public import InterlacingDiffusions.Stochastic.ReflectedChangeMeasure
public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
public import InterlacingDiffusions.Stochastic.CompleteFiltrationContinuousVersion
public import InterlacingDiffusions.Stochastic.IntervalPushExpectation
public import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! Estimate the physical one-sided push directly under the law which
retains the upper driver. This applies to a finite-horizon lower-only Doob
tilt without differentiating the lower eigenfunction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

private theorem stronglyMeasurable_stoppedScalar_of_continuous
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → ℝ}
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hVa : StronglyAdapted ℱ V) (hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) :
    StronglyMeasurable (fun ω => V (ρ ω) ω) := by
  have hs := stronglyAdapted_min_stop_of_ae_continuous hNull hVa hVc 0 ρ hρ
  convert (hs T).mono (ℱ.le T) using 1
  funext ω
  change V (ρ ω) ω = V (min T (ρ ω)) ω
  rw [min_eq_right (hρT ω)]

/-- On a compact chart with one absent side, the changed-measure stopped
upper equation bounds the active physical push by the chart diameter plus
the time horizon times the original upper drift bound. -/
theorem ReflectedPrefixEquation.integrable_stoppedPush_of_absent_side
    {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {hBP : IsBrownianReal B P}
    {ℱ : Filtration ℝ≥0 m} {hBa : StronglyAdapted ℱ B}
    {hindP : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0,ℝ)} {κ : Ω → ℝ≥0}
    (S : ReflectedPrefixEquation P B hBP ℱ hBa hindP σ b lower upper κ)
    (hBQ : IsBrownianReal B Q)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hκ : ∀ᵐ ω ∂Q, ρ ω ≤ κ ω)
    (l u : ℝ) (D N : ℝ≥0)
    (hRange : ∀ᵐ ω ∂Q, ∀ t ≤ ρ ω, S.path t ω ∈ Icc l u)
    (hDrift : ∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ))
    (hNoise : ∀ x ∈ Icc l u, ‖σ x‖ ≤ (N : ℝ))
    (hAbsent : (∀ᵐ ω ∂Q, S.lowerPush ω (ρ ω) = 0) ∨
      (∀ᵐ ω ∂Q, S.upperPush ω (ρ ω) = 0)) :
    (0 ≤ᵐ[Q] (fun ω => S.lowerPush ω (ρ ω) + S.upperPush ω (ρ ω))) ∧
    Integrable (fun ω => S.lowerPush ω (ρ ω) + S.upperPush ω (ρ ω)) Q ∧
    (∫ ω, (S.lowerPush ω (ρ ω) + S.upperPush ω (ρ ω)) ∂Q) ≤ u-l+(T : ℝ)*(D : ℝ) := by
  let A := S.changeMeasure hBQ hindQ hac
  let J (ω : Ω) := continuousLocalIto hBQ ℱ hBa hindQ
    A.noise A.noise_adapted A.noise_continuous (ρ ω) ω
  have hNJ : ∀ᵐ ω ∂Q, ∀ t ≤ ρ ω, ‖A.noise t ω‖ ≤ (N : ℝ) := by
    filter_upwards [hκ,hRange,A.noise_prefix] with ω hω hr hn t ht
    rw [hn t (ht.trans hω)]
    exact hNoise _ (hr t ht)
  obtain ⟨hJI,hJm⟩ := continuousLocalIto_bounded_stopping_mean hBQ ℱ hBa hindQ
    A.noise A.noise_adapted A.noise_continuous ρ hρ T hρT N hNJ
  let Δ (ω : Ω) := S.path (ρ ω) ω - S.path 0 ω
  let d (ω : Ω) := ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), S.drift r.toNNReal ω
  have hΔm : StronglyMeasurable Δ := by
    have hV := stronglyMeasurable_stoppedScalar_of_continuous hNull S.adapted S.continuous_path ρ hρ T hρT
    exact hV.sub ((S.adapted 0).mono (ℱ.le 0))
  have hΔb : ∀ᵐ ω ∂Q, ‖Δ ω‖ ≤ u-l := by
    filter_upwards [hRange] with ω hω
    have h0 := hω 0 zero_le
    have hρ' := hω (ρ ω) le_rfl
    rw [Real.norm_eq_abs,abs_le]
    dsimp only [Δ]
    constructor <;> linarith only [h0.1,h0.2,hρ'.1,hρ'.2]
  have hdM : AEStronglyMeasurable d Q := by
    have hspec := adaptedTimePrimitive_spec P S.drift S.drift_continuous
    have hm := stronglyMeasurable_stoppedScalar_of_continuous hNull
      (adaptedTimePrimitive_stronglyAdapted ℱ S.drift S.drift_adapted) hspec.2 ρ hρ T hρT
    apply hm.aestronglyMeasurable.congr
    filter_upwards [hac.ae_le hspec.1] with ω hω
    exact hω (ρ ω)
  have hdb : ∀ᵐ ω ∂Q, ‖d ω‖ ≤ (T : ℝ)*(D : ℝ) := by
    filter_upwards [hκ,hRange,A.drift_prefix] with ω hω hr hd
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (ρ ω : ℝ)) (f := fun r => S.drift r.toNNReal ω)
      (C := (D : ℝ)) (by simp [Real.volume_Ioc]) (fun r hr' => by
        have hrt : r.toNNReal ≤ ρ ω := Real.toNNReal_le_iff_le_coe.mpr hr'.2
        change ‖A.drift r.toNNReal ω‖ ≤ (D : ℝ)
        rw [hd _ (hrt.trans hω)]
        exact hDrift _ (hr _ hrt))
    have h' : ‖d ω‖ ≤ (D : ℝ)*(ρ ω : ℝ) := by
      simpa only [d,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (ρ ω).coe_nonneg]
        using h
    exact (h'.trans (mul_le_mul_of_nonneg_left (hρT ω) D.coe_nonneg)).trans_eq (mul_comm _ _)
  have hΔI : Integrable Δ Q := (integrable_const (u-l)).mono' hΔm.aestronglyMeasurable hΔb
  have hdI : Integrable d Q := (integrable_const ((T : ℝ)*(D : ℝ))).mono' hdM hdb
  have hE : ∀ᵐ ω ∂Q,
      Δ ω - d ω - (S.lowerPush ω (ρ ω) - S.upperPush ω (ρ ω)) = J ω := by
    filter_upwards [hκ,A.integral_equation] with ω hcut he
    exact he (ρ ω) hcut
  let K (ω : Ω) := S.lowerPush ω (ρ ω) + S.upperPush ω (ρ ω)
  obtain ⟨ε,hε,hKe⟩ : ∃ ε : ℝ, ‖ε‖ = 1 ∧
      K =ᵐ[Q] fun ω => ε*(Δ ω-d ω)-ε*J ω := by
    rcases hAbsent with hL | hU
    · refine ⟨-1,by simp,?_⟩
      filter_upwards [hL,hE] with ω hz he
      dsimp only [K]
      rw [hz,zero_add] at *
      linarith only [he]
    · refine ⟨1,by simp,?_⟩
      filter_upwards [hU,hE] with ω hz he
      dsimp only [K]
      rw [hz] at *
      linarith only [he]
  let G (ω : Ω) := ε*(Δ ω-d ω)
  have hGI : Integrable G Q := (hΔI.sub hdI).const_mul ε
  have hNI : Integrable (fun ω => ε*J ω) Q := hJI.const_mul ε
  refine ⟨?_,(hGI.sub hNI).congr hKe.symm,?_⟩
  · filter_upwards [A.lower_zero,A.upper_zero] with ω hl hu
    exact add_nonneg (hl ▸ (S.lowerPush ω).mono zero_le) (hu ▸ (S.upperPush ω).mono zero_le)
  · calc
      _ = ∫ ω, G ω ∂Q := by
        have hMean : (∫ ω, ε*J ω ∂Q) = 0 := by
          rw [integral_const_mul]
          change ε * (∫ ω, continuousLocalIto hBQ ℱ hBa hindQ A.noise A.noise_adapted
            A.noise_continuous (ρ ω) ω ∂Q) = 0
          rw [hJm,mul_zero]
        rw [integral_congr_ae hKe,integral_sub hGI hNI,hMean,sub_zero]
      _ ≤ ∫ _ : Ω, u-l+(T : ℝ)*(D : ℝ) ∂Q := by
        apply integral_mono_ae hGI (integrable_const _)
        filter_upwards [hΔb,hdb] with ω hx hd
        calc
          _ ≤ ‖G ω‖ := le_abs_self _
          _ = ‖Δ ω-d ω‖ := by rw [show G ω = ε*(Δ ω-d ω) from rfl,norm_mul,hε,one_mul]
          _ ≤ ‖Δ ω‖+‖d ω‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add hx hd
      _ = _ := by simp

/-- If a nondecreasing push starts at zero and its measure has no mass
through the cutoff, then it is zero throughout that prefix. -/
theorem stieltjes_eq_zero_of_no_contact
    (k : StieltjesFunction ℝ≥0) (hk0 : k 0 = 0) {s t : ℝ≥0} (hst : s ≤ t)
    (h : ∀ᵐ _ ∂ k.measure.restrict (Iic t), False) :
    k s = 0 := by
  have hFalse : ∀ᵐ _ ∂ k.measure.restrict (Iic s), False :=
    ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hst) h
  have hμ := ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hFalse)
  have h0 : ENNReal.ofReal (k s-k 0) = 0 := by
    rw [← stieltjes_measure_Iic_nnreal,← Measure.restrict_apply_univ,hμ]
    simp
  have hn := ENNReal.ofReal_eq_zero.mp h0
  exact le_antisymm (hk0 ▸ sub_nonpos.mp hn) (hk0 ▸ k.mono zero_le)

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 m}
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
  (C : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU τ)

include C in
/-- The uniform physical edge estimate on any one original compact
stage. The trace bound concerns only the fixed target chart. -/
theorem TwoLevelInteriorPrefixData.integrable_actualStoppedEdgePush_at_stage
    (j : ℕ) (i : ι) (hWall : w.lower i = none ∨ w.upper i = none)
    (hBQ : IsBrownianReal (XB i) Q)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hCut : ∀ᵐ ω ∂Q, ρ ω ≤ C.clock j ω)
    (R : ScalarDiffusionRegularOn a b I) (l u : ℝ) (hSeg : Icc l u ⊆ I)
    (hRange : ∀ᵐ ω ∂Q, ∀ t ≤ ρ ω, (Z t ω).1 i ∈ Icc l u)
    (D : ℝ≥0) (hDrift : ∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ)) :
    (0 ≤ᵐ[Q] (fun ω => pL (ρ ω) ω i + pU (ρ ω) ω i)) ∧
    Integrable (fun ω => pL (ρ ω) ω i + pU (ρ ω) ω i) Q ∧
      (∫ ω, (pL (ρ ω) ω i + pU (ρ ω) ω i) ∂Q) ≤ u-l+(T : ℝ)*(D : ℝ) := by
  have hCont : ContinuousOn (fun x => Real.sqrt (2*a x)) (Icc l u) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (R.diffusion.continuousOn.mono hSeg))
  obtain ⟨N,hNB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  let Nn : ℝ≥0 := ⟨max N 0,le_max_right _ _⟩
  have hNb (x : ℝ) (hx : x ∈ Icc l u) : ‖Real.sqrt (2*a x)‖ ≤ (Nn : ℝ) :=
    (hNB _ hx).trans (le_max_left _ _)
  let S := C.upperEquation j i
  have hRangej : ∀ᵐ ω ∂Q, ∀ t ≤ ρ ω, S.path t ω ∈ Icc l u := by
    filter_upwards [hRange,hCut,hac.ae_le C.upper_eq] with ω hr hω he t ht
    rw [(he j t (ht.trans hω) i).1]
    exact hr t ht
  have hGone : (∀ᵐ ω ∂Q, S.lowerPush ω (ρ ω) = 0) ∨
      (∀ᵐ ω ∂Q, S.upperPush ω (ρ ω) = 0) := by
    rcases hWall with hL | hU
    · left
      filter_upwards [hac.ae_le C.contact_lower,hac.ae_le S.lower_zero,hCut] with ω hc hz ht
      apply stieltjes_eq_zero_of_no_contact (S.lowerPush ω) hz ht
      filter_upwards [hc j i] with t h
      rcases h with ⟨k,hk,_⟩
      rw [hL] at hk
      contradiction
    · right
      filter_upwards [hac.ae_le C.contact_upper,hac.ae_le S.upper_zero,hCut] with ω hc hz ht
      apply stieltjes_eq_zero_of_no_contact (S.upperPush ω) hz ht
      filter_upwards [hc j i] with t h
      rcases h with ⟨k,hk,_⟩
      rw [hU] at hk
      contradiction
  obtain ⟨hn,hi,hb⟩ := S.integrable_stoppedPush_of_absent_side hBQ hindQ hac hNull ρ hρ
    T hρT hCut l u D Nn hRangej hDrift hNb hGone
  let F (ω : Ω) := pL (ρ ω) ω i + pU (ρ ω) ω i
  have hf : F =ᵐ[Q] fun ω => S.lowerPush ω (ρ ω) + S.upperPush ω (ρ ω) := by
    filter_upwards [hac.ae_le C.upper_eq,hCut] with ω he ht
    rw [(he j _ ht i).2.1,(he j _ ht i).2.2]
  have hnf : 0 ≤ᵐ[Q] F := by
    filter_upwards [hf,hn] with ω he hn
    exact he ▸ hn
  exact ⟨hnf,hi.congr hf.symm,(integral_congr_ae hf).trans_le hb⟩

include C in
/-- Direct bound on an outer coordinate in the actual stopped process.
The same fixed physical chart is used for every auxiliary approximation.
The final conclusion retains the actual original regulators. -/
theorem TwoLevelInteriorPrefixData.integrable_actualStoppedEdgePush
    (i : ι) (hWall : w.lower i = none ∨ w.upper i = none)
    (hBQ : IsBrownianReal (XB i) Q)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hLive : ∀ᵐ ω ∂Q, (ρ ω : WithTop ℝ≥0) < τ ω)
    (R : ScalarDiffusionRegularOn a b I) (l u : ℝ) (hSeg : Icc l u ⊆ I)
    (hRange : ∀ᵐ ω ∂Q, ∀ t ≤ ρ ω, (Z t ω).1 i ∈ Icc l u)
    (D : ℝ≥0) (hDrift : ∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ)) :
    Integrable (fun ω => pL (ρ ω) ω i + pU (ρ ω) ω i) Q ∧
      (∫ ω, (pL (ρ ω) ω i + pU (ρ ω) ω i) ∂Q) ≤ u-l+(T : ℝ)*(D : ℝ) := by
  let ρj (j : ℕ) (ω : Ω) := min (ρ ω) (C.clock j ω)
  have hρj (j : ℕ) : IsStoppingTime ℱ (fun ω => (ρj j ω : WithTop ℝ≥0)) := by
    simpa only [ρj,WithTop.coe_min] using hρ.min (C.clock_isStoppingTime j)
  let F (j : ℕ) (ω : Ω) := pL (ρj j ω) ω i + pU (ρj j ω) ω i
  have hEst (j : ℕ) : 0 ≤ᵐ[Q] F j ∧ Integrable (F j) Q ∧
      (∫ ω, F j ω ∂Q) ≤ u-l+(T : ℝ)*(D : ℝ) := by
    exact C.integrable_actualStoppedEdgePush_at_stage j i hWall hBQ hindQ hac hNull
      (ρj j) (hρj j) T (fun ω => (min_le_left _ _).trans (hρT ω))
      (Eventually.of_forall fun _ => min_le_right _ _) R l u hSeg
      (hRange.mono fun ω h t ht => h t (ht.trans (min_le_left _ _))) D hDrift
  apply integrable_nonneg_limit_of_integral_le (fun j => (hEst j).2.1) (fun j => (hEst j).1)
    ?_ (fun j => (hEst j).2.2)
  filter_upwards [hLive,hac.ae_le C.clock_mono] with ω hAlive hm
  obtain ⟨k,hk⟩ := (C.clock_covers ω (ρ ω)).mp hAlive
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with j hkj
  simp only [F,ρj,min_eq_left (hk.le.trans (hm hkj))]

end InterlacingDiffusions.Stochastic
