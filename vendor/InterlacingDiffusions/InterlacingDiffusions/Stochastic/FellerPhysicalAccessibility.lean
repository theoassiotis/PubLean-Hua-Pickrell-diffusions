module

public import InterlacingDiffusions.Stochastic.FellerUpperFiniteBounds
public import InterlacingDiffusions.Stochastic.FellerAccessibility
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.AbsorbedCDFEndpointTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityExhaustionTrace

/-! A finite upper Feller test is actual accessibility. A common probability
of nested true compact exits and bounded expected times pass to the
original physical EReal endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ}

namespace ScalarCompactHorizonFamily

variable {l u : ℝ} (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

theorem exitLocation_nullMeasurableSet_of_mem
    (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I)
    {y : ℝ} (hy : y ∈ I) :
    NullMeasurableSet {ω | F.exitLocation ω = y} P := by
  let s := scalarScalePrimitive a b c k
  have hMean := F.exit_scale_mean R hlx hxu hc hk hl hu
  have h : NullMeasurableSet {ω | s (F.exitLocation ω) = s y} P :=
    hMean.1.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (s y))
  apply h.congr
  filter_upwards [F.exitLocation_endpoints R hlx hxu hc hk hl hu] with ω he
  apply propext
  exact (R.scalePrimitive_strictMonoOn hc hk).injOn.eq_iff
    (he.elim (fun h => h.symm ▸ hl) (fun h => h.symm ▸ hu)) hy

end ScalarCompactHorizonFamily

namespace ScalarInteriorFamily

variable {E : ScalarInteriorExhaustion I x} (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- Nested compact hits of uniformly positive probability with bounded
increasing times give actual finite arrival at their physical limit. -/
theorem endpoint_measure_pos_of_nested_compact_hits
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (A : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (z : ℕ → ℝ) (v : EReal)
    (hv : v ∉ Real.toEReal '' I) (hz : Tendsto (fun n => (z n : EReal)) atTop (𝓝 v))
    (hMeas : ∀ n, NullMeasurableSet (A n) P)
    (r : ℝ≥0∞) (hr : 0 < r) (hProb : ∀ n, r ≤ P (A n))
    (hOrder : ∀ᵐ ω ∂P, Monotone (fun n => τ n ω) ∧ Antitone (fun n => ω ∈ A n))
    (hBound : ∀ᵐ ω ∂P, ¬ Tendsto (fun n => τ n ω) atTop atTop)
    (hTime : ∀ᵐ ω ∂P, ∀ n, (τ n ω : WithTop ℝ≥0) < F.lifetime ω)
    (hHit : ∀ᵐ ω ∂P, ∀ n, ω ∈ A n → F.path (τ n ω) ω = z n) :
    0 < P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧ F.endpoint ω = v} := by
  have hInter : r ≤ P (⋂ n, A n) := by
    rw [measure_iInter_of_ae_antitone (hOrder.mono fun _ h => h.2) hMeas ⟨0,measure_ne_top P (A 0)⟩]
    exact le_iInf hProb
  refine hr.trans_le (hInter.trans (measure_mono_ae ?_))
  filter_upwards [hOrder,hBound,hTime,hHit,F.path_mem_before_lifetime,F.path_continuousAt_before_lifetime,
    F.finite_lifetime_tendsto_endpoint hnull R] with ω hOrder hBound hTime hHit hInside hCont hTrace hEvent
  have hBdd : BddAbove (range (fun n => τ n ω)) := by
    by_contra hn
    exact hBound (tendsto_atTop_atTop_of_monotone' hOrder.1 hn)
  let L := sSup (range (fun n => τ n ω))
  have hLim : Tendsto (fun n => τ n ω) atTop (𝓝 L) := tendsto_atTop_ciSup hOrder.1 hBdd
  have hObs : Tendsto (fun n => (F.path (τ n ω) ω : EReal)) atTop (𝓝 v) :=
    hz.congr fun n => congrArg Real.toEReal (hHit n (mem_iInter.mp hEvent n)).symm
  have hFin : ¬ (L : WithTop ℝ≥0) < F.lifetime ω := by
    intro hlt
    have hReal := (continuous_coe_real_ereal.continuousAt.comp (hCont L hlt)).tendsto.comp hLim
    have he := tendsto_nhds_unique hReal hObs
    exact hv ⟨F.path L ω,hInside L hlt,he⟩
  have hFin' : F.lifetime ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (not_lt.mp hFin)
  obtain ⟨K,hK⟩ := WithTop.ne_top_iff_exists.mp hFin'
  have hLK : L ≤ K := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact WithTop.coe_le_coe.mp ((hTime n).le.trans_eq hK.symm)
  have hL : F.lifetime ω = (L : WithTop ℝ≥0) :=
    le_antisymm (not_lt.mp hFin) ((WithTop.coe_le_coe.mpr hLK).trans_eq hK)
  have hBefore : Tendsto (fun n => τ n ω) atTop (𝓝[<] L) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hLim,Eventually.of_forall fun n => ?_⟩
    change τ n ω < L
    exact WithTop.coe_lt_coe.mp ((hTime n).trans_eq hL)
  exact ⟨L,hL,tendsto_nhds_unique ((hTrace L hL).comp hBefore) hObs⟩

theorem upper_endpoint_measure_pos_of_fellerSigma_lt_top
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q < ⊤) :
    0 < P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
      F.endpoint ω = scalarAbsorbingUpper I} := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  obtain ⟨l,v,hlx,hxv,hI⟩ := scalar_open_interval_margin R.isOpen hx
  have hl : l ∈ I := hI ⟨le_rfl,(hlx.trans hxv).le⟩
  have hU (n : ℕ) : E.upper n ∈ I :=
    E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le,le_rfl⟩
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hnull
    R (fun _ => l) E.upper x (fun _ => hlx) E.upper_initial (fun _ => hl) hU
  let τ (n : ℕ) := (Q n).exitNNReal
  let A (n : ℕ) : Set Ω := {ω | (Q n).exitLocation ω = E.upper n}
  let g := scalarFellerPotential a b c k q
  obtain ⟨C,hC⟩ := R.exists_fellerPotential_bound_above_of_upperSigma_lt_top hc hk hq hl hSigma
  have hMean (n : ℕ) := (Q n).expected_exit_le_of_unit_generator R hlx (E.upper_initial n)
    hl (hU n) g (R.fellerPotential_contDiffOn hc hk hq)
    (fun z hz => R.fellerPotential_generator hc hk hq (R.ordConnected.out hl (hU n) hz))
    C (fun z hz => hC z (R.ordConnected.out hl (hU n) hz) hz.1)
  have hNonDvg := ae_not_tendsto_atTop_of_nonnegative_bounded_means (fun n => (Q n).exitReal)
    (fun n => (hMean n).1) (fun _ => Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (C - g x) (fun n => (hMean n).2)
  have hBound : ∀ᵐ ω ∂P, ¬ Tendsto (fun n => τ n ω) atTop atTop :=
    hNonDvg.mono fun _ hnd h => hnd (NNReal.tendsto_coe_atTop.mpr h)
  have hTrace := ae_all_iff.mpr (fun n => compact_exit_trace_before_interior_lifetime R hlx
    (E.upper_initial n) (R.ordConnected.out hl (hU n)) F (Q n))
  have hEndpoints := ae_all_iff.mpr (fun n =>
    (Q n).exitLocation_endpoints R hlx (E.upper_initial n) hc hk hl (hU n))
  have hBefore := ae_all_iff.mpr (fun n =>
    (Q n).before_exitNNReal_mem_Ioo R hlx (E.upper_initial n) hc hk hl (hU n))
  have hOrder : ∀ᵐ ω ∂P, Monotone (fun n => τ n ω) ∧ Antitone (fun n => ω ∈ A n) := by
    filter_upwards [hTrace,hEndpoints,hBefore] with ω hT hE hB
    have hM : Monotone (fun n => τ n ω) := by
      intro n m hnm
      by_contra! hmn
      have h := hB n (τ m ω) hmn
      rw [(hT n).2 _ hmn.le,← (hT m).2 _ le_rfl] at h
      change (Q m).exitLocation ω ∈ Ioo l (E.upper n) at h
      rcases hE m with hl' | hu'
      · rw [hl'] at h
        exact (lt_irrefl l) h.1
      · exact (not_lt_of_ge (E.upper_monotone hnm)) (hu' ▸ h.2)
    refine ⟨hM,fun n m hnm hm => ?_⟩
    change (Q m).exitLocation ω = E.upper m at hm
    change (Q n).exitLocation ω = E.upper n
    rcases hE n with hl' | hu'
    · exfalso
      rcases lt_or_eq_of_le (hM hnm) with hlt | he
      · have h := hB m (τ n ω) hlt
        rw [(hT m).2 _ hlt.le,← (hT n).2 _ le_rfl] at h
        change (Q n).exitLocation ω ∈ Ioo l (E.upper m) at h
        rw [hl'] at h
        exact (lt_irrefl l) h.1
      · have hEq : (Q n).exitLocation ω = (Q m).exitLocation ω := calc
          _ = F.path (τ n ω) ω := (hT n).2 _ le_rfl
          _ = F.path (τ m ω) ω := by rw [show τ n ω = τ m ω from he]
          _ = _ := ((hT m).2 _ le_rfl).symm
        rw [hl',hm] at hEq
        exact (hlx.trans (E.upper_initial m)).ne hEq
    · exact hu'
  let s := scalarScalePrimitive a b c k
  obtain ⟨D,hD⟩ := R.exists_scalePrimitive_upperBound_of_upperSigma_lt_top hc hk hq hSigma
  have hNum : 0 < s x - s l := sub_pos.mpr (R.scalePrimitive_strictMonoOn hc hk hl hx hlx)
  have hDen (n : ℕ) : 0 < s (E.upper n) - s l :=
    sub_pos.mpr (R.scalePrimitive_strictMonoOn hc hk hl (hU n) (hlx.trans (E.upper_initial n)))
  have hDiv : 0 < D - s l := (hDen 0).trans_le (sub_le_sub_right (hD _ (hU 0)) _)
  let r := (s x - s l) / (D - s l)
  have hr : 0 < r := div_pos hNum hDiv
  have hProb (n : ℕ) : ENNReal.ofReal r ≤ P (A n) := by
    have he := ((Q n).exit_endpoint_probabilities R hlx (E.upper_initial n) hc hk hl (hU n)).1
    change (P (A n)).toReal = (s x - s l) / (s (E.upper n) - s l) at he
    have h : r ≤ (P (A n)).toReal := he ▸
      div_le_div_of_nonneg_left hNum.le (hDen n) (sub_le_sub_right (hD _ (hU n)) _)
    simpa only [ENNReal.ofReal_toReal (measure_ne_top P (A n))] using ENNReal.ofReal_le_ofReal h
  have hA (n : ℕ) : NullMeasurableSet (A n) P :=
    (Q n).exitLocation_nullMeasurableSet_of_mem R hlx (E.upper_initial n) hc hk hl (hU n) (hU n)
  have hv : scalarAbsorbingUpper I ∉ Real.toEReal '' I := by
    rintro ⟨z,hz,hEq⟩
    exact (coe_lt_scalarAbsorbingUpper R.isOpen hz).ne hEq
  apply F.endpoint_measure_pos_of_nested_compact_hits R hnull A τ E.upper (scalarAbsorbingUpper I) hv
    (scalarInteriorExhaustion_upper_tendsto E) hA (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
    hProb hOrder hBound (hTrace.mono fun _ h n => (h n).1)
  filter_upwards [hTrace] with ω h n hA
  exact ((h n).2 _ le_rfl).symm.trans hA


/-- Exact accessibility criterion for either physical end and an
arbitrary interior start, including an infinite EReal endpoint. -/
theorem endpoint_measure_pos_iff_fellerSigma_lt_top
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (isUpper : Bool) :
    (0 < P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
      F.endpoint ω = if isUpper then scalarAbsorbingUpper I else scalarAbsorbingLower I}) ↔
      (if isUpper then scalarFellerUpperSigma a b I c k q else scalarFellerLowerSigma a b I c k q) < ⊤ := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  cases isUpper
  · change (0 < P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
        F.endpoint ω = scalarAbsorbingLower I}) ↔ scalarFellerLowerSigma a b I c k q < ⊤
    refine ⟨?_,F.lower_endpoint_measure_pos_of_fellerSigma_lt_top R hnull hc hk hq⟩
    intro h
    by_contra! hSigma
    have hNull := F.lower_endpoint_measure_zero_of_fellerSigma_eq_top hnull R hc hk hq
      (le_antisymm le_top hSigma)
    apply h.ne'
    refine measure_mono_null ?_ hNull
    rintro ω ⟨L,hL,hr⟩
    exact ⟨L,hL,hr.symm ▸ scalarAbsorbingLower_lt_coe R.isOpen hx⟩
  · change (0 < P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
        F.endpoint ω = scalarAbsorbingUpper I}) ↔ scalarFellerUpperSigma a b I c k q < ⊤
    refine ⟨?_,F.upper_endpoint_measure_pos_of_fellerSigma_lt_top R hnull hc hk hq⟩
    intro h
    by_contra! hSigma
    have hNull := F.upper_endpoint_measure_zero_of_fellerSigma_eq_top hnull R hc hk hq
      (le_antisymm le_top hSigma)
    apply h.ne'
    refine measure_mono_null ?_ hNull
    rintro ω ⟨L,hL,hr⟩
    exact ⟨L,hL,hr.symm ▸ coe_lt_scalarAbsorbingUpper R.isOpen hx⟩

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
