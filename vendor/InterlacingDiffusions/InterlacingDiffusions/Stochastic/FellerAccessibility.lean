module

public import InterlacingDiffusions.Stochastic.FellerExitMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeThreshold

/-! A finite lower Appendix 6 test gives positive probability of actual
finite arrival at the lower physical endpoint. The proof uses the
real compact first exits on the same Brownian basis. -/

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

theorem before_exitNNReal_mem_Ioo
    (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    ∀ᵐ ω ∂P, ∀ t < F.exitNNReal ω, F.path t ω ∈ Ioo l u := by
  filter_upwards [F.before_exit_positive R hlx hxu (R.ordConnected.out hl hu),
    F.exitTime_lt_top_ae R hlx hxu hc hk hl hu] with ω hbefore hfin t ht
  have ht' : (t : WithTop ℝ≥0) < F.exitTime ω := by
    rw [← ENNReal.coe_toNNReal hfin.ne]
    exact WithTop.coe_lt_coe.mpr ht
  have hb := hbefore t ht'
  change 0 < min (F.path t ω - l) (u - F.path t ω) at hb
  exact ((lt_min_iff.mp hb)).imp sub_pos.mp sub_pos.mp

theorem lower_exitLocation_nullMeasurableSet
    (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    NullMeasurableSet {ω | F.exitLocation ω = l} P := by
  let s := scalarScalePrimitive a b c k
  have hMean := F.exit_scale_mean R hlx hxu hc hk hl hu
  have hn : NullMeasurableSet {ω | s (F.exitLocation ω) = s l} P :=
    hMean.1.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (s l))
  apply hn.congr
  filter_upwards [F.exitLocation_endpoints R hlx hxu hc hk hl hu] with ω hω
  apply propext
  exact (R.scalePrimitive_strictMonoOn hc hk).injOn.eq_iff
    (hω.elim (fun h => h.symm ▸ hl) (fun h => h.symm ▸ hu)) hl

end ScalarCompactHorizonFamily

namespace ScalarInteriorFamily

variable {E : ScalarInteriorExhaustion I x} (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- Finite lower `Σ` implies accessibility of the actual lower physical
endpoint. Positive probability is proved with the source compact scale
ratios and a common finite mean bound on the compact exit times. -/
theorem lower_endpoint_measure_pos_of_fellerSigma_lt_top
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤) :
    0 < P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
      F.endpoint ω = scalarAbsorbingLower I} := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  obtain ⟨v,u,hvx,hxu,hI⟩ := scalar_open_interval_margin R.isOpen hx
  have hu : u ∈ I := hI ⟨(hvx.trans hxu).le,le_rfl⟩
  have hL (n : ℕ) : E.lower n ∈ I :=
    E.inside n ⟨le_rfl, ((E.lower_initial n).trans (E.upper_initial n)).le⟩
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hnull
    R E.lower (fun _ => u) x E.lower_initial (fun _ => hxu) hL (fun _ => hu)
  let τ (n : ℕ) := (Q n).exitNNReal
  let A (n : ℕ) : Set Ω := {ω | (Q n).exitLocation ω = E.lower n}
  let g := scalarFellerPotential a b c k q
  obtain ⟨C,hC⟩ := R.exists_fellerPotential_bound_below_of_lowerSigma_lt_top hc hk hq hu hSigma
  have hMean (n : ℕ) := (Q n).expected_exit_le_of_unit_generator R (E.lower_initial n) hxu
    (hL n) hu g (R.fellerPotential_contDiffOn hc hk hq)
    (fun z hz => R.fellerPotential_generator hc hk hq (R.ordConnected.out (hL n) hu hz))
    C (fun z hz => hC z (R.ordConnected.out (hL n) hu hz) hz.2)
  have hNondvg := ae_not_tendsto_atTop_of_nonnegative_bounded_means (fun n => (Q n).exitReal)
    (fun n => (hMean n).1) (fun n => Eventually.of_forall fun ω => ENNReal.toReal_nonneg)
    (C - g x) (fun n => (hMean n).2)
  have hTrace := ae_all_iff.mpr (fun n =>
    compact_exit_trace_before_interior_lifetime R (E.lower_initial n) hxu
      (R.ordConnected.out (hL n) hu) F (Q n))
  have hEndpoints := ae_all_iff.mpr (fun n =>
    (Q n).exitLocation_endpoints R (E.lower_initial n) hxu hc hk (hL n) hu)
  have hBefore := ae_all_iff.mpr (fun n =>
    (Q n).before_exitNNReal_mem_Ioo R (E.lower_initial n) hxu hc hk (hL n) hu)
  have hOrder : ∀ᵐ ω ∂P, Monotone (fun n => τ n ω) ∧ Antitone (fun n => ω ∈ A n) := by
    filter_upwards [hTrace,hEndpoints,hBefore] with ω hT hE hB
    have hM : Monotone (fun n => τ n ω) := by
      intro n m hnm
      by_contra! hmn
      have h0 := hB n (τ m ω) hmn
      rw [(hT n).2 _ hmn.le, ← (hT m).2 _ le_rfl] at h0
      change (Q m).exitLocation ω ∈ Ioo (E.lower n) u at h0
      rcases hE m with h0' | h0'
      · rw [h0'] at h0
        exact ((not_lt_of_ge (E.lower_antitone hnm)) h0.1).elim
      · rw [h0'] at h0
        exact ((lt_irrefl u) h0.2).elim
    refine ⟨hM, fun n m hnm hMember => ?_⟩
    change (Q m).exitLocation ω = E.lower m at hMember
    change (Q n).exitLocation ω = E.lower n
    rcases hE n with hL' | hU'
    · exact hL'
    · rcases lt_or_eq_of_le (hM hnm) with hlt | he
      · have ho := hB m (τ n ω) hlt
        rw [(hT m).2 _ hlt.le, ← (hT n).2 _ le_rfl] at ho
        change (Q n).exitLocation ω ∈ Ioo (E.lower m) u at ho
        rw [hU'] at ho
        exact ((lt_irrefl u) ho.2).elim
      · have hProj : (Q n).exitLocation ω = (Q m).exitLocation ω := by
          calc
            _ = F.path (τ n ω) ω := (hT n).2 (τ n ω) le_rfl
            _ = F.path (τ m ω) ω := by
              change τ n ω = τ m ω at he
              rw [he]
            _ = _ := ((hT m).2 (τ m ω) le_rfl).symm
        rw [hU',hMember] at hProj
        exact ((E.lower_initial m).trans hxu).ne' hProj |>.elim
  let s := scalarScalePrimitive a b c k
  obtain ⟨D,hD⟩ := R.exists_scalePrimitive_lowerBound_of_lowerSigma_lt_top hc hk hq hSigma
  have hN : 0 < s u - s x := sub_pos.mpr (R.scalePrimitive_strictMonoOn hc hk hx hu hxu)
  have hDen (n : ℕ) : 0 < s u - s (E.lower n) :=
    sub_pos.mpr (R.scalePrimitive_strictMonoOn hc hk (hL n) hu ((E.lower_initial n).trans hxu))
  have hDEn : 0 < s u - D := (hDen 0).trans_le (sub_le_sub_left (hD _ (hL 0)) _)
  let r := (s u - s x) / (s u - D)
  have hr : 0 < r := div_pos hN hDEn
  have hProb (n : ℕ) : ENNReal.ofReal r ≤ P (A n) := by
    have he := ((Q n).exit_endpoint_probabilities R (E.lower_initial n) hxu hc hk (hL n) hu).2
    change (P (A n)).toReal = (s u - s x) / (s u - s (E.lower n)) at he
    have hb : r ≤ (P (A n)).toReal := he ▸
      div_le_div_of_nonneg_left hN.le (hDen n) (sub_le_sub_left (hD _ (hL n)) _)
    simpa only [ENNReal.ofReal_toReal (measure_ne_top P (A n))] using ENNReal.ofReal_le_ofReal hb
  have hA (n : ℕ) : NullMeasurableSet (A n) P :=
    (Q n).lower_exitLocation_nullMeasurableSet R (E.lower_initial n) hxu hc hk (hL n) hu
  have hInter : ENNReal.ofReal r ≤ P (⋂ n, A n) := by
    rw [measure_iInter_of_ae_antitone (hOrder.mono fun _ he => he.2) hA
      ⟨0, measure_ne_top P (A 0)⟩]
    exact le_iInf hProb
  refine (ENNReal.ofReal_pos.mpr hr).trans_le (hInter.trans (measure_mono_ae ?_))
  filter_upwards [hTrace,hOrder,hNondvg,F.path_mem_before_lifetime,F.path_continuousAt_before_lifetime,
    F.finite_lifetime_tendsto_endpoint hnull R] with ω hT hOrder hnd hInside hCont hEndpoint hω
  have hbd : BddAbove (range (fun n => τ n ω)) := by
    by_contra hnb
    have hdiv := tendsto_atTop_atTop_of_monotone' hOrder.1 hnb
    exact hnd (NNReal.tendsto_coe_atTop.mpr hdiv)
  let L := sSup (range (fun n => τ n ω))
  have hLim : Tendsto (fun n => τ n ω) atTop (𝓝 L) := tendsto_atTop_ciSup hOrder.1 hbd
  have hExit (n : ℕ) : F.path (τ n ω) ω = E.lower n := by
    have hm := mem_iInter.mp hω n
    change (Q n).exitLocation ω = E.lower n at hm
    exact ((hT n).2 _ le_rfl).symm.trans hm
  have hLowerLim : Tendsto (fun n => (F.path (τ n ω) ω : EReal)) atTop
      (𝓝 (scalarAbsorbingLower I)) :=
    (scalarInteriorExhaustion_lower_tendsto E).congr fun n => congrArg Real.toEReal (hExit n).symm
  have hLife : ¬ (L : WithTop ℝ≥0) < F.lifetime ω := by
    intro hlt
    have hlim := (continuous_coe_real_ereal.continuousAt.comp (hCont L hlt)).tendsto.comp hLim
    have he := tendsto_nhds_unique hLowerLim hlim
    exact ((scalarAbsorbingLower_lt_coe R.isOpen (hInside L hlt)).ne he)
  have hFinite : F.lifetime ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (not_lt.mp hLife)
  obtain ⟨L',hL'⟩ := WithTop.ne_top_iff_exists.mp hFinite
  have hLle : L ≤ L' := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact WithTop.coe_le_coe.mp ((hT n).1.le.trans_eq hL'.symm)
  have hLL : F.lifetime ω = (L : WithTop ℝ≥0) :=
    le_antisymm (not_lt.mp hLife) ((WithTop.coe_le_coe.mpr hLle).trans_eq hL')
  have hLimLeft : Tendsto (fun n => τ n ω) atTop (𝓝[<] L) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hLim, Eventually.of_forall fun n => ?_⟩
    change τ n ω < L
    exact WithTop.coe_lt_coe.mp ((hT n).1.trans_eq hLL)
  exact ⟨L,hLL,tendsto_nhds_unique ((hEndpoint L hLL).comp hLimLeft) hLowerLim⟩

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
