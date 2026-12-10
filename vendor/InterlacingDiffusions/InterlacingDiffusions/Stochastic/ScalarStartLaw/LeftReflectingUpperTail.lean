module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RightRegularInitialBoundaryTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerEntranceLimit

/-! A compact terminal observation of a left-reflecting scalar path
requires a surviving crossing of an interior anchor. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I true wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise

include hc hk in
set_option maxHeartbeats 1800000 in
/-- A live left-reflecting path observed below an interior anchor has
crossed that anchor while its identical interior-killed path was alive. -/
theorem leftReflecting_kernel_lowerSet_le_hitAnchor
    (x q : I) (hqx : q.val < x.val) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) (hAq : A ⊆ Iic q.val) :
    κ t x.val A ≤ P ((U.interior x).hitsInteriorLevelBy q.val t) := by
  let J := exhaustionAtStart E (startingStage E x) (mem_startingStage E x)
  let X : ScalarInteriorFamily P B hB ℱ hBa hind a b J := U.interior x
  let xw : ↑(insert wall I : Set ℝ) := ⟨x.val,Or.inr x.property⟩
  let Y := F.actual xw
  have hU (n : ℕ) : J.upper n ∈ I :=
    J.inside n ⟨((J.lower_initial n).trans (J.upper_initial n)).le,le_rfl⟩
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) R (fun _ => q.val) J.upper x.val (fun _ => hqx)
    J.upper_initial (fun _ => q.property) hU
  have hTrace := ae_all_iff.mpr (fun n => compact_exit_trace_before_interior_lifetime R
    hqx (J.upper_initial n) (R.ordConnected.out q.property (hU n)) X (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R hqx (J.upper_initial n)
    hc hk q.property (hU n))
  have hBefore := ae_all_iff.mpr (fun n => (Q n).path_mem_Ioo_of_lt_exitNNReal R hqx
    (J.upper_initial n) hc hk q.property (hU n))
  have hMeas : Measurable (Y.path t) := ((Y.path_adapted t).mono (ℱ.le t)).measurable
  change F.realStartKernel hNull R D L hb hρ hNoise (x.val,t) A ≤ _
  rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise _ (Or.inr x.property),
    OneWallLifetimeKernelFamily.law, Measure.map_apply hMeas hA, Measure.restrict_apply (hMeas hA)]
  apply measure_mono_ae
  filter_upwards [Y.path_mem_prefix,Y.agrees_before_interior_lifetime X R D,hTrace,hEnd,hBefore]
    with ω hY hAgree hTr hEn hB hω
  have hqω : Y.path t ω ≤ q.val := hAq hω.1
  obtain ⟨j,hj⟩ := (Y.clock_lt_lifetime_coverage ω t).mp hω.2
  let c₀ := (F.startingExhaustion xw).cutoff j
  obtain ⟨n,hn⟩ := J.covers c₀ ((F.startingExhaustion xw).cutoff_mem j)
  have hBelow (s : ℝ≥0) (hs : s ≤ t) : Y.path s ω < J.upper n :=
    ((hY j s (hs.trans hj.le)).2).trans_lt hn.2
  have hQY (s : ℝ≥0) (hs : s ≤ (Q n).exitNNReal ω) : (Q n).path s ω = Y.path s ω := by
    have hLifeX : (s : WithTop ℝ≥0) < X.lifetime ω :=
      (WithTop.coe_le_coe.mpr hs).trans_lt (hTr n).1
    exact ((hTr n).2 s hs).trans (hAgree s hLifeX).2.symm
  have he : (Q n).exitNNReal ω ≤ t := by
    by_contra! hlt
    have h := (hB n t hlt).1
    rw [hQY t hlt.le] at h
    exact (not_lt_of_ge hqω) h
  have hq : (Q n).exitLocation ω = q.val := (hEn n).resolve_right fun h => by
    have hlt := hBelow ((Q n).exitNNReal ω) he
    rw [← hQY _ le_rfl] at hlt
    change (Q n).exitLocation ω < J.upper n at hlt
    exact (not_lt_of_ge h.ge) hlt
  exact ⟨(Q n).exitNNReal ω,he,(hTr n).1,((hTr n).2 _ le_rfl).symm.trans hq⟩

include U hc hk in
/-- The reflected scalar kernel puts uniformly vanishing mass on a
compact interior terminal set as its start approaches the opposite
no-entrance endpoint. The bound is uniform down to time zero. -/
theorem eventually_leftReflecting_kernel_compact_lt_of_upperN
    (q₀ : I) (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)
    {A : Set ℝ} (hA : IsCompact A) (hAI : A ⊆ I)
    (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t ≤ T, κ t x.val A < ε := by
  by_cases hA₀ : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hA₀]
    exact Eventually.of_forall (fun _ _ _ => by simpa using hε)
  let m := sSup A
  have hm := hA.sSup_mem hA₀
  obtain ⟨l,q,hl,hq,hJ⟩ := scalar_open_interval_margin R.isOpen (hAI hm)
  let anchor : I := ⟨q,hJ ⟨(hl.trans hq).le,le_rfl⟩⟩
  have hNq := (R.fellerUpperN_eq_top_iff_anchor hc hk q₀.property anchor.property).mp hN
  have hHit := U.tendsto_lowerHitBy_of_upperN R (fun N _ hN => hNull N hN) hc hk
    anchor.property hNq T
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingUpper I)).eventually
      (lt_mem_nhds (coe_lt_scalarAbsorbingUpper R.isOpen anchor.property)),
    hHit.eventually (gt_mem_nhds hε)] with x hx hh t ht
  have hx' := EReal.coe_lt_coe_iff.mp hx
  have hbound := F.leftReflecting_kernel_lowerSet_le_hitAnchor U R D hNull L hb hρ hNoise
    hc hk x anchor hx' t hA.measurableSet (fun z hz => (le_csSup hA.bddAbove hz).trans hq.le)
  refine hbound.trans_lt (lt_of_le_of_lt (measure_mono ?_) hh)
  exact fun ω ⟨s,hs,hlife,he⟩ => ⟨s,hs.trans ht,hlife,he⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
