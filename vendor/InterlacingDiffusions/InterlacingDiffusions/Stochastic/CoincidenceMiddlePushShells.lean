module

public import InterlacingDiffusions.Stochastic.CoincidenceChartFixedTimeHistory
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedOccupationShell
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedPushShellBound

/-! Sum each original reflection push over deterministic shrinking shells.
The earlier upper chart gate and the future stopped chart may differ, so
a detached random coordinate can be covered by an increasing sequence of
larger interior charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 130000
set_option quotPrecheck false
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {ι κ S : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace S]
local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Inc" => (ι → ℝ) × (ι → ℝ) × (ι → ℝ)
local notation "Tail" => C(PositiveTime,V)
local notation "Path" => C(ℝ≥0,V)
local notation "Position" => C(ℝ≥0,Pair)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- The actual individual initial regulator is finite if each strict
restart recovers it by stopped occupation and those occupations have a
common finite absolute-time budget. Chart choice is allowed to depend on
the random initial position. -/
theorem ae_bddBelow_initialPush_of_chart_shell_occupation
    (N : Measure Tail) [IsProbabilityMeasure N] (F : Tail → Position) (hF : Measurable F)
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (Z : ℝ≥0 → Tail → S) (hZ : ∀ t, Measurable (Z t))
    (decode : S → Pair) (hDecode : Measurable decode)
    (hRead : ∀ t : PositiveTime, (fun p => decode (Z t.val p)) =ᵐ[N] fun p => (p t).1)
    (strict : Set S) (hStrictMeas : MeasurableSet strict)
    (hStrict : ∀ t : PositiveTime, ∀ᵐ p ∂N, Z t.val p ∈ strict)
    (J : Kernel S Path) [IsMarkovKernel J]
    (hLaw : ∀ (r : PositiveTime) (D : Set Tail),
      MeasurableSet[entranceHistorySpace Z r.val] D →
      ((N.restrict D).map (restrictCentered r)).map Read =
        (J ∘ₘ ((N.restrict D).map (Z r.val))).map Read)
    (δ : ℕ → ℝ≥0) (hδ : ∀ j, 0 < δ j) (hAnti : StrictAnti δ)
    (hLim : Tendsto δ atTop (𝓝 0))
    (T : ℝ≥0) (hT : 0 < T)
    (upper : C(Pair,ℝ)) (sensor : ℕ → C(Pair,ℝ))
    (hChart : ∀ c z, 0 < sensor c z → 0 < upper z)
    (hInitial : ∀ᵐ p ∂N, ∃ c, 0 < sensor c (F p 0))
    (lower : Bool) (i : ι)
    (hPush : ∀ᵐ p ∂N, Antitone (fun j => physicalPushValue lower i (p ⟨δ j,hδ j⟩)))
    (cost : ℕ → Pair → ℝ≥0∞) (hCost : ∀ n, Measurable (cost n))
    (hRow : ∀ c z, z ∈ strict → 0 < sensor c (decode z) → ∀ t : ℝ≥0, 0 < t →
      TendstoInMeasure (J z) (fun n p => (coincidenceStoppedOccupationPayoff (sensor c) t
        (cost n) (Read p)).toReal) atTop
        (fun p => (coincidenceStoppedPushPayoff (sensor c) t lower i (Read p)).toReal))
    (G : ℕ → ℝ × Tail → ℝ≥0∞) (hG : ∀ n, Measurable (G n))
    (hMajor : ∀ n p (t : ℝ), 0 < t → t ≤ (T : ℝ) →
      (∀ v ≤ t.toNNReal, 0 < upper (F p v)) → cost n (F p t.toNNReal) ≤ G n (t,p))
    (H : ℝ × Tail → ℝ≥0∞)
    (hFin : (∫⁻ q, H q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N)) < ∞)
    (hMean : ∀ n (a b : ℝ), (∫⁻ q, G n q ∂((volume.restrict (Ioc a b)).prod N))
      ≤ ∫⁻ q, H q ∂((volume.restrict (Ioc a b)).prod N)) :
    ∀ᵐ p ∂N, BddBelow (range (fun j => physicalPushValue lower i (p ⟨δ j,hδ j⟩))) := by
  let cut (j : ℕ) : PositiveTime := ⟨δ j,hδ j⟩
  let r (j : ℕ) := cut (j+1)
  let s (j : ℕ) := cut j
  let τ (p : Tail) := continuousChartExit upper T (F p)
  let D (c j : ℕ) : Set Tail := {p | δ j < T ∧ δ (j+1) < τ p ∧ 0 < sensor c (F p (δ (j+1)))}
  let Psh (c j : ℕ) := coincidenceStoppedPushPayoff (sensor c) (δ j-δ (j+1)) lower i
  let pay (c j : ℕ) := (D c j).indicator (fun p => Psh c j (Read (restrictCentered (r j) p)))
  have hD (c j : ℕ) : MeasurableSet (D c j) :=
    (MeasurableSet.const (δ j < T)).inter ((measurableSet_lt measurable_const
      ((measurable_continuousChartExit upper T).comp hF)).inter (measurableSet_lt measurable_const
        ((sensor c).continuous.measurable.comp ((ContinuousMap.measurable_eval _).comp hF))))
  have hPay (c j : ℕ) : Measurable (pay c j) :=
    ((measurable_coincidenceStoppedPushPayoff _ _ _ _).comp
      (measurable_canonicalReflectedPositionPushPaths.comp (measurable_restrictCentered _))).indicator (hD c j)
  have hLocalLaw (c j : ℕ) (hj : δ j < T) :
      (((N.restrict (D c j)).map (restrictCentered (r j))).map Read) =
        (J ∘ₘ ((N.restrict (D c j)).map (Z (r j).val))).map Read := by
    have hr : (r j).val < T := (hAnti (Nat.lt_succ_self j)).trans hj
    obtain ⟨D',hD',hDeq⟩ := exists_entranceHistory_event_ae_eq_chart_survival_of_fixedTime N Z F decode
      hDecode upper T (r j) hr (fun q _ => (hRead q).trans (hPhysical.mono fun _ hp => (hp q).symm))
    let K : Set Tail := {p | 0 < sensor c (decode (Z (r j).val p))}
    have hK : MeasurableSet[entranceHistorySpace Z (r j).val] K := by
      rw [entranceHistorySpace_eq_comap]
      let hist (p : Tail) (t : Ioc (0 : ℝ≥0) (r j).val) := Z t.val p
      let q : Ioc (0 : ℝ≥0) (r j).val := ⟨(r j).val,(r j).property,le_rfl⟩
      have hZ' : Measurable[MeasurableSpace.comap hist inferInstance] (Z (r j).val) :=
        (measurable_pi_apply q).comp (@comap_measurable _ _ inferInstance hist)
      exact measurableSet_lt measurable_const
        ((sensor c).continuous.measurable.comp (hDecode.comp hZ'))
    have hEq : D' ∩ K =ᵐ[N] D c j := by
      filter_upwards [hDeq,hRead (r j),hPhysical] with p hp hpr hP
      change ((p ∈ D') ∧ 0 < sensor c (decode (Z (r j).val p))) =
        (δ j < T ∧ δ (j+1) < τ p ∧ 0 < sensor c (F p (δ (j+1))))
      rw [hp,hpr,← hP (r j)]
      simp only [hj,true_and]
      rfl
    simpa only [Measure.restrict_congr_set hEq] using hLaw (r j) (D' ∩ K) (hD'.inter hK)
  have hRowHere (c j : ℕ) : ∀ᵐ z ∂(N.restrict (D c j)).map (Z (r j).val),
      z ∈ strict ∧ 0 < sensor c (decode z) := by
    have hSet : MeasurableSet {z : S | z ∈ strict ∧ 0 < sensor c (decode z)} :=
      hStrictMeas.inter (measurableSet_lt measurable_const ((sensor c).continuous.measurable.comp hDecode))
    apply (ae_map_iff (hZ _).aemeasurable hSet).mpr
    filter_upwards [ae_restrict_mem (hD c j),ae_restrict_of_ae (hStrict (r j)),
      ae_restrict_of_ae (hRead (r j)),ae_restrict_of_ae hPhysical] with p hp hs hR hP
    refine ⟨hs,?_⟩
    rw [hR,← hP (r j)]
    exact hp.2.2
  let budget (j : ℕ) := ∫⁻ q in {p : ℝ × Tail | p.1 ∈
      Ioc (δ (j+1) : ℝ) (δ j : ℝ) ∩ Ioc (0 : ℝ) (T : ℝ)}, H q ∂volume.prod N
  have hLin (c j : ℕ) : (∫⁻ p, pay c j p ∂N) ≤ budget j := by
    rw [lintegral_indicator (hD c j)]
    by_cases hj : δ j < T
    · have hrs : (r j).val ≤ (s j).val := (hAnti (Nat.lt_succ_self j)).le
      have hJ : 0 < δ j-δ (j+1) := tsub_pos_of_lt (hAnti (Nat.lt_succ_self j))
      have hPast : ∀ᵐ p ∂N.restrict (D c j), ∀ v ≤ (r j).val, 0 < upper (F p v) := by
        filter_upwards [ae_restrict_mem (hD c j)] with p hp
        exact (continuousChartExit_survives_iff upper ((hAnti (Nat.lt_succ_self j)).trans hj) (F p)).mp hp.2.1
      have he : budget j = ∫⁻ q, H q ∂((volume.restrict
          (Ioc ((r j).val : ℝ) ((s j).val : ℝ))).prod N) := by
        rw [Measure.restrict_prod_eq_prod_univ]
        refine congrArg (fun D' => ∫⁻ q in D', H q ∂volume.prod N) ?_
        ext q
        change (q.1 ∈ Ioc (δ (j+1) : ℝ) (δ j : ℝ) ∧ q.1 ∈ Ioc (0 : ℝ) (T : ℝ)) ↔
          q.1 ∈ Ioc (δ (j+1) : ℝ) (δ j : ℝ) ∧ q.2 ∈ (univ : Set Tail)
        have ht : (δ j : ℝ) ≤ T := by exact_mod_cast hj.le
        constructor
        · exact fun h => ⟨h.1,mem_univ _⟩
        · exact fun h => ⟨h.1,⟨(δ (j+1)).coe_nonneg.trans_lt h.1.1,h.1.2.trans ht⟩⟩
      apply lintegral_stopped_push_shell_le_of_row_limit N (D c j) (r j) J
        (Z (r j).val) (sensor c) (δ j-δ (j+1)) lower i cost hCost _ (hLocalLaw c j hj)
        ((hRowHere c j).mono fun z hz => hRow c z hz.1 hz.2 _ hJ)
      intro n
      rw [he]
      exact (lintegral_stoppedOccupation_shell_le_absolute N F hPhysical (sensor c) upper
        (hChart c) (r j) (s j) hrs (D c j) hPast (cost n) (G n) (hG n)
        (fun p t hl hu hgood => hMajor n p t ((δ (j+1)).coe_nonneg.trans_lt hl)
          (hu.trans (by exact_mod_cast hj.le)) hgood)).trans (hMean n _ _)
    · have he : D c j = ∅ := by ext p; simp [D,hj]
      rw [he]
      simp
  refine ae_bddBelow_of_summable_chart_push_shells N
    (fun j p => physicalPushValue lower i (p (cut j))) hPush pay hPay ?_ ?_
  · intro c
    exact ((ENNReal.tsum_le_tsum (hLin c)).trans
      (tsum_lintegral_restart_shell_le N δ hAnti.antitone T H)).trans_lt hFin
  · filter_upwards [hInitial,hPhysical] with p hp hP
    obtain ⟨c,hc⟩ := hp
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ≥0), 0 < sensor c (F p t) :=
      (((sensor c).continuous.comp (F p).continuous).tendsto 0)
        (isOpen_Ioi.mem_nhds hc)
    obtain ⟨v,hv,hV⟩ := NNReal.nhds_zero_basis.mem_iff.mp hn
    have hNear : ∀ᶠ j in atTop, δ j < min v T :=
      hLim.eventually (Iio_mem_nhds (lt_min hv hT))
    obtain ⟨j,hj⟩ := eventually_atTop.mp hNear
    refine ⟨c,j,?_⟩
    intro n hnj
    have hn' := hj n hnj
    have hLive (t : ℝ≥0) (ht : t ≤ δ n) : 0 < sensor c (F p t) :=
      hV (ht.trans_lt (hn'.trans_le (min_le_left _ _)))
    have hRest : δ (n+1) < τ p := (continuousChartExit_survives_iff upper
      ((hAnti (Nat.lt_succ_self n)).trans (hn'.trans_le (min_le_right _ _))) (F p)).mpr
      (fun t ht => hChart _ _ (hLive t (ht.trans (hAnti.antitone (Nat.le_succ n)))))
    have hMem : p ∈ D c n := ⟨hn'.trans_le (min_le_right _ _),hRest,
      hLive _ (hAnti.antitone (Nat.le_succ n))⟩
    rw [show pay c n p = Psh c n (Read (restrictCentered (r n) p)) from indicator_of_mem hMem _]
    exact coincidenceStoppedPushPayoff_restrictCentered_eq_of_chart (sensor c)
      (r := r n) (s := s n) (hAnti.antitone (Nat.le_succ n)) lower i p
      (fun t _ ht => by rw [← hP t]; exact hLive _ ht)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
