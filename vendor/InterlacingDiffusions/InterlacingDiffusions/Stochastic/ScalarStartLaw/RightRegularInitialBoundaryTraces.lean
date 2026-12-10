module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualInitialBoundaryTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSmallTimeRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeElapsed
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityTrace

/-! The actual scalar left-endpoint traces when the right wall reflects. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I false wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

include G R D hNull L hb hρ hNoise hc hk in
/-- The actual reflected-primal CDF tends to one at the opposite left start.
Its Siegmund tail includes the actual upper absorbing dual atom. -/
theorem absorbedRealCDF_startLowerExhaustion_tendsto_one
    (v y : I) (hN : scalarFellerLowerN a b I c k v.val = ⊤)
    (t : ℝ≥0) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun j => F.absorbedRealCDF t (J.lower j) y.val) atTop (𝓝 1) := by
  let μ : Measure EReal := (G.interior y).absorbedLaw t
  let : IsProbabilityMeasure μ := (G.interior y).absorbedLaw_probability t
  let hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N :=
    fun N _ hN => hNull N hN
  have hkDual : 0 < 1/(a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hSigmaD : scalarFellerLowerSigma a (fun z => deriv a z-b z) I c
      (1/(a c*k)) v.val = ⊤ :=
    (R.dual_fellerLowerSigma_eq_lowerN hc hk v.property).trans hN
  have hAtom : μ {scalarAbsorbingLower I} = 0 :=
    (G.interior y).absorbedLaw_lower_atom_eq_zero_of_fellerSigma_eq_top R.dual
      hnull hc hkDual v.property hSigmaD t
  have hIic : μ (Iic (scalarAbsorbingLower I)) = 0 :=
    ((G.interior y).absorbedLaw_Iic_lower_eq_singleton R.dual hnull t).trans hAtom
  have hFull : μ.real (Ioi (scalarAbsorbingLower I)) = 1 := by
    rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,
      measureReal_def,hIic,ENNReal.toReal_zero,sub_zero]
  have hTrace := tailMeasureReal_lower_cutoff_tendsto J R.isOpen μ
  rw [hFull] at hTrace
  apply hTrace.congr
  intro j
  have hx : J.lower j ∈ I :=
    J.inside j (left_mem_Icc.mpr ((J.lower_initial j).trans (J.upper_initial j)).le)
  exact (F.dual_absorbedTail_eq_CDF G hNull R D L hb hρ hNoise hc hk v.property
    (Or.inr hN) t ⟨J.lower j,hx⟩ y).symm

include hNull R D L hb hρ hNoise in
/-- The surviving observation in a terminal set, restricted to a stopped
hit of an interior anchor, has mass bounded by the local envelope for
the anchor's actual elapsed rows times the stopped event mass. -/
private theorem rightRegular_measure_alive_terminal_inter_stoppedHit_le
    (x q : I) (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) (C : ℝ≥0∞)
    (hBnd : ∀ s ≤ t, F.realTimeKernel hNull R D L hb hρ hNoise s q.val A ≤ C)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {V : Set Ω} (hV : MeasurableSet[hr.measurableSpace] V)
    (hCap : ∀ ω, r ω ≤ t)
    (hHit : ∀ᵐ ω ∂P, ω ∈ V → (r ω : WithTop ℝ≥0) < (F.actual ⟨x.val,Or.inr x.property⟩).lifetime ω ∧
      (F.actual ⟨x.val,Or.inr x.property⟩).path (r ω) ω = q.val) :
    P ({ω | (F.actual ⟨x.val,Or.inr x.property⟩).path t ω ∈ A ∧ (t : WithTop ℝ≥0) < (F.actual ⟨x.val,Or.inr x.property⟩).lifetime ω} ∩ V)
      ≤ C * P V := by
  let X := F.actual ⟨x.val,Or.inr x.property⟩
  let s (ω : Ω) := t-r ω
  let Evt := {ω | X.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < X.lifetime ω}
  let K := F.realStartKernel hNull R D L hb hρ hNoise
  have hs : Measurable[hr.measurableSpace] s := by
    let : MeasurableSpace Ω := hr.measurableSpace
    exact measurable_const.sub (stopping_time_nnreal_stopped_measurable hr)
  have hsum (ω : Ω) : r ω+s ω=t := add_tsub_cancel_of_le (hCap ω)
  have hD₀ := hr.measurableSpace_le _ hV
  have hLive : V ∩ {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω} =ᵐ[P] V := by
    filter_upwards [hHit] with ω hω
    exact propext ⟨fun h => h.1, fun h => ⟨h,(hω h).1⟩⟩
  have hLaw := F.restart_of_finite_stoppingTime_elapsed hNull R D L hb hρ hNoise ⟨x.val,Or.inr x.property⟩ hr s hs hV
  simp only [hsum] at hLaw
  rw [Measure.restrict_congr_set hLive] at hLaw
  let Z (ω : Ω) := (X.path (r ω) ω,s ω)
  have hZm : Measurable Z :=
    (X.measurable_path_observation r (stopping_time_nnreal_measurable hr)).prodMk
      (hs.mono hr.measurableSpace_le le_rfl)
  have hYm : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  calc
    P (Evt ∩ V) =
        (Measure.map (X.path t) (P.restrict (V ∩ {ω | (t : WithTop ℝ≥0) < X.lifetime ω}))) A := by
      rw [Measure.map_apply hYm hA, Measure.restrict_apply (hYm hA)]
      congr 1
      ext ω
      change (X.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < X.lifetime ω) ∧ ω ∈ V ↔
        X.path t ω ∈ A ∧ ω ∈ V ∧ (t : WithTop ℝ≥0) < X.lifetime ω
      tauto
    _ = ∫⁻ ω in V, K (Z ω) A ∂P := by
      rw [hLaw, Measure.bind_apply hA K.measurable.aemeasurable]
      exact lintegral_map (K.measurable_coe hA) hZm
    _ ≤ C * P V := by
      have hh : ∀ᵐ ω ∂P.restrict V, K (Z ω) A ≤ C := by
        apply (ae_restrict_iff' hD₀).mpr
        filter_upwards [hHit] with ω hω hw
        have hEq := (hω hw).2
        change F.realStartKernel hNull R D L hb hρ hNoise (X.path (r ω) ω,s ω) A ≤ C
        rw [hEq]
        exact hBnd _ (tsub_le_self)
      exact (lintegral_mono_ae hh).trans_eq (by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter])

include hNull R D L hb hρ hNoise hc hk in
private theorem rightRegular_kernel_le_hitAnchor_of_compact_sequence
    (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (x q : I) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) (C : ℝ≥0∞)
    (hBnd : ∀ s ≤ t, F.realTimeKernel hNull R D L hb hρ hNoise s q.val A ≤ C)
    (l u : ℕ → ℝ) (hlx : ∀ n, l n < x.val) (hxu : ∀ n, x.val < u n)
    (hlI : ∀ n, l n ∈ I) (huI : ∀ n, u n ∈ I) (hqWall : ∀ n, q.val = l n ∨ q.val = u n)
    (Q : ∀ n, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b (l n) (u n) x.val)
    (hReach : ∀ᵐ ω ∂P, (F.actual ⟨x.val,Or.inr x.property⟩).path t ω ∈ A →
      (t : WithTop ℝ≥0) < (F.actual ⟨x.val,Or.inr x.property⟩).lifetime ω →
      ∀ᶠ n in atTop, (Q n).exitNNReal ω ≤ t ∧ (Q n).exitLocation ω = q.val) :
    F.realTimeKernel hNull R D L hb hρ hNoise t x.val A ≤ C * P ((U.interior x).hitsInteriorLevelBy q.val t) := by
  let X := U.interior x
  let Y := F.actual ⟨x.val,Or.inr x.property⟩
  let V := {ω | Y.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < Y.lifetime ω}
  have hex (n : ℕ) := (Q n).exists_capped_exit_wall_event R (hlx n) (hxu n) hc hk
    (hlI n) (huI n) (hqWall n) t
  choose r hr Vhit hVhit hCap hExact using hex
  have hHit (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ Vhit n →
      (r n ω : WithTop ℝ≥0) < X.lifetime ω ∧ X.path (r n ω) ω = q.val := by
    filter_upwards [hExact n, compact_exit_trace_before_interior_lifetime R (hlx n) (hxu n)
      (R.ordConnected.out (hlI n) (huI n)) X (Q n)] with ω hE hTr hw
    have hl := (hE.1.mp hw).2
    rw [hE.2 hw]
    exact ⟨hTr.1, (hTr.2 _ le_rfl).symm.trans hl⟩
  have hDa (n : ℕ) : P (Vhit n) ≤ P (X.hitsInteriorLevelBy q.val t) := by
    apply measure_mono_ae
    filter_upwards [hHit n] with ω hω hw
    exact ⟨r n ω, hCap n ω, (hω hw).1, (hω hw).2⟩
  have hReflect := Y.agrees_before_interior_lifetime X R D
  have hDn (n : ℕ) : 1 * P (V ∩ Vhit n) ≤ C * P (X.hitsInteriorLevelBy q.val t) := by
    rw [one_mul]
    exact (F.rightRegular_measure_alive_terminal_inter_stoppedHit_le R D hNull L hb hρ hNoise x q t hA C hBnd
      (hr n) (hVhit n) (hCap n) (by
        filter_upwards [hHit n,hReflect] with ω hh ha hw
        have he := ha (r n ω) (hh hw).1
        exact ⟨he.1,he.2.trans (hh hw).2⟩)).trans (mul_le_mul_of_nonneg_left (hDa n) bot_le)
  have hAct : P V ≤ C * P (X.hitsInteriorLevelBy q.val t) := by
    have hEvent : ∀ᵐ ω ∂P, ω ∈ V → ∀ᶠ n in atTop, ω ∈ V ∩ Vhit n := by
      filter_upwards [hReach, ae_all_iff.mpr hExact] with ω hω hE hw
      filter_upwards [hω hw.1 hw.2] with n hn
      exact ⟨hw,(hE n).1.mpr hn⟩
    simpa only [one_mul] using mul_measure_le_of_ae_eventually hEvent hDn
  have hMeas : Measurable (Y.path t) := ((Y.path_adapted t).mono (ℱ.le t)).measurable
  change F.realStartKernel hNull R D L hb hρ hNoise (x.val,t) A ≤ _
  rwa [F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise _ (Or.inr x.property),
    OneWallLifetimeKernelFamily.law, Measure.map_apply hMeas hA, Measure.restrict_apply (hMeas hA)]

include hNull R D L hb hρ hNoise hc hk in
/-- To reach a terminal set above an interior point, the actual reflected
path first reaches that point before the original interior lifetime. -/
private theorem rightRegular_kernel_upperSet_le_hitAnchor_mul
    (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (x q : I) (hxq : x.val < q.val) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) (hAq : A ⊆ Ici q.val) (C : ℝ≥0∞)
    (hBnd : ∀ s ≤ t, F.realTimeKernel hNull R D L hb hρ hNoise s q.val A ≤ C) :
    F.realTimeKernel hNull R D L hb hρ hNoise t x.val A ≤ C * P ((U.interior x).hitsInteriorLevelBy q.val t) := by
  let J := exhaustionAtStart E (startingStage E x) (mem_startingStage E x)
  let X : ScalarInteriorFamily P B hB ℱ hBa hind a b J := U.interior x
  let xw : ↑(insert wall I : Set ℝ) := ⟨x.val,Or.inr x.property⟩
  let Y := F.actual xw
  have hL (n : ℕ) : J.lower n ∈ I :=
    J.inside n ⟨le_rfl,((J.lower_initial n).trans (J.upper_initial n)).le⟩
  have hn (N : Set Ω) (_ : MeasurableSet N) (hN : P N = 0) := hNull N hN
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hn
    R J.lower (fun _ => q.val) x.val J.lower_initial (fun _ => hxq) hL (fun _ => q.property)
  apply F.rightRegular_kernel_le_hitAnchor_of_compact_sequence R D hNull L hb hρ hNoise hc hk
    U x q t hA C hBnd J.lower (fun _ => q.val) J.lower_initial (fun _ => hxq)
    hL (fun _ => q.property) (fun _ => Or.inr rfl) Q
  have hTrace := ae_all_iff.mpr (fun n => compact_exit_trace_before_interior_lifetime R
    (J.lower_initial n) hxq (R.ordConnected.out (hL n) q.property) X (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R (J.lower_initial n) hxq hc hk
    (hL n) q.property)
  have hBefore := ae_all_iff.mpr (fun n => (Q n).path_mem_Ioo_of_lt_exitNNReal R
    (J.lower_initial n) hxq hc hk (hL n) q.property)
  filter_upwards [Y.path_mem_prefix,Y.agrees_before_interior_lifetime X R D,hTrace,hEnd,hBefore]
    with ω hY hAgree hTr hEn hB hω hLife
  have hqω : q.val ≤ Y.path t ω := hAq hω
  obtain ⟨j,hj⟩ := (Y.clock_lt_lifetime_coverage ω t).mp hLife
  let c₀ := (F.startingExhaustion xw).cutoff j
  obtain ⟨N,hN⟩ := J.covers c₀ ((F.startingExhaustion xw).cutoff_mem j)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hAbove (s : ℝ≥0) (hst : s ≤ t) : J.lower n < Y.path s ω :=
    ((J.lower_antitone hn).trans_lt hN.1).trans_le (hY j s (hst.trans hj.le)).1
  have hQY (s : ℝ≥0) (hs : s ≤ (Q n).exitNNReal ω) : (Q n).path s ω = Y.path s ω := by
    have hLifeX : (s : WithTop ℝ≥0) < X.lifetime ω :=
      (WithTop.coe_le_coe.mpr hs).trans_lt (hTr n).1
    exact ((hTr n).2 s hs).trans (hAgree s hLifeX).2.symm
  have he : (Q n).exitNNReal ω ≤ t := by
    by_contra! hlt
    have h := (hB n t hlt).2
    rw [hQY t hlt.le] at h
    exact (not_lt_of_ge hqω) h
  refine ⟨he,(hEn n).resolve_left fun hl => ?_⟩
  have h := hAbove ((Q n).exitNNReal ω) he
  rw [← hQY _ le_rfl] at h
  change J.lower n < (Q n).exitLocation ω at h
  rw [hl] at h
  exact (lt_irrefl _) h

variable (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (v₀ u v : I)
  (huv : u.val < v.val) (hN : scalarFellerLowerN a b I c k v₀.val = ⊤)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise

include U G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
set_option maxHeartbeats 1800000 in
/-- A separated interior anchor yields a uniform positive-time density
bound on a neighborhood of the terminal point to its right. -/
private theorem rightRegular_exists_actualDensity_upperEnvelope
    (q y : I) (hqy : q.val < y.val) (T : ℝ≥0) :
    ∃ V : Set ℝ, IsOpen V ∧ y.val ∈ V ∧ V ⊆ I ∧ V ⊆ Ioi q.val ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ≥0, 0 < s → s ≤ T → ∀ z ∈ V, p s u v q.val z ≤ M := by
  obtain ⟨l,l',hl,hl',hLl⟩ := scalar_open_interval_margin R.isOpen q.property
  obtain ⟨r',r,hr',hr,hRr⟩ := scalar_open_interval_margin R.isOpen y.property
  have hlI := hLl (left_mem_Icc.mpr (hl.trans hl').le)
  have hrI := hRr (right_mem_Icc.mpr (hr'.trans hr).le)
  let β := (y.val+r)/2
  let δ := (y.val-q.val)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hqy)
  have hyβ : y.val < β := by dsimp [β]; linarith
  have hβr : β < r := by dsimp [β]; linarith
  have hqβ : q.val ≤ β := (hqy.trans hyβ).le
  have hJ := R.ordConnected.out hlI hrI
  let V := Ioo ((q.val+y.val)/2) β
  have hyV : y.val ∈ V := ⟨by linarith,hyβ⟩
  have hV (z : ℝ) (hz : z ∈ V) : z ∈ Icc q.val β := by
    exact ⟨by dsimp [V] at hz; linarith [hz.1],hz.2.le⟩
  have hVq (z : ℝ) (hz : z ∈ V) : q.val < z := by
    dsimp [V] at hz
    linarith [hz.1]
  have hβI : Icc q.val β ⊆ I := (Icc_subset_Icc hl.le hβr.le).trans hJ
  obtain ⟨_,_,A,hA,hBound⟩ :=
    F.actualOneWallBlockA_local_separated_small_time_bounds U G R D hNull hc hk
      L hb hρ hNoise v₀ u v huv (Or.inr hN) hl hqβ hβr hJ hδ
  let e (z : ℝ × ℝ) : ℝ × ℝ × ℝ := (z.1,q.val,z.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hCont := (F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk
    L hb hρ hNoise v₀ u v huv (Or.inr hN)).comp he.continuousOn
      (fun z (hz : z ∈ Icc (1:ℝ) (max 1 (T:ℝ)) ×ˢ Icc q.val β) =>
        ⟨zero_lt_one.trans_le hz.1.1,Or.inr q.property,hβI hz.2⟩)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hCont
  refine ⟨V,isOpen_Ioo,hyV,fun z hz => hβI (hV z hz),hVq,max (A 0) B,
    (hA 0).trans (le_max_left _ _),?_⟩
  intro s hs hsT z hz
  by_cases h : s ≤ 1
  · have hSep : δ ≤ |z-q.val| := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hVq z hz).le)]
      dsimp [V] at hz
      dsimp [δ]
      linarith [hz.1]
    have hh := ((hBound s hs h q ⟨z,hβI (hV z hz)⟩ ⟨le_rfl,hqβ⟩ (hV z hz)).2 hSep) 0
    rw [pow_zero,mul_one] at hh
    exact (le_abs_self _).trans (hh.trans (le_max_left _ _))
  · have he' : ((s:ℝ),z) ∈ Icc (1:ℝ) (max 1 (T:ℝ)) ×ˢ Icc q.val β :=
      ⟨⟨by exact_mod_cast le_of_lt (lt_of_not_ge h),
        (NNReal.coe_le_coe.mpr hsT).trans (le_max_right _ _)⟩,hV z hz⟩
    have hh := hB _ he'
    simpa only [Function.comp_apply,e,Real.toNNReal_coe,Real.norm_eq_abs] using
      (le_abs_self (p s u v q.val z)).trans
        ((show |p s u v q.val z| ≤ B from by
          simpa only [Function.comp_apply,e,Real.toNNReal_coe,Real.norm_eq_abs] using hh).trans
          (le_max_right _ _))

include U G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
set_option maxHeartbeats 1800000 in
/-- The actual right-reflecting upper density tends to zero as its start
approaches the opposite natural or exit endpoint. -/
theorem averagedDensity_tendsto_zero_physLower
    (y : I) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x : I => p t u v x.val y.val)
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
  obtain ⟨l,r,hly,hyr,hJ⟩ := scalar_open_interval_margin R.isOpen y.property
  let q : I := ⟨l,hJ ⟨le_rfl,(hly.trans hyr).le⟩⟩
  have hNq := (R.fellerLowerN_eq_top_iff_anchor hc hk v₀.property q.property).mp hN
  obtain ⟨V,hV,hyV,hVI,hVq,M,hM,hEnv⟩ :=
    F.rightRegular_exists_actualDensity_upperEnvelope G R D hNull L hb hρ hNoise hc hk U v₀ u v huv hN q y hly t
  have hRow (s : ℝ≥0) (hs : 0 < s) (x : I) :=
    F.indicator_averagedDensity_realTimeKernel_properties G R D hNull hc hk
      L hb hρ hNoise v₀ u v huv (Or.inr hN) hs (Or.inr x.property)
  have hAnchor {A : Set ℝ} (hA : MeasurableSet A) (hAV : A ⊆ V)
      (s : ℝ≥0) (hst : s ≤ t) : κ s q.val A ≤ ENNReal.ofReal M * volume A := by
    rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs
    · change F.realStartKernel hNull R D L hb hρ hNoise (q.val,0) A ≤ _
      rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise _ (Or.inr q.property),
        F.law_zero,Measure.dirac_apply' _ hA,indicator_of_notMem (fun h => (lt_irrefl q.val) (show q.val < q.val from hVq (hAV h)))]
      exact bot_le
    · rw [(hRow s hs q).2.2.2,withDensity_apply _ hA]
      have hDom : ∀ᵐ z ∂volume.restrict A,
          ENNReal.ofReal (I.indicator (p s u v q.val) z) ≤ ENNReal.ofReal M := by
        filter_upwards [ae_restrict_mem hA] with z hz
        rw [indicator_of_mem (hVI (hAV hz))]
        exact ENNReal.ofReal_le_ofReal (hEnv s hs hst z (hAV hz))
      exact (lintegral_mono_ae hDom).trans_eq (by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter])
  let H (x : I) := (U.interior x).hitsInteriorLevelBy q.val t
  have hBound (x : I) (hxq : x.val < q.val) : p t u v x.val y.val ≤ M * P.real (H x) := by
    let d := I.indicator (p t u v x.val)
    have hC := F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk
      L hb hρ hNoise v₀ u v huv (Or.inr hN)
    let e (z : ℝ) : ℝ × ℝ × ℝ := (t,x.val,z)
    have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hd : ContinuousOn d I := by
      apply (hC.comp he.continuousOn (fun z (hz : z ∈ I) => ⟨t.coe_pos.mpr ht,Or.inr x.property,hz⟩)).congr
      intro z hz
      simp only [d,indicator_of_mem hz,Function.comp_apply,e,Real.toNNReal_coe]
    rw [← indicator_of_mem y.property (p t u v x.val)]
    apply density_point_le_of_local_mass_le (κ t x.val) d (hRow t ht x).2.2.2 hV hyV
      (mul_nonneg hM ENNReal.toReal_nonneg) (hd.continuousAt (R.isOpen.mem_nhds y.property))
    intro A hAV hA
    calc
      _ ≤ (ENNReal.ofReal M * volume A) * P (H x) :=
        F.rightRegular_kernel_upperSet_le_hitAnchor_mul R D hNull L hb hρ hNoise hc hk
          U x q hxq t hA (fun z hz => mem_Ici.mpr (show q.val < z from hVq (hAV hz)).le) _ (hAnchor hA hAV)
      _ = _ := by
        rw [ENNReal.ofReal_mul hM,ENNReal.ofReal_toReal (measure_ne_top _ _)]
        ac_rfl
  have hHit := U.tendsto_upperHitBy_of_lowerN R (fun N _ h => hNull N h) hc hk q.property hNq t
  have hLim : Tendsto (fun x : I => M * P.real (H x))
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hHit
    simpa only [H,Function.comp_def,measureReal_def,ENNReal.toReal_zero,mul_zero] using h.const_mul M
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingLower I)).eventually
    (gt_mem_nhds (scalarAbsorbingLower_lt_coe R.isOpen q.property)),hLim.eventually (gt_mem_nhds hε)]
    with x hx h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (F.averagedDensity_nonneg_insertWall G R D hNull hc hk
    L hb hρ hNoise v₀ u v huv (Or.inr hN) ht (Or.inr x.property) y.property)]
  exact (hBound x (EReal.coe_lt_coe_iff.mp hx)).trans_lt h


end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
