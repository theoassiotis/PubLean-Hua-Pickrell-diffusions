module

public import InterlacingDiffusions.Stochastic.TwoLevelActualKilledBlock
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYJoinedBlockMean

/-! The literal backward block on a constructed compact prefix, its
interior collision trace, and the exact conditional mean through the
opposite unequal killing clock. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoLevelCompactStage
open ScalarStartLaw

variable {Ω Ω₀ A : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {nx n : ℕ} [Nonempty (Fin nx)]
  (B : (Fin nx ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → I) (δ : ℕ → ℝ)
  (outer inner : ScalarInteriorExhaustion I (y 0))
  (S : ∀ j, CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun r => Real.sqrt (2*a r)) b
    (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
    (lower F w δ outer j) (upper F w δ outer j) (fun i _ => (x i).val))

set_option quotPrecheck false
local notation "κ" => clock F w x δ outer inner S
local notation "X" => rawX F w x δ outer S

local notation "raw" => rawState B hB ℱ hBa hind F w x δ outer S
local notation "τ" => lifetime F w x δ outer inner S
local notation "Xp" => path F w x δ outer S
local notation "Lp" => lowerPush F w x δ outer S
local notation "Up" => upperPush F w x δ outer S

local notation "Z" => state B hB ℱ hBa hind F w x δ outer S
local notation "z₀" => (Sum.elim (fun i => (x i).val) y)

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w x δ outer inner S j ω → ∀ i,
    rawX F w x δ outer S j t ω i = path F w x δ outer S t ω i ∧
      ((S j).equation i).lowerPush ω t = lowerPush F w x δ outer S t ω i ∧
      ((S j).equation i).upperPush ω t = upperPush F w x δ outer S t ω i)

variable (hδ : ∀ j, 0 < δ j)
  (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))

include hδ hGap hXIn hPad hYIn in
/-- Conditional compact mean between deterministic times, on any event of
the earlier filtration, with the actual common cutoff applied to each time. -/
theorem actual_stopped_test_setIntegral_increment_zero_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hTθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (j : ℕ) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let ρ (u : ℝ≥0) (ω : Ω) := min u (κ j ω)
    let V (ω : Ω) := Q (ρ t ω) (raw j (ρ t ω) ω) - Q (ρ s ω) (raw j (ρ s ω) ω)
    Integrable V P ∧ (∫ ω in A₀, V ω ∂P) = 0 := by
  let H := scalarInteriorHorizon j
  let Xs := (S j).equation
  let Ys := DualInterlacingClock.equations F (δ j) j
  let q := sensor F w x δ outer inner S j
  let J := Icc (inner.lower j) (inner.upper j)
  let C := Icc 0 (t : ℝ) ×ˢ pi univ (fun _ : Fin nx ⊕ Fin (n+1) => J)
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hCU : C ⊆ C12IntegratedBlock.domain (fun _ => Ioi (0 : ℝ) ×ˢ I) θ := by
    intro z hz
    have hTime : 0 < θ-z.1 := sub_pos.mpr (hz.1.2.trans_lt hTθ)
    exact ⟨hTime,fun i => ⟨hTime,inner.inside j (hz.2 i (mem_univ _))⟩⟩
  let cutoff (ω : Ω) := min t (κ j ω)
  have hκ (ω : Ω) : κ j ω ≤ H := boundedClosedExitTime_le q H ω
  have hBoundsX (i : Fin nx) : ∀ᵐ ω ∂P, cutoff ω ≤ H :=
    Eventually.of_forall fun ω => (min_le_right _ _).trans (hκ ω)
  have hBoundsY (i : Fin (n+1)) : ∀ᵐ ω ∂P, cutoff ω ≤ DualInterlacingClock.stageClock F (δ j) j ω :=
    Eventually.of_forall fun ω => (min_le_right _ _).trans (clock_le_wall F w x δ outer inner S j ω)
  have hTr : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ((s : ℝ),raw j s ω) ∈ C := by
    apply Eventually.of_forall
    intro ω s hs
    exact ⟨⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (hs.trans (min_le_left _ _))⟩,fun i _ =>
      rawState_mem_inner B hB ℱ hBa hind F w x δ outer inner S hδ hGap hXIn hYIn
        j ω s (hs.trans (min_le_right _ _)) i⟩
  have hL : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ∀ i, (Xs i).path s ω = lower F w δ outer j i ω s →
      ∃ l, (Xs i).path s ω = (Ys l).path s ω := by
    apply Eventually.of_forall
    intro ω s hs i he
    obtain ⟨l,_,hl⟩ := (contacts_are_dual F w x δ outer inner S hδ hGap hXIn hPad
      j ω s (hs.trans (min_le_right _ _)) i).1 he
    exact ⟨l,hl⟩
  have hU : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ∀ i, (Xs i).path s ω = upper F w δ outer j i ω s →
      ∃ l, (Xs i).path s ω = (Ys l).path s ω := by
    apply Eventually.of_forall
    intro ω s hs i he
    obtain ⟨l,_,hl⟩ := (contacts_are_dual F w x δ outer inner S hδ hGap hXIn hPad
      j ω s (hs.trans (min_le_right _ _)) i).2 he
    exact ⟨l,hl⟩
  have h := actualFeller_joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero_of_both_primalN F₀ G₀ R hNull hc hk
    hv hLower hUpper B hB ℱ hBa hind hcross hjoint (lower F w δ outer j) (upper F w δ outer j)
    (fun _ _ => H) (fun _ => DualInterlacingClock.stageClock F (δ j) j) Xs Ys
    cutoff hBoundsX hBoundsY μ rank xp yp hxp hyp θ f hf C hC hCU hTr hL hU
    q (sensor_adapted F w x δ outer inner S j) (Eventually.of_forall
      (sensor_continuous F w x δ outer inner S j)) H s t hst
    (Eventually.of_forall fun _ => le_rfl) A₀ hA₀
  simpa only [← NNReal.coe_min,actualFellerBlockTest,rawState,rawX,Xs,Ys,
    DualInterlacingClock.equations_path] using! h


include hδ hGap hXIn hYIn in
/-- Uniform positive remaining-time domination for the actual compact
cutoff tests, and convergence to zero on each genuine killed path. -/
theorem actual_block_cutoff_bound_and_death_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hLife : τ =ᵐ[P] DualInterlacingClock.lifetime F δ)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let r (j : ℕ) (ω : Ω) := min T (κ j ω)
    ∃ M : ℝ, (∀ j, ∀ᵐ ω ∂P, ‖Q (r j ω) (raw j (r j ω) ω)‖ ≤ M) ∧
      (∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
        Tendsto (fun j => Q (r j ω) (raw j (r j ω) ω)) atTop (𝓝 0)) := by
  intro Q r
  have hI (j : ℕ) (ω : Ω) (l : Fin nx ⊕ Fin (n+1)) : raw j (r j ω) ω l ∈ I :=
    inner.inside j (rawState_mem_inner B hB ℱ hBa hind F w x δ outer inner S hδ hGap hXIn hYIn
      j ω (r j ω) (min_le_right _ _) l)
  obtain ⟨M,_,hM⟩ := exists_actualFellerBlockTest_abs_bound_all_interior_starts F₀ G₀ R hNull hc hk
    rank hRank ⟨v,hv⟩ (Or.inr hLower) (Or.inr hUpper) μ xp yp hxp hyp f hf θ
    (ε := θ-(T:ℝ)) (T := θ) (sub_pos.mpr hTθ)
  have hBound (j : ℕ) : ∀ᵐ ω ∂P, ‖Q (r j ω) (raw j (r j ω) ω)‖ ≤ M := by
    apply Eventually.of_forall
    intro ω
    simpa only [Real.norm_eq_abs] using hM (r j ω)
      ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr (min_le_left _ _)) _,
        sub_le_self _ (NNReal.coe_nonneg _)⟩ _ (hI j ω)
  have hConservative : ∀ᵐ ω ∂P, ∀ i, (F i).lifetime ω = ⊤ := by
    apply ae_all_iff.mpr
    intro i
    have hkD : 0 < 1/(a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
    exact (F i).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R.dual hc hkD hv
      ((R.dual_fellerLowerSigma_eq_lowerN hc hk hv).trans hLower)
      ((R.dual_fellerUpperSigma_eq_upperN hc hk hv).trans hUpper)
  have hDead : ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      Tendsto (fun j => Q (r j ω) (raw j (r j ω) ω)) atTop (𝓝 0) := by
    filter_upwards [hConservative,hMono,hLife,
      DualInterlacingClock.finite_death_cases F δ hδ hδ0 hGap,
      DualInterlacingClock.tendsto_gap_zero_at_interior_death_of_subcutoff F δ hδ hδ0 hGap,
      DualInterlacingClock.eventually_compact_range_of_live_coordinate_subcutoff F δ]
      with ω hCons hMonoω hLifeω hCases hColl hComp hT
    obtain ⟨d,hdT,hdEq,hCase⟩ := hCases T (fun ht => hT (ht.trans_eq hLifeω.symm))
    have hR (j : ℕ) : r j ω ≤ DualInterlacingClock.stageClock F (δ j) j ω :=
      (min_le_right _ _).trans (clock_le_wall F w x δ outer inner S j ω)
    have hTr : Tendsto (fun j => r j ω) atTop (𝓝 d) := by
      have hEq : τ ω = (d : WithTop ℝ≥0) := hLifeω.trans hdEq
      have hClock : Tendsto (fun j => κ j ω) atTop (𝓝 d) := by
        apply tendsto_order.mpr
        constructor
        · intro p hp
          have hp' : (p : WithTop ℝ≥0) < τ ω := (WithTop.coe_lt_coe.mpr hp).trans_eq hEq.symm
          obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x δ outer inner S ω p).mp hp'
          exact eventually_atTop.mpr ⟨j,fun m hm => hj.trans_le (hMonoω hm)⟩
        · intro p hp
          exact Eventually.of_forall fun j => (WithTop.coe_le_coe.mp
            ((le_iSup (fun j => ((κ j ω : ℝ≥0) : WithTop ℝ≥0)) j).trans_eq hEq)).trans_lt hp
      simpa only [r,min_eq_right hdT] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min hClock
    let s (j : ℕ) : ℝ := r j ω
    let u (j : ℕ) := raw j (r j ω) ω
    have ht (j : ℕ) : s j ∈ Icc 0 (T : ℝ) :=
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_left _ _)⟩
    rcases hCase with ⟨hPhysical,_⟩ | ⟨i,hAt⟩
    · obtain ⟨J,hJ,hJI,hRange⟩ := hComp d hPhysical (fun j => r j ω) hR hTr
      obtain ⟨i,l,hil,hGapClose⟩ := hColl d hdEq hPhysical (fun j => r j ω) hR hTr
      exact tendsto_actualFellerBlockTest_zero_of_compact_dual_collision_gap
        F₀ G₀ R hNull hc hk rank xp yp hxp hyp μ f hf θ isCompact_Icc hJ
        (fun _ ht => ht.2.trans_lt hTθ) hJI i l hil s u
        (hRange.mono fun j hj => ⟨ht j,fun i => hI j ω (.inl i),hj⟩) hGapClose
    · rw [hCons i] at hAt
      exact ((WithTop.coe_ne_top).symm hAt).elim
  exact ⟨M,hBound,hDead⟩

include hPatch hδ hGap hXIn hPad hYIn in
/-- Conditional positive-remaining-time increment for the actual killed
block test, on every event of the earlier filtration. -/
theorem actual_killed_block_setIntegral_increment_zero_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hLife : τ =ᵐ[P] DualInterlacingClock.lifetime F δ)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hTθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let V (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) < τ ω then Q u (Z u ω) else 0
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 := by
  intro Q V
  let ρ (u : ℝ≥0) (j : ℕ) (ω : Ω) := min u (κ j ω)
  let U (u : ℝ≥0) (j : ℕ) (ω : Ω) := Q (ρ u j ω) (raw j (ρ u j ω) ω)
  have hRaw := rawState_eq_state B hB ℱ hBa hind F w x δ outer inner S hPatch
  have hLim (u : ℝ≥0) (hu : (u : ℝ) < θ) :
      ∃ M : ℝ, (∀ j, ∀ᵐ ω ∂P, ‖U u j ω‖ ≤ M) ∧
        ∀ᵐ ω ∂P, Tendsto (fun j => U u j ω) atTop (𝓝 (V u ω)) := by
    obtain ⟨M,hBound,hDeath⟩ := actual_block_cutoff_bound_and_death_of_both_primalN F₀ G₀ R hNull hc hk
      B hB ℱ hBa hind F w x δ outer inner S hδ hGap hXIn hYIn
      hv hLower hUpper hδ0 hMono hLife μ rank hRank xp yp hxp hyp f hf θ u hu
    refine ⟨M,hBound,?_⟩
    filter_upwards [hRaw,hDeath,hMono] with ω he hd hm
    by_cases ht : (u : WithTop ℝ≥0) < τ ω
    · obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x δ outer inner S ω u).mp ht
      have hEq : (fun j => U u j ω) =ᶠ[atTop] (fun _ => Q u (Z u ω)) := by
        filter_upwards [eventually_ge_atTop j] with l hjl
        have hClock : u ≤ κ l ω := hj.le.trans (hm hjl)
        change Q (min u (κ l ω)) (raw l (min u (κ l ω)) ω) = Q u (Z u ω)
        rw [min_eq_left hClock,he l u hClock, min_eq_left (NNReal.coe_le_coe.mpr hClock)]
      simpa only [V,ite_eq_left ht] using tendsto_const_nhds.congr' hEq.symm
    · simpa only [V,ite_eq_right ht] using hd ht
  obtain ⟨Ms,hMs,hLs⟩ := hLim s ((NNReal.coe_le_coe.mpr hst).trans_lt hTθ)
  obtain ⟨Mt,hMt,hLt⟩ := hLim t hTθ
  have hMean (j : ℕ) : Integrable (fun ω => U t j ω - U s j ω) P ∧
      (∫ ω in A₀, U t j ω - U s j ω ∂P) = 0 :=
    actual_stopped_test_setIntegral_increment_zero_of_both_primalN F₀ G₀ R hNull hc hk B hB ℱ hBa hind
      F w x δ outer inner S hδ hGap hXIn hPad hYIn hv hLower hUpper hcross hjoint μ rank xp yp
      hxp hyp f hf θ s t hst hTθ A₀ hA₀ j
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀ (U t) (U s) (V t) (V s)
    (fun _ => Mt+Ms) (fun j => (hMean j).1) (integrable_const _)
    _ hLt hLs (fun j => (hMean j).2)
  intro j
  filter_upwards [hMt j,hMs j] with ω ht hs
  exact (norm_sub_le _ _).trans (add_le_add ht hs)

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
