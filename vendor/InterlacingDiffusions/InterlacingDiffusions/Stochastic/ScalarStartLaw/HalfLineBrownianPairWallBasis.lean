module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightRandomBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialHorizon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomSourceLaw
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalProductBasis

/-! The actual strict-fibre random-start regular-wall system on the
same Brownian basis, with countable initial-chart pasting, including physical upper starts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

/-- Original random-start regular-wall solution and its cofinal reflected
equations, with the autonomous lower row on the lower-only filtration. -/
structure PhysicalRegularUnequalCouplingBasis {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {I : Set ℝ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ ℱY : Filtration ℝ≥0 mΩ) (XB : Fin (n+2) → ℝ≥0 → Ω → ℝ)
    (a b : ℝ → ℝ) (isLower : Bool) (wall : ℝ)
    (x : interiorStrictChamber (insert wall I) (n+2)) (y : Ω → Fin (n+1) → ℝ)
    (K : ℝ≥0 → Kernel (interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I)
      (interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I)) where
  observation : ℝ≥0 → Ω → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
  lowerPush : ℝ≥0 → Ω → Fin (n+2) → ℝ
  upperPush : ℝ≥0 → Ω → Fin (n+2) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lowerLifetime : Ω → WithTop ℝ≥0
  initial : ∀ ω, observation 0 ω = (x.val,y ω)
  adapted : StronglyAdapted ℱ observation
  lower_adapted : StronglyAdapted ℱY (fun t ω => (observation t ω).2)
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  lowerLifetime_isStoppingTime : IsStoppingTime ℱY lowerLifetime
  lifetime_eq_lower : lifetime =ᵐ[P] lowerLifetime
  lifetime_pos : ∀ᵐ ω ∂P, 0 < lifetime ω
  continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousAt (fun u => observation u ω) t
  regulator_continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousOn (fun u => lowerPush u ω) (Iic t) ∧ ContinuousOn (fun u => upperPush u ω) (Iic t)
  live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    observation t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
  killed : ∀ z₀ : interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I, ∀ s t : ℝ≥0, s < t →
    ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime s).bind (K (t-s))
  reflected : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hB : ∀ i, IsBrownianReal (XB i) Q) (hBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q),
    Q ≪ P → ∀ T : ℝ≥0, (∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < lifetime ω) →
    ∃ A : ReflectedContactHorizon Q hB ℱ hBa hind a b
      (oneWallLowerContactGap (InterlacingWallIndices.unequal (n+1)) isLower wall)
      (oneWallUpperContactGap (InterlacingWallIndices.unequal (n+1)) isLower wall) observation T,
      A.lowerPush = lowerPush ∧ A.upperPush = upperPush

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

section FromStages

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pj : Measure Ω} [IsProbabilityMeasure Pj]
  (C : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hC : ∀ i, IsBrownianReal (C i) Pj)
  (ℱj ℱl : Filtration ℝ≥0 mΩ)
  (hCa : ∀ i, StronglyAdapted ℱj (C i))
  (hInd : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (ℱj s) Pj)
  (hLCa : ∀ i, StronglyAdapted ℱl (C (.inr i)))
  (hLInd : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C (.inr i) t ω - C (.inr i) s ω) inferInstance) (ℱl s) Pj)
  (hLe : ℱl ≤ ℱj)
  (hNullJ : ∀ N : Set Ω, Pj N = 0 → MeasurableSet[ℱj 0] N)
  (hPathInd : ∀ i j, IndepFun (fun ω t => C (.inl i) t ω) (fun ω t => C (.inr j) t ω) Pj)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => C i t ω-C i s ω) (fun ω => C j t ω-C j s ω) Pj)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (C i t ω-C i s ω,C j t ω-C j s ω)) inferInstance)
      (ℱj s) Pj)
  (x : interiorStrictChamber (insert wall I) (n+2))
  (Yinit : Ω → Fin (n+1) → ℝ)
  (hYinit : Measurable[ℱl 0] Yinit)
  (hyInit : ∀ ω, StrictMono (Yinit ω))
  (hYmem : ∀ ω i, Yinit ω i ∈ I)
  (hInter : ∀ ω, unequalInterlaces x.val (Yinit ω))


local notation "K" => actualOneWallUnequalSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
local notation "w" => InterlacingWallIndices.unequal (n+1)

include hC hCa hInd hLCa hLInd hLe hNullJ hPathInd hCross hJoint q₀ huv hSigma hYinit hyInit hYmem hInter in
/-- Countable time-zero chart selection retains the original drivers and
both actual physical pushes even when the upper start is on the wall. -/
theorem exists_physicalRegularUnequalCouplingBasis
    (hNullL : ∀ N : Set Ω, Pj N = 0 → MeasurableSet[ℱl 0] N)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I) :
    Nonempty (PhysicalRegularUnequalCouplingBasis Pj ℱj ℱl (fun i => C (.inl i))
      a b isLower wall x Yinit K) := by
  classical
  let ω₀ : Ω := Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure Pj)
  let fallback := Yinit ω₀
  obtain ⟨E,hE⟩ := E₀.exists_with_initial_compact (Set.finite_range fallback).isCompact
    (Set.range_subset_iff.mpr (hYmem ω₀))
  have hex (ω : Ω) : ∃ q : ℕ, ∀ i, Yinit ω i ∈ Ioo (E.lower q) (E.upper q) := by
    obtain ⟨q,hq⟩ := E.eventually_contains_compact (Set.finite_range (Yinit ω)).isCompact
      (Set.range_subset_iff.mpr (hYmem ω))
    exact ⟨q,fun i => hq q le_rfl (mem_range_self i)⟩
  let index (ω : Ω) : ℕ := Nat.find (hex ω)
  have hIndexL : Measurable[ℱl 0] index := by
    apply measurable_find hex
    intro q
    have he : {ω | ∀ i, Yinit ω i ∈ Ioo (E.lower q) (E.upper q)} =
        ⋂ i : Fin (n+1), (fun ω => Yinit ω i) ⁻¹' Ioo (E.lower q) (E.upper q) := by ext ω; simp
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage ((measurable_pi_apply i).comp hYinit)
  have hIndex : Measurable[ℱj 0] index := hIndexL.mono (hLe 0) le_rfl
  let ξ (q : ℕ) (ω : Ω) := if index ω=q then Yinit ω else fallback
  have hξ (q : ℕ) : StronglyMeasurable[ℱl 0] (ξ q) :=
    (Measurable.ite (measurableSet_eq_fun hIndexL measurable_const) hYinit measurable_const).stronglyMeasurable
  have hξeq (ω : Ω) : ξ (index ω) ω=Yinit ω := by simp [ξ]
  have hy (q : ℕ) (ω : Ω) : StrictMono (ξ q ω) := by
    dsimp [ξ]; split <;> exact hyInit _
  have hξInter (q : ℕ) (ω : Ω) : unequalInterlaces x.val (ξ q ω) := by
    dsimp [ξ]; split <;> exact hInter _
  have hξmem (q j : ℕ) (ω : Ω) (i : Fin (n+1)) :
      ξ q ω i ∈ Ioo ((E.shift q).lower j) ((E.shift q).upper j) := by
    by_cases hq : index ω=q
    · have hi := Nat.find_spec (hex ω) i
      change Yinit ω i ∈ Ioo (E.lower (index ω)) (E.upper (index ω)) at hi
      rw [hq] at hi
      rw [show ξ q ω=Yinit ω by simp [ξ,hq]]
      exact Ioo_subset_Ioo (E.lower_antitone (Nat.le_add_right q j))
        (E.upper_monotone (Nat.le_add_right q j)) hi
    · rw [show ξ q ω=fallback by simp [ξ,hq]]
      exact Ioo_subset_Ioo (E.lower_antitone (Nat.zero_le (q+j)))
        (E.upper_monotone (Nat.zero_le (q+j))) (hE (mem_range_self i))
  have hLower (q : ℕ) (i : Fin (n+1)) :
      Nonempty (RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱl (hLCa i) (hLInd i)
        a (fun r => deriv a r-b r) (E.shift q) (fun ω => ξ q ω i)) :=
    exists_randomInitialInteriorFamily_yw (hC (.inr i)) ℱl (hLCa i) (hLInd i)
      (fun N _ => hNullL N) R.dual Ly hyb hρ 2 (sqrt_two_noise_bound hNoise) (E.shift q) _
      ((continuous_apply i).comp_stronglyMeasurable (hξ q)) (fun ω => hξmem q 0 ω i)
  let FL (q : ℕ) (i : Fin (n+1)) := (hLower q i).some
  let G (q : ℕ) (i : Fin (n+1)) : RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱj
      (hCa (.inr i)) (hInd (.inr i)) a (fun r => deriv a r-b r)
      (E.shift q) (fun ω => ξ q ω i) := (FL q i).enlargeFiltration hLe
  let A (q : ℕ) := (exists_randomInitialStageConstruction (x := x.val) (G q) w R D
    (fun N _ => hNullJ N) (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W))
    (fun r hr => W.strict_side_of_mem R.ordConnected D.endpoint_outside hr)
    hc hk q₀.property hSigma L hb hρ hNoise (hy q) x.property.2
    (fun ω => (InterlacingWallIndices.unequal_weak_incidence (hξInter q ω)).1)
    (fun ω => (InterlacingWallIndices.unequal_weak_incidence (hξInter q ω)).2)).some
  let S (q : ℕ) := (A q).toPredeathSystem (hy q) R (fun N _ => hNullJ N)
  let F (q : ℕ) := RandomInitialDualClock.prefixes (G q)
  let Z (q : ℕ) := (S q).observation
  let τ (q : ℕ) := (S q).lifetime
  let σ (q : ℕ) := RandomInitialDualClock.lifetime (FL q)
  let Lp (q : ℕ) := randomLowerPush (F q) w (A q).charts (A q).prefixes
  let Up (q : ℕ) := randomUpperPush (F q) w (A q).charts (A q).prefixes
  let κ (q j : ℕ) := randomClock (F q) w (A q).charts (A q).prefixes j
  let lo (q j : ℕ) := randomLower (F q) w (A q).charts j
  let hi (q j : ℕ) := randomUpper (F q) w (A q).charts j
  have hAStages (q j : ℕ) : ∀ᵐ ω ∂Pj,
      (RandomInitialDualClock.stageClock (F q) j ω : WithTop ℝ≥0) < (S q).lifetime ω ∧
      ∀ t ≤ RandomInitialDualClock.stageClock (F q) j ω,
        (S q).lower t ω = RandomInitialDualClock.raw (F q) j t ω := by
    filter_upwards [(A q).lifetime_eq,RandomInitialDualClock.stageClock_strict_lt_lifetime (G q) (hy q),
      RandomInitialDualClock.path_eq_raw_on_common_prefix (G q)] with ω hτ hκ hY
    exact ⟨(hκ j).trans_eq hτ.symm,fun t ht => hY j t
      (ht.trans (RandomInitialDualClock.stageClock_le_physical (F q) j ω))⟩
  let SA (q : ℕ) : SuppliedRandomStageConstruction (S q) (G q) :=
    ⟨fun j => ((S q).upper_prefix _ (RandomInitialDualClock.stageClock_isStoppingTime (F q) j)
        ⟨scalarInteriorHorizon j,RandomInitialDualClock.stageClock_le_horizon (F q) j⟩
        ((hAStages q j).mono fun _ h => h.1)).some,hAStages q,(A q).lifetime_eq⟩
  let Zp (t : ℝ≥0) (ω : Ω) := Z (index ω) t ω
  let LL (t : ℝ≥0) (ω : Ω) := Lp (index ω) t ω
  let UU (t : ℝ≥0) (ω : Ω) := Up (index ω) t ω
  have hZa (q : ℕ) : StronglyAdapted ℱj (Z q) := fun t =>
    (randomPath_adapted (F q) w (A q).charts (A q).prefixes t).prodMk ((S q).lower_adapted t)
  have hLa : StronglyAdapted ℱj LL := fun t =>
    (adapted_initial_nat_select index hIndex Lp
      (fun q t => (randomLowerPush_adapted (F q) w (A q).charts (A q).prefixes t).measurable)
      t).stronglyMeasurable
  have hUa : StronglyAdapted ℱj UU := fun t =>
    (adapted_initial_nat_select index hIndex Up
      (fun q t => (randomUpperPush_adapted (F q) w (A q).charts (A q).prefixes t).measurable)
      t).stronglyMeasurable
  have hτ (q : ℕ) : IsStoppingTime ℱj (τ q) := (S q).lifetime_isStoppingTime
  have hPCont (q : ℕ) := randomPathPush_continuousAt_before_lifetime
    (F q) w (A q).charts (A q).prefixes (A q).patch
  have hVm : MeasurableSet (interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier
      (wall := wall) _ R.isOpen (isClosed_unequalInterlacing (n+1))
  refine ⟨{
    observation := Zp
    lowerPush := LL
    upperPush := UU
    lifetime := fun ω => τ (index ω) ω
    lowerLifetime := fun ω => σ (index ω) ω
    initial := ?_
    adapted := fun t =>
      (adapted_initial_nat_select index hIndex Z (fun q t => (hZa q t).measurable) t).stronglyMeasurable
    lower_adapted := ?_
    lowerPush_adapted := hLa
    upperPush_adapted := hUa
    lifetime_isStoppingTime := isStoppingTime_initial_nat_select index hIndex τ hτ
    lowerLifetime_isStoppingTime := isStoppingTime_initial_nat_select index hIndexL σ
      (fun q => RandomInitialDualClock.lifetime_isStoppingTime (FL q))
    lifetime_eq_lower := ae_select_initial_nat index (fun q => (A q).lifetime_eq)
    lifetime_pos := ae_select_initial_nat index (fun q => (S q).ae_lifetime_pos)
    continuous_live := ?_
    regulator_continuous_live := ?_
    live := ?_
    killed := ?_
    reflected := ?_ }⟩
  · intro ω
    exact Prod.ext (randomPath_initial (F (index ω)) w (A (index ω)).charts (A (index ω)).prefixes ω)
      ((RandomInitialDualClock.path_initial (G (index ω)) ω).trans
        (hξeq ω))
  · intro t
    exact (adapted_initial_nat_select index hIndexL (fun q => RandomInitialDualClock.path (FL q))
      (fun q t => (RandomInitialDualClock.path_adapted (FL q) t).measurable) t).stronglyMeasurable
  · refine ae_select_initial_nat index (p := fun q ω =>
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ q ω → ContinuousAt (fun u => Z q u ω) t) ?_
    intro q
    filter_upwards [hPCont q,(S q).lower_live] with ω hP hY t ht
    exact (hP t ht).1.prodMk (hY t ht).2.2
  · refine ae_select_initial_nat index (p := fun q ω =>
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ q ω →
        ContinuousOn (fun u => Lp q u ω) (Iic t) ∧ ContinuousOn (fun u => Up q u ω) (Iic t)) ?_
    intro q
    filter_upwards [hPCont q] with ω hP t ht
    exact ⟨fun s hs => (hP s ((WithTop.coe_le_coe.mpr (show s ≤ t from hs)).trans_lt ht)).2.1.continuousWithinAt,
      fun s hs => (hP s ((WithTop.coe_le_coe.mpr (show s ≤ t from hs)).trans_lt ht)).2.2.continuousWithinAt⟩
  · refine ae_select_initial_nat index (p := fun q ω =>
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ q ω →
        Z q t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I) ?_
    intro q
    filter_upwards [(S q).lower_live,(S q).upper_live,(S q).ranked_incidence] with ω hY hX hRank t ht
    exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence ((S q).upper t ω) ((S q).lower t ω)
      (hRank t ht).1 (hRank t ht).2,(hY t ht).2.1,hX t ht,(hY t ht).1⟩
  · intro z₀ s t hst ev he
    exact nnrealKilledCarrierMeasure_bind_initial_nat_select hIndex hVm z₀
      (fun q t => ((hZa q t).mono (ℱj.le t)).measurable) hτ he (K (t-s))
      (fun q ev₀ he₀ => suppliedRandomUnequalRegular_killedLaw_eq_bind_of_stages X₀ Y₀ R D hNull₀ hc hk
        L hb hρ hNoise q₀ u v huv hSigma C hC ℱj hCa hInd z₀ (S q) hPathInd hCross hJoint
        (SA q) (A q).charts (hy q) (hξInter q) hst.le ev₀ he₀)
  · intro Q _ hBQ hBaQ hindQ hAC T hSurv
    let PE (q j : ℕ) (i : Fin (n+2)) :=
      (randomPrefixEquation (F q) w (A q).charts (A q).prefixes j i).changeMeasure (hBQ i) (hindQ i) hAC
    let Eq (j : ℕ) (i : Fin (n+2)) := ReflectedPrefixEquation.pasteInitialNat index hIndex (fun q => PE q j i)
    let H : ReflectedContactHorizon Q hBQ ℱj hBaQ hindQ a b
        (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall) Zp T :=
      ReflectedContactHorizon.of_aligned_prefixes LL UU hLa hUa
      (fun j ω => κ (index ω) j ω) (fun j i ω => lo (index ω) j i ω)
      (fun j i ω => hi (index ω) j i ω) Eq
      (hSurv.mono fun ω ht => Exists.imp (fun _ => le_of_lt)
        ((lt_randomLifetime_iff (F (index ω)) w (A (index ω)).charts (A (index ω)).prefixes ω T).mp ht))
      (fun i => (ae_select_initial_nat index (fun q => ((A q).patch.mono fun _ h j t ht => h j t ht i))).filter_mono hAC.ae_le)
      (fun i => ((ae_select_initial_nat index (fun q => (A q).physicalContacts (hy q))).filter_mono hAC.ae_le).mono
        fun ω h j t ht => by
          constructor
          · intro hl
            apply (oneWallLowerContactGap_zero_iff w isLower wall i _).mpr
            rcases (h j t ht i).1 hl with ⟨hw,he⟩ | hRank
            · exact Or.inr ⟨(Bool.and_eq_true_iff.mp hw).1,
                Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hw).2,he⟩
            · exact Or.inl hRank
          · intro hu
            apply (oneWallUpperContactGap_zero_iff w isLower wall i _).mpr
            rcases (h j t ht i).2 hu with ⟨hw,he⟩ | hRank
            · exact Or.inr ⟨Bool.eq_false_of_ne_true (Bool.not_eq.mp (Bool.and_eq_true_iff.mp hw).1),
                Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hw).2,he⟩
            · exact Or.inl hRank)
    exact ⟨H,rfl,rfl⟩

end FromStages
section Product

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber (insert wall I) (n+2))
  {Ξ₀ : Type*} [MeasurableSpace Ξ₀] (μ : Measure Ξ₀)
  [IsProbabilityMeasure μ]
  (initialY : Ξ₀ → Fin (n+1) → ℝ) (hInitialY : Measurable initialY)
  (hyInitial : ∀ e, StrictMono (initialY e))
  (hYmemInitial : ∀ e i, initialY e i ∈ I)
  (hInterInitial : ∀ e, unequalInterlaces x.val (initialY e))

local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => (μ.prod P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
local notation "ℱl" => initialProductCompleteFiltration μ P
  (driverVectorNaturalFiltration (B ∘ Sum.inr) (fun i => hBm (.inr i)))
local notation "K" => actualOneWallUnequalSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

include hB hBi q₀ huv hSigma hInitialY hyInitial hYmemInitial hInterInitial in
/-- Original physical-wall source on the independent product of an arbitrary
strict interlacing interior lower initial law and the Brownian drivers. -/
theorem exists_physicalRegularUnequalProductCouplingBasis
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I) :
    let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    Nonempty (PhysicalRegularUnequalCouplingBasis Pj ℱj ℱl
      (fun i t (ω : Ξ) => B (.inl i) t ω.2) a b isLower wall x
      (fun ω => initialY ω.1) K) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let C (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B i t ω.2
  let BL := B ∘ Sum.inr
  let hBLm : ∀ i t, Measurable (BL i t) := fun i => hBm (.inr i)
  have hLe : ℱl ≤ ℱj := initialProductComplete_driverFiltration_precomp_le μ P B hBm Sum.inr
  obtain ⟨hC,hCa,hInd,hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ P B hB hBm hBi
  obtain ⟨_,hLCa,hLInd,_,_⟩ := initialProductComplete_driverVector_contract μ P BL
    (fun i => hB (.inr i)) hBLm (hBi.precomp Sum.inr_injective)
  have hNullJ (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hNullL (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱl 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hPathInd (i : Fin (n+2)) (j : Fin (n+1)) :
      IndepFun (fun ω t => C (.inl i) t ω) (fun ω t => C (.inr j) t ω) Pj := by
    have hs := initialProductComplete_indepFun_snd_initial_snd μ P
      (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω)
      (Measurable.of_eval (hBm (.inl i))) (Measurable.of_eval (hBm (.inr j)))
      (hBi.indepFun (show Sum.inl i ≠ Sum.inr j from Sum.inl_ne_inr))
    exact hs.comp measurable_id measurable_snd
  exact exists_physicalRegularUnequalCouplingBasis X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma C hC ℱj ℱl hCa hInd hLCa hLInd hLe hNullJ hPathInd hCross hJoint
    x (fun ω => initialY ω.1)
    (hInitialY.comp (initialProductCompleteFiltration_initial_measurable μ P _))
    (fun ω => hyInitial ω.1) (fun ω => hYmemInitial ω.1) (fun ω => hInterInitial ω.1)
    hNullL Ly hyb

end Product
end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
