module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightRandomBasisData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightRandomSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightRandomConstruction
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreKilledLaw
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltBasis
public import InterlacingDiffusions.Stochastic.ReflectedChangeMeasure

/-! The actual strict-fibre equal-size right-regular system on the
same independent initial product used for the lower-input tilt. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {W : ScalarOneWallExhaustion I false wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
  {n : ℕ}

section FromStages

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pj : Measure Ω} [IsProbabilityMeasure Pj]
  (C : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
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
  (x : interiorStrictChamber I (n+1)) (initialFibre : Ω → StrictEqualInitialFibre x)

local notation "K" => actualEqualRightRegularSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "Yinit" => (fun ω => (initialFibre ω).lowerState)

include hC hCa hInd hLCa hLInd hLe hNullJ hPathInd hCross hJoint q₀ huv hN in
/-- Construct and identify the source SDER on the given basis. The first
lower coordinate is charted by the actual initial fibre point; the time-zero
partition preserves the lower-only filtration and both physical pushes. -/
theorem exists_equalRightRegularCouplingBasis
    (hNullL : ∀ N : Set Ω, Pj N = 0 → MeasurableSet[ℱl 0] N)
    (hInitial : Measurable[ℱl 0] initialFibre)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I) :
    Nonempty (RegularEqualRightCouplingBasis Pj ℱj ℱl (fun i => C (.inl i)) a b wall x Yinit K) := by
  let fallback := initialFibre (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure Pj))
  let Charts := (exists_equalInitialCharts E₀ fallback).some
  let index (ω : Ω) : ℕ := StrictEqualInitialFibre.chartIndex Charts.dual (initialFibre ω)
  have hIndexL : Measurable[ℱl 0] index :=
    (StrictEqualInitialFibre.chartIndex_measurable Charts.dual).comp hInitial
  have hIndex : Measurable[ℱj 0] index := hIndexL.mono (hLe 0) le_rfl
  let ξ (q : ℕ) (ω : Ω) := (Charts.branch initialFibre q ω).lowerState
  have hξ (q : ℕ) : StronglyMeasurable[ℱl 0] (ξ q) :=
    (StrictEqualInitialFibre.lowerState_measurable.comp
      (Charts.branch_measurable hInitial q)).stronglyMeasurable
  have hy (q : ℕ) (ω : Ω) : StrictMono (ξ q ω) := (Charts.branch initialFibre q ω).strictMono
  have hLower (q : ℕ) (i : Fin (n+1)) :
      Nonempty (RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱl (hLCa i) (hLInd i)
        a (fun r => deriv a r-b r) (Charts.dual.shift q) (fun ω => ξ q ω i)) :=
    exists_randomInitialInteriorFamily_yw (hC (.inr i)) ℱl (hLCa i) (hLInd i)
      (fun N _ => hNullL N) R.dual Ly hyb hρ 2 (sqrt_two_noise_bound hNoise) (Charts.dual.shift q) _
      ((continuous_apply i).comp_stronglyMeasurable (hξ q))
      (fun ω => Charts.branch_contains initialFibre q 0 ω i)
  let FL (q : ℕ) (i : Fin (n+1)) := (hLower q i).some
  let G (q : ℕ) (i : Fin (n+1)) : RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱj
      (hCa (.inr i)) (hInd (.inr i)) a (fun r => deriv a r-b r)
      (Charts.dual.shift q) (fun ω => ξ q ω i) := (FL q i).enlargeFiltration hLe
  let A (q : ℕ) := (exists_rightRegular_randomInitialStageConstruction_of_ranked_lower (G q) w R D
    (fun N _ => hNullJ N) (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W))
    (fun r hr => W.strict_side_of_mem R.ordConnected D.endpoint_outside hr)
    L hb hρ hNoise (hy q) (fun i => mem_insert_of_mem wall (x.property.2 i))
    (fun ω => (Charts.branch initialFibre q ω).weak_incidence.1)
    (fun ω => (Charts.branch initialFibre q ω).weak_incidence.2)
    (fun i => ⟨i,InterlacingWallIndices.equal_lower i⟩)).some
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
  have hVm : MeasurableSet (interlacingLiveSet (equalInitialWeak (n+1)) (insert wall I) I) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier
      (wall := wall) _ R.isOpen (isClosed_equalInterlacing (n+1))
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
        (congrArg StrictEqualInitialFibre.lowerState (Charts.branch_eq_of_index initialFibre ω)))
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
        Z q t ω ∈ interlacingLiveSet (equalInitialWeak (n+1)) (insert wall I) I) ?_
    intro q
    filter_upwards [(S q).lower_live,(S q).upper_live,(S q).ranked_incidence] with ω hY hX hRank t ht
    exact ⟨InterlacingWallIndices.equalInterlaces_of_incidence ((S q).upper t ω) ((S q).lower t ω)
      (hRank t ht).1 (hRank t ht).2,(hY t ht).2.1,hX t ht,(hY t ht).1⟩
  · intro z₀ s t hst ev he
    exact nnrealKilledCarrierMeasure_bind_initial_nat_select hIndex hVm z₀
      (fun q t => ((hZa q t).mono (ℱj.le t)).measurable) hτ he (K (t-s))
      (fun q ev₀ he₀ => suppliedRandomEqualRightRegular_killedLaw_eq_bind_of_stages X₀ Y₀ R D hNull₀ hc hk
        L hb hρ hNoise q₀ u v huv hN C hC ℱj hCa hInd z₀ (S q) hPathInd hCross hJoint
        (SA q) (A q).charts (hy q) (fun ω => (Charts.branch initialFibre q ω).interlaces) hst.le ev₀ he₀)
  · intro Q _ hBQ hBaQ hindQ hAC T hSurv
    let PE (q j : ℕ) (i : Fin (n+1)) :=
      (randomPrefixEquation (F q) w (A q).charts (A q).prefixes j i).changeMeasure (hBQ i) (hindQ i) hAC
    let Eq (j : ℕ) (i : Fin (n+1)) := ReflectedPrefixEquation.pasteInitialNat index hIndex (fun q => PE q j i)
    let H : ReflectedContactHorizon Q hBQ ℱj hBaQ hindQ a b
        (oneWallLowerContactGap w false wall) (oneWallUpperContactGap w false wall) Zp T :=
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
            apply (oneWallLowerContactGap_zero_iff w false wall i _).mpr
            rcases (h j t ht i).1 hl with ⟨hw,_⟩ | hRank
            · simp [physicalLower] at hw
            · exact Or.inl hRank
          · intro hu
            apply (oneWallUpperContactGap_zero_iff w false wall i _).mpr
            rcases (h j t ht i).2 hu with ⟨hw,he⟩ | hRank
            · exact Or.inr ⟨Bool.eq_false_of_ne_true (Bool.not_eq.mp (Bool.and_eq_true_iff.mp hw).1),
                Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hw).2,he⟩
            · exact Or.inl hRank)
    exact ⟨H,rfl,rfl⟩

end FromStages

section Product

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber I (n+1)) (μ : Measure (StrictEqualInitialFibre x))
  [IsProbabilityMeasure μ]

local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => (μ.prod P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
local notation "ℱl" => initialProductCompleteFiltration μ P
  (driverVectorNaturalFiltration (B ∘ Sum.inr) (fun i => hBm (.inr i)))
local notation "K" => actualEqualRightRegularSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

include hB hBi q₀ huv hN in
/-- Construct the killed regular-wall source on the original product of
a strict lower fibre and an independent finite Brownian family. -/
theorem exists_equalRightRegularProductCouplingBasis
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I) :
    let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    Nonempty (RegularEqualRightCouplingBasis Pj ℱj ℱl
      (fun i t (ω : Ξ) => B (.inl i) t ω.2) a b wall x (fun ω => ω.1.lowerState) K) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let C (i : Fin (n+1) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B i t ω.2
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
  have hPathInd (i : Fin (n+1)) (j : Fin (n+1)) :
      IndepFun (fun ω t => C (.inl i) t ω) (fun ω t => C (.inr j) t ω) Pj := by
    have hs := initialProductComplete_indepFun_snd_initial_snd μ P
      (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω)
      (Measurable.of_eval (hBm (.inl i))) (Measurable.of_eval (hBm (.inr j)))
      (hBi.indepFun (show Sum.inl i ≠ Sum.inr j from Sum.inl_ne_inr))
    exact hs.comp measurable_id measurable_snd
  exact exists_equalRightRegularCouplingBasis X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hN C hC ℱj ℱl hCa hInd hLCa hLInd hLe hNullJ
    hPathInd hCross hJoint x (fun ω => ω.1) hNullL
    (initialProductCompleteFiltration_initial_measurable μ P _) Ly hyb

end Product

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
