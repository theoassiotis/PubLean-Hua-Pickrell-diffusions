module

public import InterlacingDiffusions.Stochastic.GreaterYRandomInitialKilledLaw
public import InterlacingDiffusions.Stochastic.RandomInitialGreaterYFibreCharts
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration
public import InterlacingDiffusions.Stochastic.RandomInitialFixedTimeDoobHorizons
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYJointDoobSemigroup
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreKilledLaw
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibrePaste

/-! Paste the actual compact reflected systems along their measurable
initial chart partition. Both exterior lower intervals are allowed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

/-- Contact of the upper coordinate with its left autonomous wall. -/
def greaterYLowerContactGap {n : ℕ} (i : Fin n) :
    C(((Fin n → ℝ) × (Fin (n+1) → ℝ)),ℝ) :=
  ⟨fun z => z.1 i-z.2 i.castSucc,
    ((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i.castSucc).comp continuous_snd)⟩

/-- Contact of the upper coordinate with its right autonomous wall. -/
def greaterYUpperContactGap {n : ℕ} (i : Fin n) :
    C(((Fin n → ℝ) × (Fin (n+1) → ℝ)),ℝ) :=
  ⟨fun z => z.2 i.succ-z.1 i,
    ((continuous_apply i.succ).comp continuous_snd).sub
      ((continuous_apply i).comp continuous_fst)⟩

namespace ScalarStartLaw
variable {Ω₀ Ω : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  (B : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (ℱL : Filtration ℝ≥0 mΩ) (hLe : ℱL ≤ ℱ) (hLBa : ∀ i, StronglyAdapted ℱL (B (.inr i)))
  (hindL : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B (.inr i) t ω-B (.inr i) s ω) inferInstance) (ℱL s) P)
  (x : interiorStrictChamber I (n+1)) (initialFibre : Ω → StrictGreaterYInitialFibre x)

set_option quotPrecheck false
set_option Elab.async false
local notation "pKilled" => actualGreaterYFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk

open RandomInitialTwoLevelCompactStage

local notation "weakY" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "w" => (InterlacingWallIndices.greaterY (n+1))

include hB hBa hind hLe hLBa hindL in
set_option maxHeartbeats 1500000 in
/-- Construct the original two-level process for an arbitrary probability
on the strict fixed-X opposite unequal fibre, with its actual killed law on all
earlier events. The normalized link is an instance of this construction. -/
theorem exists_greaterYRandomFixedTimeKernelBasis
    (hNullJ : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hNullL : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱL 0] N)
    (hPathind : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (hInitMeas : Measurable[ℱL 0] initialFibre)
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    ∃ C : ReflectedFixedTimeKernelBasis (weak := weakY) (I := I) (J := I)
      P ℱ ℱL (fun i => B (.inl i)) a b greaterYLowerContactGap greaterYUpperContactGap x.val
      (fun ω => (initialFibre ω).lowerState) pKilled,
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω →
        C.observation t ω ∈ interlacingLiveSet weakY I I) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < C.lifetime ω →
        (C.observation t ω).1 ∈ interiorStrictChamber I (n+1) := by
  let fallback := initialFibre (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure P))
  let charts := (exists_greaterYInitialCharts E fallback).some
  let index (ω : Ω) := StrictGreaterYInitialFibre.chartIndex charts.dual (initialFibre ω)
  have hIndexL : Measurable[ℱL 0] index :=
    (StrictGreaterYInitialFibre.chartIndex_measurable charts.dual).comp hInitMeas
  have hIndex : Measurable[ℱ 0] index := hIndexL.mono (hLe 0) le_rfl
  let y (q : ℕ) (ω : Ω) := (charts.branch initialFibre q ω).lowerState
  have hY (q : ℕ) : StronglyMeasurable[ℱL 0] (y q) :=
    (StrictGreaterYInitialFibre.lowerState_measurable.comp
      (charts.branch_measurable hInitMeas q)).stronglyMeasurable
  have hy (q : ℕ) (ω : Ω) : StrictMono (y q ω) := (charts.branch initialFibre q ω).strictMono
  have hLowerFamily (q : ℕ) (i : Fin (n+2)) :
      Nonempty (RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱL (hLBa i) (hindL i)
        a (fun r => deriv a r-b r) (charts.dual.shift q) (fun ω => y q ω i)) :=
    exists_randomInitialInteriorFamily_yw (hB (.inr i)) ℱL (hLBa i) (hindL i)
      (fun N _ => hNullL N) R.dual Ly hyb hρ K hnoise (charts.dual.shift q) _
      ((continuous_apply i).comp_stronglyMeasurable (hY q))
      (fun ω => charts.branch_contains initialFibre q 0 ω i)
  let FL (q : ℕ) (i : Fin (n+2)) := (hLowerFamily q i).some
  let G (q : ℕ) (i : Fin (n+2)) : RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
      (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r) (charts.dual.shift q) (fun ω => y q ω i) :=
    (FL q i).enlargeFiltration hLe
  let u (i : Fin (n+1)) : I := ⟨x.val i,x.property.2 i⟩
  have hInc (q : ℕ) (ω : Ω) :=
    InterlacingWallIndices.greaterY_weak_incidence_iff.mp (charts.branch initialFibre q ω).interlaces
  let C (q : ℕ) := (RandomInitialTwoLevelCompactStage.exists_interiorStageConstruction
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    (G q) w u R (fun N _ => hNullJ N) hc hk hv
    (Or.inl fun i => ⟨i.castSucc,rfl⟩) (Or.inl fun i => ⟨i.succ,rfl⟩)
    Lb K hb hρ hnoise (hy q) (fun ω => (hInc q ω).1) (fun ω => (hInc q ω).2)).some
  let F (q : ℕ) := RandomInitialDualClock.prefixes (G q)
  let Z (q : ℕ) := observation B hB ℱ hBa hind (G q) w u (C q).outer (C q).prefixes
  let τ (q : ℕ) := lifetime (F q) w u (C q).outer (C q).inner (C q).prefixes
  let σ (q : ℕ) := RandomInitialDualClock.lifetime (FL q)
  let κ (q : ℕ) := clock (F q) w u (C q).outer (C q).inner (C q).prefixes
  let Lp (q : ℕ) := lowerPush (F q) w u (C q).outer (C q).prefixes
  let Up (q : ℕ) := upperPush (F q) w u (C q).outer (C q).prefixes
  let lo (q : ℕ) := RandomInitialTwoLevelCompactStage.lower (F q) w (C q).outer
  let hi (q : ℕ) := RandomInitialTwoLevelCompactStage.upper (F q) w (C q).outer
  let Zp (t : ℝ≥0) (ω : Ω) := Z (index ω) t ω
  let LL (t : ℝ≥0) (ω : Ω) := Lp (index ω) t ω
  let UU (t : ℝ≥0) (ω : Ω) := Up (index ω) t ω
  have hZa (q : ℕ) : StronglyAdapted ℱ (Z q) :=
    observation_adapted B hB ℱ hBa hind (G q) w u (C q).outer (C q).prefixes
  have hLa : StronglyAdapted ℱ LL := fun t =>
    (adapted_initial_nat_select index hIndex Lp
      (fun q t => ((C q).lowerPush_adapted t).measurable) t).stronglyMeasurable
  have hUa : StronglyAdapted ℱ UU := fun t =>
    (adapted_initial_nat_select index hIndex Up
      (fun q t => ((C q).upperPush_adapted t).measurable) t).stronglyMeasurable
  have hτ (q : ℕ) : IsStoppingTime ℱ (τ q) :=
    lifetime_isStoppingTime (F q) w u (C q).outer (C q).inner (C q).prefixes
  have hPatch (q : ℕ) := (C q).patch.mono fun ω h j t ht i => (h j t ht i).1
  have hLive (q : ℕ) := observation_mem_live B hB ℱ hBa hind (G q) w u
    (C q).outer (C q).inner (C q).prefixes (hPatch q) (hy q) (C q).x_inside (C q).y_inside weakY
    (fun _ _ hl hu => InterlacingWallIndices.greaterY_weak_incidence_iff.mpr ⟨hl,hu⟩)
  have hVm := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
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
    lifetime_eq_lower := ae_select_initial_nat index (fun q => (C q).lifetime_eq)
    lifetime_pos := ae_select_initial_nat index (fun q => Eventually.of_forall ((C q).lifetime_pos (hy q)))
    continuous_live := ?_
    regulator_continuous_live := ?_
    fixedTime_live := ?_
    killed := ?_
    reflected := ?_ }, ?_, ?_⟩
  · intro ω
    have h := observation_initial B hB ℱ hBa hind (G (index ω)) w u
      (C (index ω)).outer (C (index ω)).prefixes ω
    exact h.trans (Prod.ext rfl (congrArg StrictGreaterYInitialFibre.lowerState
      (charts.branch_eq_of_index initialFibre ω)))
  · intro t
    exact (adapted_initial_nat_select index hIndexL (fun q => RandomInitialDualClock.path (FL q))
      (fun q t => (RandomInitialDualClock.path_adapted (FL q) t).measurable) t).stronglyMeasurable
  · exact ae_select_initial_nat index (fun q =>
      observation_continuousAt_before_lifetime B hB ℱ hBa hind (G q) w u
        (C q).outer (C q).inner (C q).prefixes (hPatch q))
  · refine ae_select_initial_nat index (p := fun q ω =>
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ q ω →
        ContinuousOn (fun u => Lp q u ω) (Iic t) ∧ ContinuousOn (fun u => Up q u ω) (Iic t)) ?_
    intro q
    filter_upwards [ae_all_iff.mpr (C q).regulators_regular] with ω h t ht
    exact ⟨continuousOn_pi.mpr fun i => (h i t ht).1,continuousOn_pi.mpr fun i => (h i t ht).2.1⟩
  · intro t
    exact (ae_select_initial_nat index hLive).mono fun _ h => h t
  · intro z₀ s t hst A hA
    exact nnrealKilledCarrierMeasure_bind_initial_nat_select hIndex hVm z₀
      (fun q t => ((hZa q t).mono (ℱ.le t)).measurable) hτ hA (pKilled (t-s))
      (fun q A₀ hA₀ => greaterY_random_killedLaw_eq_bind_block_of_both_primalN
        F₀ G₀ R hNull hc hk B hB ℱ hBa hind (G q) u (C q)
        hv hLower hUpper (hy q) hPathind hCross hJoint z₀ hst A₀ hA₀)
  · intro Q _ hBQ hBaQ hindQ hAC T hSurv
    let PE (q j : ℕ) (i : Fin (n+1)) :=
      ((C q).prefixEquation j i).changeMeasure (hBQ i) (hindQ i) hAC
    let Eq (j : ℕ) (i : Fin (n+1)) := ReflectedPrefixEquation.pasteInitialNat index hIndex (fun q => PE q j i)
    have hCover : ∀ᵐ ω ∂Q, ∃ j, T ≤ κ (index ω) j ω :=
      hSurv.mono fun ω ht => Exists.imp (fun _ => le_of_lt)
        ((lt_lifetime_iff (F (index ω)) w u (C (index ω)).outer
          (C (index ω)).inner (C (index ω)).prefixes ω T).mp ht)
    have hContacts (q : ℕ) : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ q j ω → ∀ i,
        (((PE q j i).path t ω = lo q j i ω t) → greaterYLowerContactGap i (Z q t ω) = 0) ∧
        (((PE q j i).path t ω = hi q j i ω t) → greaterYUpperContactGap i (Z q t ω) = 0) := by
      filter_upwards [(C q).patch,RandomInitialDualClock.path_eq_raw_on_common_prefix (G q)]
        with ω hX hY j t ht i
      have hRaw := hY j t ((ht.trans (clock_le_wall (F q) w u (C q).outer (C q).inner
        (C q).prefixes j ω)).trans (RandomInitialDualClock.stageClock_le_physical (F q) j ω))
      have hC := contacts_are_dual (F q) w u (C q).outer (C q).inner (C q).prefixes
        (hy q) (fun j ω i => (G q i).initial_mem j ω) (C q).x_inside (C q).padded j ω t ht i
      constructor
      · intro he
        obtain ⟨k,hk',hk⟩ := hC.1 he
        have hkEq : i.castSucc = k := Option.some.inj hk'
        change path (F q) w u (C q).outer (C q).prefixes t ω i -
          RandomInitialDualClock.path (G q) t ω i.castSucc = 0
        rw [← hkEq] at hk
        rw [← (hX j t ht i).1,hRaw,hk,sub_self]
      · intro he
        obtain ⟨k,hk',hk⟩ := hC.2 he
        have hkEq : i.succ = k := Option.some.inj hk'
        change RandomInitialDualClock.path (G q) t ω i.succ -
          path (F q) w u (C q).outer (C q).prefixes t ω i = 0
        rw [← hkEq] at hk
        rw [← (hX j t ht i).1,hRaw,hk,sub_self]
    let H : ReflectedContactHorizon Q hBQ ℱ hBaQ hindQ a b
        greaterYLowerContactGap greaterYUpperContactGap Zp T :=
      ReflectedContactHorizon.of_aligned_prefixes LL UU hLa hUa
        (fun j ω => κ (index ω) j ω) (fun j i ω => lo (index ω) j i ω)
        (fun j i ω => hi (index ω) j i ω) Eq hCover
        (fun i => hAC.ae_le (ae_select_initial_nat index (fun q =>
          (C q).patch.mono fun _ h j t ht => h j t ht i)))
        (fun i => ((ae_select_initial_nat index hContacts).filter_mono hAC.ae_le).mono
          fun _ h j t ht => h j t ht i)
    exact ⟨H,rfl,rfl⟩
  · exact ae_select_initial_nat index hLive
  · intro t
    rcases eq_zero_or_pos t with rfl | ht
    · exact ae_of_all _ fun ω _ => by
        change (Z (index ω) 0 ω).1 ∈ interiorStrictChamber I (n+1)
        rw [show Z (index ω) 0 ω = (x.val,y (index ω) ω) from
          observation_initial B hB ℱ hBa hind (G (index ω)) w u
            (C (index ω)).outer (C (index ω)).prefixes ω]
        exact x.property
    · let r := greaterYFlowRankEquiv (n+1)
      refine ae_select_initial_nat index (p := fun q ω =>
        (t : WithTop ℝ≥0) < τ q ω → (Z q t ω).1 ∈ interiorStrictChamber I (n+1)) ?_
      intro q
      have hr := ae_strict_sourceRank_before_lifetime B hB ℱ hBa hind (G q) w u
        (C q).outer (C q).inner (C q).prefixes (hPatch q) (hy q) (C q).padded (C q).y_inside
        R hPathind ht r (fun x y hl hu => strictMono_greaterYFlowRankEquiv x y
          (fun i => ⟨hl i i.castSucc rfl,hu i i.succ rfl⟩))
      filter_upwards [hLive q,hr] with ω hL hRank hs
      refine ⟨?_,(hL t hs).2.2.1⟩
      intro i j hij
      have hi : r.symm (.inl i) < r.symm (.inl j) := by
        change ((unequalFlowRankEquiv (n+1)).symm (.inr i)).val <
          ((unequalFlowRankEquiv (n+1)).symm (.inr j)).val
        simp only [unequalFlowRankEquiv_symm_val,unequalFlowRank]
        omega
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using hRank hs hi


end ScalarStartLaw
end InterlacingDiffusions.Stochastic
