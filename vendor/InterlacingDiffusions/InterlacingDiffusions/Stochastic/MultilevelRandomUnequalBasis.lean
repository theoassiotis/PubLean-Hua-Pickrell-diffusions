module

public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalKilledLaw
public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalHorizon
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreCharts
public import InterlacingDiffusions.Stochastic.TwoLevelSourceSemigroup
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltBasis
public import InterlacingDiffusions.Stochastic.ReflectedCouplingHorizon

/-! The actual unequal pair and its regulators on the independent initial
product, before and after any fibre-supported finite-horizon tilt. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

/-- The genuine path construction on the common Brownian basis. Its
lower row and its identical death clock also live in the lower filtration. -/
structure MultilevelRandomUnequalCouplingBasis {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {I : Set ℝ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ ℱY : Filtration ℝ≥0 mΩ) (XB : Fin (n+2) → ℝ≥0 → Ω → ℝ)
    (a b : ℝ → ℝ) (x : Ω → Fin (n+2) → ℝ) (y : Ω → Fin (n+1) → ℝ)
    (K : ℝ≥0 → Kernel (UnequalInitialLive I (n+1)) (UnequalInitialLive I (n+1))) where
  observation : ℝ≥0 → Ω → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
  lowerPush : ℝ≥0 → Ω → Fin (n+2) → ℝ
  upperPush : ℝ≥0 → Ω → Fin (n+2) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lowerLifetime : Ω → WithTop ℝ≥0
  initial : ∀ ω, observation 0 ω = (x ω,y ω)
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
    observation t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I
  upper_strict : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < lifetime ω →
    (observation t ω).1 ∈ interiorStrictChamber I (n+2)
  killed : ∀ (z₀ : UnequalInitialLive I (n+1)) (s t : ℝ≥0), s < t →
    ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime s).bind (K (t-s))
  kernel_add : ∀ s t, K (s+t) = K t ∘ₖ K s
  reflected : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hB : ∀ i, IsBrownianReal (XB i) Q) (hBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q),
    Q ≪ P → ∀ T : ℝ≥0, (∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < lifetime ω) →
    ∃ A : ReflectedCouplingHorizon Q hB ℱ hBa hind a b (InterlacingWallIndices.unequal (n+1)) observation T,
      A.lowerPush = lowerPush ∧ A.upperPush = upperPush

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
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (ℱL : Filtration ℝ≥0 mΩ) (hLe : ℱL ≤ ℱ) (hLBa : ∀ i, StronglyAdapted ℱL (B (.inr i)))
  (hindL : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B (.inr i) t ω-B (.inr i) s ω) inferInstance) (ℱL s) P)
  (x : Ω → Fin (n+2) → ℝ) (y : Ω → Fin (n+1) → ℝ)

set_option quotPrecheck false
set_option Elab.async false
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk

include hB hBa hind hLe hLBa hindL in
set_option maxHeartbeats 1500000 in
/-- Construct the original unequal process when both initial rows are random in a
fixed interior compact interval. The lower row and death clock retain their own
filtration; every earlier event has the actual killed determinant transition. -/
theorem exists_multilevelRandomUnequalCouplingBasis_nonregular_BC
    (hNullJ : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hNullL : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱL 0] N)
    (hPathind : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (hx : StronglyMeasurable[ℱ 0] x)
    (hyMeas : StronglyMeasurable[ℱL 0] y)
    (hxStrict : ∀ ω, x ω ∈ interiorStrictChamber I (n+2))
    (hy : ∀ ω, StrictMono (y ω))
    (hInitL : ∀ ω i j, (InterlacingWallIndices.unequal (n+1)).lower i = some j → y ω j ≤ x ω i)
    (hInitU : ∀ ω i j, (InterlacingWallIndices.unequal (n+1)).upper i = some j → x ω i ≤ y ω j)
    {l₀ u₀ : ℝ} (hl₀ : l₀ ∈ I) (hu₀ : u₀ ∈ I)
    (hxBound : ∀ ω i, x ω i ∈ Icc l₀ u₀)
    (hyBound : ∀ ω i, y ω i ∈ Icc l₀ u₀)
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    Nonempty (MultilevelRandomUnequalCouplingBasis P ℱ ℱL
      (fun i => B (.inl i)) a b x y pKilled) := by
  obtain ⟨EY,_,_,_,hEnds⟩ := DualInterlacingClock.exists_nested_stage_charts
    (y := fun _ : Fin (n+1) => c) (fun _ => E)
    (fun i : Fin 2 => if i = 0 then ⟨l₀,hl₀⟩ else ⟨u₀,hu₀⟩)
  have hyInside (ω : Ω) (i : Fin (n+1)) : y ω i ∈ Ioo (EY.lower 0) (EY.upper 0) := by
    have hl := (hEnds 0 (0 : Fin 2)).1
    have hu := (hEnds 0 (1 : Fin 2)).2
    simp only [ite_true] at hl
    norm_num at hu
    exact ⟨hl.trans_le (hyBound ω i).1,(hyBound ω i).2.trans_lt hu⟩
  have hLowerConstruction (i : Fin (n+1)) :
      Nonempty (RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱL (hLBa i) (hindL i)
        a (fun r => deriv a r-b r) EY (fun ω => y ω i)) :=
    exists_randomInitialInteriorFamily_yw (hB (.inr i)) ℱL (hLBa i) (hindL i)
      (fun N _ => hNullL N) R.dual Ly hyb hρ K hnoise EY _
      ((continuous_apply i).comp_stronglyMeasurable hyMeas) (fun ω => hyInside ω i)
  let lowerFamilies := fun i => (hLowerConstruction i).some
  let G (i : Fin (n+1)) : RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
      (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r) EY (fun ω => y ω i) :=
    (lowerFamilies i).enlargeFiltration hLe
  let w := InterlacingWallIndices.unequal (n+1)
  let u (i : Fin (n+2)) (ω : Ω) : ℝ := x ω i
  let Cj := (MultilevelRandomUnequalCompactStage.exists_interiorStageConstruction
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    G w u R (fun N _ => hNullJ N)
    Lb K hb hρ hnoise hy (fun i => (continuous_apply i).comp_stronglyMeasurable hx)
    hl₀ hu₀ (fun i ω => hxBound ω i) hInitL hInitU).some
  let F := RandomInitialDualClock.prefixes G
  let Z := MultilevelRandomUnequalCompactStage.observation B hB ℱ hBa hind G w u Cj.outer Cj.prefixes
  let τ := MultilevelRandomUnequalCompactStage.lifetime F w u Cj.outer Cj.inner Cj.prefixes
  let σ := RandomInitialDualClock.lifetime lowerFamilies
  let pL := MultilevelRandomUnequalCompactStage.lowerPush F w u Cj.outer Cj.prefixes
  let pU := MultilevelRandomUnequalCompactStage.upperPush F w u Cj.outer Cj.prefixes
  have hRaw := (RandomInitialDualClock.path_eq_raw_on_common_prefix G).mono
    (fun _ h j k t hj hk => (h j t hj).symm.trans (h k t hk))
  have hClock : τ =ᵐ[P] σ :=
    MultilevelRandomUnequalCompactStage.lifetime_eq_dual_stages_of_feller F w u Cj.outer Cj.inner
      Cj.prefixes hy (fun j ω i => (G i).initial_mem j ω) Cj.x_inside Cj.padded Cj.y_inside
      R hc hk hv (Or.inr hLower) (Or.inr hUpper) hRaw
      (RandomInitialDualClock.stageClock_ae_monotone G hy)
  have hStart (ω : Ω) : Z 0 ω = (x ω,y ω) :=
    MultilevelRandomUnequalCompactStage.observation_initial B hB ℱ hBa hind G w u Cj.outer Cj.prefixes ω
  have hPatch := Cj.patch.mono fun ω h j t ht i => (h j t ht i).1
  refine ⟨{
    observation := Z
    lowerPush := pL
    upperPush := pU
    lifetime := τ
    lowerLifetime := σ
    initial := hStart
    adapted := MultilevelRandomUnequalCompactStage.observation_adapted B hB ℱ hBa hind G w u Cj.outer Cj.prefixes
    lower_adapted := RandomInitialDualClock.path_adapted lowerFamilies
    lowerPush_adapted := Cj.lowerPush_adapted
    upperPush_adapted := Cj.upperPush_adapted
    lifetime_isStoppingTime := MultilevelRandomUnequalCompactStage.lifetime_isStoppingTime F w u Cj.outer Cj.inner Cj.prefixes
    lowerLifetime_isStoppingTime := RandomInitialDualClock.lifetime_isStoppingTime lowerFamilies
    lifetime_eq_lower := hClock
    lifetime_pos := Eventually.of_forall (Cj.lifetime_pos hy)
    continuous_live := MultilevelRandomUnequalCompactStage.observation_continuousAt_before_lifetime
      B hB ℱ hBa hind G w u Cj.outer Cj.inner Cj.prefixes hPatch
    regulator_continuous_live := ?_
    live := MultilevelRandomUnequalCompactStage.observation_mem_live B hB ℱ hBa hind G w u
      Cj.outer Cj.inner Cj.prefixes hPatch hy Cj.x_inside Cj.y_inside (unequalInitialWeak (n+1))
      InterlacingWallIndices.unequalInterlaces_of_incidence
    upper_strict := ?_
    killed := fun z₀ _ _ hst A hA =>
      MultilevelRandomUnequalCompactStage.unequal_killedLaw_eq_bind_block_of_nonregular_BC
        F₀ G₀ R hNull hc hk B hB ℱ hBa hind G u Cj hv hLower hUpper hy hPathind hCross hJoint z₀ hst A hA
    kernel_add := fun s t => TwoLevelCompactStage.actualUnequalFellerBlockKernel_add_of_nonregular_BC
      F₀ G₀ R hNull hc hk B hB ℱ hBa hind hv hLower hUpper hNullJ hPathind hCross hJoint Lb K hb hρ hnoise s t
    reflected := ?_
    }⟩
  · filter_upwards [ae_all_iff.mpr Cj.regulators_regular] with ω h t ht
    exact ⟨continuousOn_pi.mpr fun i => (h i t ht).1,continuousOn_pi.mpr fun i => (h i t ht).2.1⟩
  · intro t
    rcases eq_or_lt_of_le (bot_le : 0 ≤ t) with h0 | ht
    · exact Eventually.of_forall fun ω _ => by
        subst t
        change (Z 0 ω).1 ∈ interiorStrictChamber I (n+2)
        rw [hStart]
        exact hxStrict ω
    · exact MultilevelRandomUnequalCompactStage.unequal_observation_upperStrict_before_lifetime
        R B hB ℱ hBa hind G u Cj hy hPathind ht
  · intro Q _ hBQ hBaQ hindQ hac T hSurv
    exact ⟨Cj.reflectedCouplingHorizon hBQ hindQ hac T hy hSurv,rfl,rfl⟩

end ScalarStartLaw
end InterlacingDiffusions.Stochastic
