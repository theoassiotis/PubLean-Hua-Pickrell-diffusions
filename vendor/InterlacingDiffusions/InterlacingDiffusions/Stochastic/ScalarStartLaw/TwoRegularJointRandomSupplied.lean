module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointSupplied
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomCutoffLimit

/-! A supplied random-start two-wall SDER on the same Brownian basis
agrees with the constructed paths through the genuine lower lifetime. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw

open TwoRegularJointStage (SuppliedTwoRegularRankedReflectedPrefix)

section StageComparison

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u c : ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x)

local notation "F" => RandomInitialDualClock.prefixes G
local notation "κ" => RandomInitialDualClock.stageClock F
local notation "q" => RandomInitialDualClock.stageSensor F
local notation "lo" => lower G w
local notation "hi" => upper G w

/-- Both actual individual pushes and the supplied upper state agree
up to each genuine lower compact clock. -/
theorem StageConstruction.supplied_ranked_prefix_agreement
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hy : ∀ ω, StrictMono (y ω))
    (j : ℕ) {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}
    (U : SuppliedTwoRegularRankedReflectedPrefix P XB hXB ℱ hXBa hindX
      (fun z => Real.sqrt (2*a z)) b w l u X Y (κ j))
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, Y t ω = RandomInitialDualClock.raw F j t ω)
    (hInitial : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hDom : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i, X t ω i ∈ Icc l u)
    (hInc : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k)) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
      rawX G w x A.prefixes j t ω i = X t ω i ∧
        ((A.prefixes j).equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        ((A.prefixes j).equation i).upperPush ω t = (U.equation i).upperPush ω t := by
  obtain ⟨K,hbC,_,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dl Du Lb hb
  have hClock (ω : Ω) : κ j ω = boundedClosedExitTime (q j) (scalarInteriorHorizon j) ω :=
    rfl
  have hClockFn : κ j = boundedClosedExitTime (q j) (scalarInteriorHorizon j) := funext hClock
  have hl (i : ι) : ∀ᵐ ω ∂P, ∀ t, t ≤ κ j ω → lo j i ω t ≤ (U.equation i).path t ω := by
    filter_upwards [hY,hDom,hInc,U.path_eq] with ω hYω hD hI hX t ht
    rw [hX t ht i]
    cases hw : w.lower i with
    | none =>
      simpa only [lower,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply] using (hD t ht i).1
    | some k =>
      simpa only [lower,InterlacingWallIndices.wall,hw,RandomInitialDualClock.wallPath_apply,
        RandomInitialDualClock.walls_eq_raw F j ω ht,hYω t ht] using (hI t ht).1 i k hw
  have hu (i : ι) : ∀ᵐ ω ∂P, ∀ t, t ≤ κ j ω → (U.equation i).path t ω ≤ hi j i ω t := by
    filter_upwards [hY,hDom,hInc,U.path_eq] with ω hYω hD hI hX t ht
    rw [hX t ht i]
    cases hw : w.upper i with
    | none =>
      simpa only [upper,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply] using (hD t ht i).2
    | some k =>
      simpa only [upper,InterlacingWallIndices.wall,hw,RandomInitialDualClock.wallPath_apply,
        RandomInitialDualClock.walls_eq_raw F j ω ht,hYω t ht] using (hI t ht).2 i k hw
  have hL (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).lowerPush ω).measure.restrict (Iic (κ j ω)),
      (U.equation i).path t ω = lo j i ω t := by
    filter_upwards [U.lower_support i,hY,U.path_eq] with ω hs hYω hX
    filter_upwards [hs,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [hX t ht i]
    rcases h with ⟨hn,he⟩ | ⟨k,hk,he⟩
    · simpa only [lower,InterlacingWallIndices.wall,hn,ContinuousMap.const_apply] using he
    · simpa only [lower,InterlacingWallIndices.wall,hk,RandomInitialDualClock.wallPath_apply,
        RandomInitialDualClock.walls_eq_raw F j ω ht,hYω t ht] using he
  have hU (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).upperPush ω).measure.restrict (Iic (κ j ω)),
      (U.equation i).path t ω = hi j i ω t := by
    filter_upwards [U.upper_support i,hY,U.path_eq] with ω hs hYω hX
    filter_upwards [hs,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [hX t ht i]
    rcases h with ⟨hn,he⟩ | ⟨k,hk,he⟩
    · simpa only [upper,InterlacingWallIndices.wall,hn,ContinuousMap.const_apply] using he
    · simpa only [upper,InterlacingWallIndices.wall,hk,RandomInitialDualClock.wallPath_apply,
        RandomInitialDualClock.walls_eq_raw F j ω ht,hYω t ht] using he
  have hEq (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      rawX G w x A.prefixes j t ω i = (U.equation i).path t ω ∧
        ((A.prefixes j).equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        ((A.prefixes j).equation i).upperPush ω t = (U.equation i).upperPush ω t := by
    let d := boundedClosedExitTime (q j) (scalarInteriorHorizon j)
    let S := ((A.prefixes j).equation i).restrictPrefix d
      (Eventually.of_forall fun ω => boundedClosedExitTime_le _ _ ω)
      (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let V := (U.equation i).restrictPrefixWithSupport d (Eventually.of_forall fun ω => (hClock ω).ge)
      (lo j i) (hi j i)
      (by simpa only [d,← hClockFn] using hl i) (by simpa only [d,← hClockFn] using hu i)
      (by simpa only [d,← hClockFn] using hL i) (by simpa only [d,← hClockFn] using hU i)
    have hVD : ∀ᵐ ω ∂P, ∀ t ≤ d ω, V.path t ω ∈ Icc l u := by
      filter_upwards [hDom,U.path_eq] with ω hD hX t ht
      have htk : t ≤ κ j ω := ht.trans (hClock ω).ge
      change (U.equation i).path t ω ∈ Icc l u
      rw [hX t htk i]
      exact hD t htk i
    have h₀ : S.path 0 =ᵐ[P] V.path 0 := by
      filter_upwards [hInitial,U.path_eq] with ω hInit hX
      change ((A.prefixes j).equation i).path 0 ω = (U.equation i).path 0 ω
      rw [(A.prefixes j).initial i ω,hX 0 bot_le i,hInit i]
    have h := S.path_push_unique_of_contact V
      (RandomInitialDualClock.stageSensor_adapted F j)
      (Eventually.of_forall (RandomInitialDualClock.stageSensor_continuous F j))
      scalarLinearYWModulus K (fun z hz v hv _ => hN z hz v hv)
      (Eventually.of_forall fun ω t _ => (A.prefixes j).domain i ω t) hVD Lb hbC h₀
      (Eventually.of_forall fun ω t _ => lower_lt_upper G w hlu hy j ω t i)
    exact h.mono fun ω hω t ht => hω t (ht.trans (hClock ω).le)
  filter_upwards [ae_all_iff.mpr hEq,U.path_eq] with ω h hX t ht i
  exact ⟨(h i t ht).1.trans (hX t ht i),(h i t ht).2⟩

end StageComparison

/-- Original local equations of a supplied pair with the two physical
reflecting primal endpoints and the strict lower killing time. -/
structure SuppliedTwoRegularRandomPredeathSystem {Ω ι : Type*} {n : ℕ}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (l u : ℝ) (w : InterlacingWallIndices ι (Fin (n+1)))
    (x : ι → ℝ) (y : Ω → Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → ι → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  lower_initial : lower 0 =ᵐ[P] y
  lower_adapted : StronglyAdapted ℱ lower
  lower_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i, lower t ω i ∈ Ioo l u) ∧ StrictMono (lower t ω) ∧ ContinuousAt (fun s => lower s ω) t
  upper_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ∀ i, upper t ω i ∈ Icc l u
  ranked_incidence : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i k, w.lower i = some k → lower t ω k ≤ upper t ω i) ∧
    (∀ i k, w.upper i = some k → upper t ω i ≤ lower t ω k)
  lower_death : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, lifetime ω = (d : WithTop ℝ≥0) →
    0 < d ∧ IsLowerDeathTrace (Ioo l u) (fun t => lower t ω) d
  lower_prefix : ∀ (T : ℝ≥0) (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    ∃ V : ∀ i, UnreflectedPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i))
      (hind (.inr i)) (fun z => Real.sqrt (2*a z)) (fun z => deriv a z-b z) r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (V i).path t ω = lower t ω i
  upper_prefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    Nonempty (SuppliedTwoRegularRankedReflectedPrefix P (fun i => B (.inl i))
      (fun i => hB (.inl i)) ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
      (fun z => Real.sqrt (2*a z)) b w l u upper lower r)

section PairComparison

variable {Ω ι : Type*} [Fintype ι] {n : ℕ}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {x : ι → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (S : SuppliedTwoRegularRandomPredeathSystem P B hB ℱ hBa hind a b l u w x y)

omit [Fintype ι] in
/-- Observe both supplied rows in their original coordinate labels. -/
def SuppliedTwoRegularRandomPredeathSystem.observation (t : ℝ≥0) (ω : Ω) :
    (ι → ℝ) × (Fin (n+1) → ℝ) :=
  (S.upper t ω,S.lower t ω)

variable {c : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : ∀ j, RandomInitialInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) E (fun ω => y ω j))
  (A : StageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G w x)

local notation "F" => RandomInitialDualClock.prefixes G
local notation "κ" => RandomInitialDualClock.stageClock F
local notation "τ" => RandomInitialDualClock.lifetime G
local notation "Z" => StageConstruction.observation G w x A

include S in
/-- Compare the supplied pair through every lower cutoff and hence
throughout its live lifetime, once the autonomous lower equations agree. -/
theorem supplied_predeath_agreement_of_lower_stages
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hy : ∀ ω, StrictMono (y ω))
    (hLife : S.lifetime =ᵐ[P] τ)
    (hLower : ∀ j, ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ κ j ω, S.lower t ω = RandomInitialDualClock.raw F j t ω) :
    S.lifetime =ᵐ[P] τ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
        S.observation t ω = Z t ω := by
  refine ⟨hLife,?_⟩
  have hA (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      S.observation t ω =
        (rawX G w x A.prefixes j t ω,RandomInitialDualClock.raw F j t ω) := by
    obtain ⟨V⟩ := S.upper_prefix (κ j) (RandomInitialDualClock.stageClock_isStoppingTime F j)
      ⟨scalarInteriorHorizon j,RandomInitialDualClock.stageClock_le_horizon F j⟩
      ((hLower j).mono fun _ h => h.1)
    have hDom : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i, S.upper t ω i ∈ Icc l u := by
      filter_upwards [S.upper_live,hLower j] with ω hU hL t ht
      exact hU t ((WithTop.coe_le_coe.mpr ht).trans_lt hL.1)
    have hInc := (S.ranked_incidence.and (hLower j)).mono
      (fun ω h t ht => h.1 t ((WithTop.coe_le_coe.mpr ht).trans_lt h.2.1))
    have hEq := StageConstruction.supplied_ranked_prefix_agreement G w x A R hlu Dl Du Lb hb hy
      j V ((hLower j).mono fun _ h => h.2) S.upper_initial hDom hInc
    filter_upwards [hEq,hLower j] with ω he hL t ht
    exact Prod.ext (funext fun i => (he t ht i).1.symm) (hL.2 t ht)
  filter_upwards [ae_all_iff.mpr hA,A.patch,RandomInitialDualClock.path_eq_raw_on_common_prefix G]
    with ω hA hX hY t hT
  obtain ⟨j,hj⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω t).mp hT
  refine (hA j t hj.le).trans (Prod.ext ?_ ?_)
  · exact funext fun i => (hX j t hj.le i).1
  · exact (hY j t (hj.le.trans (RandomInitialDualClock.stageClock_le_physical F j ω))).symm

/-- Original random-start local equations determine the entire predeath
pair and the strict lower lifetime on the same Brownian basis. -/
theorem supplied_predeath_agreement
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb Ly : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ Ioo l u, ∀ z ∈ Ioo l u, x ≠ z →
      (Real.sqrt (a x)-Real.sqrt (a z))^2 ≤ ρ |x-z|)
    (hy : ∀ ω, StrictMono (y ω))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    S.lifetime =ᵐ[P] τ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
        S.observation t ω = Z t ω := by
  have hEq := (predeathLowerLifetime_eq_reference_of_equations G S.lower S.lower_adapted
    S.lifetime S.lifetime_isStoppingTime S.lower_initial hy hNull S.lower_live S.lower_death
    S.lower_prefix hρ 2 Ly (sqrt_two_noise_bound hNoise) hyb).2
  have hStages (j : ℕ) : ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ κ j ω, S.lower t ω = RandomInitialDualClock.raw F j t ω := by
    filter_upwards [hEq,RandomInitialDualClock.stageClock_strict_lt_lifetime G hy,
      RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω h hlt hp
    have hj := (hlt j).trans_eq h.1.symm
    exact ⟨hj,fun t ht => (h.2 t ((WithTop.coe_le_coe.mpr ht).trans_lt hj)).trans
      (hp j t (ht.trans (RandomInitialDualClock.stageClock_le_physical F j ω)))⟩
  exact supplied_predeath_agreement_of_lower_stages S G A R hlu Dl Du Lb hb hy
    (hEq.mono fun _ h => h.1) hStages

end PairComparison

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
