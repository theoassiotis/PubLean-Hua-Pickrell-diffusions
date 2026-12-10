module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomGluing
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomSuppliedSystem

/-! Comparison with supplied original upper equations on the actual
finite mixed autonomous lower stopping prefixes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.TwoRegularJointStage

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {𝒢 ℱ : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ) (YB := YB) (hYB := hYB)
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    a b d l u x y)

local notation "Row" => Fin (n+1) → ℝ
local notation "ranked" => InterlacingWallIndices.equal (n+1)
local notation "τ" => C.lifetime
local notation "κ" => C.cutoff
local notation "lo" => wallPath C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "hi" => upperWall C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "T" => scalarInteriorHorizon
local notation "σ" => (fun z => Real.sqrt (2*a z))

/-- Every closed compact cutoff precedes physical killing. At the cutoff
the lower gaps are still positive and every lower coordinate is below u. -/
theorem cutoff_lt_lifetime :
    ∀ᵐ ω ∂P, ∀ j, (κ j ω : WithTop ℝ≥0) < τ ω := by
  filter_upwards [C.lt_lifetime_iff_physical_lower,C.lower_patch] with ω hLive hp j
  apply (hLive (κ j ω)).2
  have h (s : ℝ≥0) (hs : s ≤ κ j ω) :
      StrictMono (C.lower.path s ω) ∧ ∀ i, C.lower.path s ω i < u := by
    rw [hp j s (hs.trans (C.cutoff_le_horizon j ω))]
    have hY := C.rawLower_on_cutoff j ω hs
    exact ⟨hY.1,fun i => (hY.2 i).2.trans_lt (rightCap_lt C.capBase_mem.2 j)⟩
  exact ⟨fun ⟨s,hs,hc⟩ => hc (h s hs).1.injective,fun s hs => (h s hs).2⟩

/-- The literal primal state and both individual pushes are determined
by the original equation once the same autonomous lower prefix is used. -/
theorem supplied_upper_prefix_agrees
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (j : ℕ) {X Y : ℝ≥0 → Ω → Row}
    (U : SuppliedTwoRegularRankedReflectedPrefix P XB hXB ℱ hXBa hindX
      σ b ranked l u X Y (κ j))
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, Y t ω = C.lower.raw j t ω)
    (hInitial : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hDom : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i, X t ω i ∈ Icc l u)
    (hInc : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, equalInterlaces (X t ω) (Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
      C.rawUpper j t ω i = X t ω i ∧
        ((C.upper j).equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        ((C.upper j).equation i).upperPush ω t = (U.equation i).upperPush ω t := by
  have hlu := C.capBase_mem.1.trans C.capBase_mem.2
  obtain ⟨K,hbC,_,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dₗ Dᵤ L hb
  have hLo : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i, lo j i ω t = Y t ω i := by
    filter_upwards [hY] with ω hy t ht i
    exact congrFun ((walls_eq_raw C.lower.raw y C.capBase u j ω ht).trans (hy t ht).symm) i
  have hHi : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
      hi j i ω t = (((ranked).upper i).map (Y t ω)).getD u := by
    filter_upwards [hLo] with ω hl t ht i
    cases hk : (ranked).upper i with
    | none => simp only [upperWall,InterlacingWallIndices.wall,hk,ContinuousMap.const_apply,
        Option.map_none,Option.getD_none]
    | some k =>
      rw [upperWall_of_rank C.lower.raw y C.capBase u C.lower.raw_continuous j hk,
        Option.map_some,Option.getD_some]
      exact hl t ht k
  have hl (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, lo j i ω t ≤ (U.equation i).path t ω := by
    filter_upwards [hLo,hInc,U.path_eq] with ω hl hXY hX t ht
    rw [hX t ht i,hl t ht i]
    exact (hXY t ht).1 i
  have hu (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, (U.equation i).path t ω ≤ hi j i ω t := by
    filter_upwards [hHi,hInc,hDom,U.path_eq] with ω hu hXY hd hX t ht
    rw [hX t ht i,hu t ht i]
    cases hk : (ranked).upper i with
    | none => exact (hd t ht i).2
    | some k => exact (InterlacingWallIndices.equal_weak_incidence (hXY t ht)).2 i k hk
  have hL (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).lowerPush ω).measure.restrict (Iic (κ j ω)),
        (U.equation i).path t ω = lo j i ω t := by
    filter_upwards [U.lower_support i,hLo,U.path_eq] with ω hs hl hX
    filter_upwards [hs,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [hX t ht i,hl t ht i]
    rcases h with ⟨hn,_⟩ | ⟨k,hk,he⟩
    · rw [InterlacingWallIndices.equal_lower] at hn
      exact (Option.some_ne_none _ hn).elim
    · have heq : i = k := Option.some.inj hk
      subst k
      exact he
  have hU (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).upperPush ω).measure.restrict (Iic (κ j ω)),
        (U.equation i).path t ω = hi j i ω t := by
    filter_upwards [U.upper_support i,hHi,U.path_eq] with ω hs hu hX
    filter_upwards [hs,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [hX t ht i,hu t ht i]
    rcases h with ⟨hn,he⟩ | ⟨k,hk,he⟩
    · simpa only [hn,Option.map_none,Option.getD_none] using he
    · simpa only [hk,Option.map_some,Option.getD_some] using he
  have hEq (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
        C.rawUpper j t ω i = (U.equation i).path t ω ∧
          ((C.upper j).equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
          ((C.upper j).equation i).upperPush ω t = (U.equation i).upperPush ω t := by
    let η := boundedClosedExitTime (C.cutoffSensor j) (T j)
    have hη : η = κ j := (C.cutoff_eq_closedExit j).symm
    let S := (C.upperEquation j i).restrictPrefix η
      (Eventually.of_forall fun ω => le_of_eq (congrFun hη ω))
      (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let V := (U.equation i).restrictPrefixWithSupport η
      (Eventually.of_forall fun ω => le_of_eq (congrFun hη ω))
      (lo j i) (hi j i)
      (by simpa only [hη] using hl i) (by simpa only [hη] using hu i)
      (by simpa only [hη] using hL i) (by simpa only [hη] using hU i)
    have hVD : ∀ᵐ ω ∂P, ∀ t ≤ η ω, V.path t ω ∈ Icc l u := by
      filter_upwards [hDom,U.path_eq] with ω hd hx t ht
      have hτ : t ≤ κ j ω := ht.trans_eq (congrFun hη ω)
      change (U.equation i).path t ω ∈ Icc l u
      rw [hx t hτ i]
      exact hd t hτ i
    have h0 : S.path 0 =ᵐ[P] V.path 0 := by
      filter_upwards [hInitial,U.path_eq] with ω hInit hx
      change ((C.upper j).equation i).path 0 ω = (U.equation i).path 0 ω
      rw [(C.upper j).initial i ω,hx 0 bot_le i,hInit i]
    have h := S.path_push_unique_of_contact V (C.cutoffSensor_adapted j)
      (Eventually.of_forall (C.cutoffSensor_continuous j)) scalarLinearYWModulus K
      (fun v hv z hz _ => hN v hv z hz)
      (Eventually.of_forall fun ω t _ => (C.upper j).domain i ω t) hVD L hbC h0
      (Eventually.of_forall fun ω t _ => C.walls_separated_on_stage j ω t i)
    exact h.mono fun ω hω t ht => hω t (ht.trans_eq (congrFun hη ω).symm)
  filter_upwards [ae_all_iff.mpr hEq,U.path_eq] with ω he hx t ht i
  exact ⟨(he i t ht).1.trans (hx t ht i),(he i t ht).2⟩

/-- Supply the exact original upper prefixes at the constructed lower
cutoffs. If the supplied autonomous lower path and clock already agree,
then the original joint positions agree before killing and both upper
pushes agree through each closed prefix. -/
theorem supplied_predeath_agreement_of_lower_path
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    {X Y : ℝ≥0 → Ω → Row} {τ' : Ω → WithTop ℝ≥0}
    (hLife : τ' =ᵐ[P] τ)
    (hLower : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω → Y t ω = C.lower.path t ω)
    (hInitial : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hDom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω →
      ∀ i, X t ω i ∈ Icc l u)
    (hInc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω → equalInterlaces (X t ω) (Y t ω))
    (hPrefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∃ U₀ : ℝ≥0, ∀ ω, r ω ≤ U₀) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < τ' ω) →
      Nonempty (SuppliedTwoRegularRankedReflectedPrefix P XB hXB ℱ hXBa hindX σ b ranked l u X Y r)) :
    ∃ U : ∀ j, SuppliedTwoRegularRankedReflectedPrefix P XB hXB ℱ hXBa hindX σ b ranked l u X Y (κ j),
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω → C.observation t ω = (X t ω,Y t ω)) ∧
      ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
        C.upwardPush t ω i = ((U j).equation i).lowerPush ω t ∧
        C.downwardPush t ω i = ((U j).equation i).upperPush ω t := by
  have hCut : ∀ᵐ ω ∂P, ∀ j, (κ j ω : WithTop ℝ≥0) < τ' ω := by
    filter_upwards [C.cutoff_lt_lifetime,hLife] with ω hc he j
    exact (hc j).trans_eq he.symm
  have hS (j : ℕ) : IsStoppingTime ℱ (fun ω => (κ j ω : WithTop ℝ≥0)) := fun t =>
    C.lower_to_joint t _ (C.cutoff_isStoppingTime_lower j t)
  let U (j : ℕ) := (hPrefix (κ j) (hS j) ⟨T j,C.cutoff_le_horizon j⟩
    (hCut.mono fun _ h => h j)).some
  have hActual (j : ℕ) :
      ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
        C.rawUpper j t ω i = X t ω i ∧
          ((C.upper j).equation i).lowerPush ω t = ((U j).equation i).lowerPush ω t ∧
          ((C.upper j).equation i).upperPush ω t = ((U j).equation i).upperPush ω t := by
    apply C.supplied_upper_prefix_agrees R Dₗ Dᵤ L hb j (U j) ?_ hInitial ?_ ?_
    · filter_upwards [hCut,hLower,C.lower_patch] with ω hc hy hp t ht
      exact (hy t ((WithTop.coe_le_coe.mpr ht).trans_lt (hc j))).trans
        (hp j t (ht.trans (C.cutoff_le_horizon j ω)))
    · filter_upwards [hCut,hDom] with ω hc hx t ht
      exact hx t ((WithTop.coe_le_coe.mpr ht).trans_lt (hc j))
    · filter_upwards [hCut,hInc] with ω hc hh t ht
      exact hh t ((WithTop.coe_le_coe.mpr ht).trans_lt (hc j))
  have hPatch := C.upperPatch_of_bcPlus R Dₗ Dᵤ L hb
  refine ⟨U,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hActual,hPatch,hLower,hLife] with ω ha hp hy he t ht
    obtain ⟨j,hj⟩ := (C.lt_lifetime_iff ω t).mp (ht.trans_eq he)
    exact Prod.ext (funext fun i => ((hp j t hj.le i).1).symm.trans (ha j t hj.le i).1)
      (hy t ht).symm
  · filter_upwards [ae_all_iff.mpr hActual,hPatch] with ω ha hp j t ht i
    exact ⟨(hp j t ht i).2.1.symm.trans (ha j t ht i).2.1,
      (hp j t ht i).2.2.symm.trans (ha j t ht i).2.2⟩

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction
