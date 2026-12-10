module

public import InterlacingDiffusions.Stochastic.GreaterYRegularLivePrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointSupplied

/-! Same-basis comparison of an actual supplied greater-Y upper equation
with the constructed moving-gap system. Both actual individual pushes
are identified before the physical reflected lower collision. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
open TwoRegularJointStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a d l u y)
  {x : Fin n → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G x)

local notation "κ" => (fun j => clock G (C.delta j) (scalarInteriorHorizon j))
local notation "lo" => (fun j => lower G (C.delta j) (scalarInteriorHorizon j))
local notation "hi" => (fun j => upper G (C.delta j) (scalarInteriorHorizon j))
local notation "σ" => (fun z => Real.sqrt (2*a z))
local notation "w" => InterlacingWallIndices.greaterY n

/-- A supplied actual upper prefix has the same state and both individual
pushes as the constructed prefix. Only its original local equation,
interlacing, initial state, and genuine Stieltjes support are used. -/
theorem StageConstruction.supplied_upper_prefix_agreement
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (j : ℕ) {X : ℝ≥0 → Ω → Fin n → ℝ}
    (U : SuppliedTwoRegularRankedReflectedPrefix P XB hXB ℱ hXBa hindX
      σ b w l u X G.path (κ j))
    (hInitial : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hInc : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, greaterYInterlaces (X t ω) (G.path t ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
      rawX G C.delta x C.prefixes j t ω i = X t ω i ∧
        ((C.prefixes j).equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        ((C.prefixes j).equation i).upperPush ω t = (U.equation i).upperPush ω t := by
  obtain ⟨K,hbC,_,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dl Du Lb hb
  let q := interlacingGapSensor (C.delta j) G.path
  let T := scalarInteriorHorizon j
  have hClock (ω : Ω) : κ j ω = boundedClosedExitTime q T ω := rfl
  have hClockFn : κ j = boundedClosedExitTime q T := funext hClock
  have hl (i : Fin n) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, lo j i ω t ≤ (U.equation i).path t ω := by
    filter_upwards [hInc,U.path_eq] with ω hI hX t ht
    rw [hX t ht i]
    simpa only [lower,wallPath,ContinuousMap.coe_mk,walls_eq_path G _ _ ω ht] using (hI t ht i).1
  have hu (i : Fin n) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, (U.equation i).path t ω ≤ hi j i ω t := by
    filter_upwards [hInc,U.path_eq] with ω hI hX t ht
    rw [hX t ht i]
    simpa only [upper,wallPath,ContinuousMap.coe_mk,walls_eq_path G _ _ ω ht] using (hI t ht i).2
  have hL (i : Fin n) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).lowerPush ω).measure.restrict (Iic (κ j ω)),
      (U.equation i).path t ω = lo j i ω t := by
    filter_upwards [U.lower_support i,U.path_eq] with ω hs hX
    filter_upwards [hs,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [hX t ht i]
    have he : X t ω i = G.path t ω i.castSucc := by
      rcases h with ⟨hn,_⟩ | ⟨k,hk,he⟩
      · exact (Option.some_ne_none i.castSucc hn).elim
      · have hk' : i.castSucc = k := Option.some.inj hk
        exact hk' ▸ he
    simpa only [lower,wallPath,ContinuousMap.coe_mk,walls_eq_path G _ _ ω ht] using he
  have hU (i : Fin n) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).upperPush ω).measure.restrict (Iic (κ j ω)),
      (U.equation i).path t ω = hi j i ω t := by
    filter_upwards [U.upper_support i,U.path_eq] with ω hs hX
    filter_upwards [hs,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [hX t ht i]
    have he : X t ω i = G.path t ω i.succ := by
      rcases h with ⟨hn,_⟩ | ⟨k,hk,he⟩
      · exact (Option.some_ne_none i.succ hn).elim
      · have hk' : i.succ = k := Option.some.inj hk
        exact hk' ▸ he
    simpa only [upper,wallPath,ContinuousMap.coe_mk,walls_eq_path G _ _ ω ht] using he
  have hEq (i : Fin n) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      rawX G C.delta x C.prefixes j t ω i = (U.equation i).path t ω ∧
        ((C.prefixes j).equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        ((C.prefixes j).equation i).upperPush ω t = (U.equation i).upperPush ω t := by
    let r := boundedClosedExitTime q T
    let S := ((C.prefixes j).equation i).restrictPrefix r
      (Eventually.of_forall fun ω => boundedClosedExitTime_le q T ω)
      (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let V := (U.equation i).restrictPrefixWithSupport r
      (Eventually.of_forall fun ω => (hClock ω).ge) (lo j i) (hi j i)
      (by simpa only [r,← hClockFn] using hl i) (by simpa only [r,← hClockFn] using hu i)
      (by simpa only [r,← hClockFn] using hL i) (by simpa only [r,← hClockFn] using hU i)
    have hVD : ∀ᵐ ω ∂P, ∀ t ≤ r ω, V.path t ω ∈ Icc l u := by
      filter_upwards [hInc,U.path_eq] with ω hI hX t ht
      have htk : t ≤ κ j ω := ht.trans (hClock ω).ge
      change (U.equation i).path t ω ∈ Icc l u
      rw [hX t htk i]
      exact ⟨(G.domain ω t i.castSucc).1.trans (hI t htk i).1,
        (hI t htk i).2.trans (G.domain ω t i.succ).2⟩
    have h₀ : S.path 0 =ᵐ[P] V.path 0 := by
      filter_upwards [hInitial,U.path_eq] with ω hInit hX
      change ((C.prefixes j).equation i).path 0 ω = (U.equation i).path 0 ω
      rw [(C.prefixes j).initial i ω,hX 0 bot_le i,hInit i]
    have hq := interlacingGapControl_process ℱ (C.delta j) G.path G.adapted G.continuous
    have h := S.path_push_unique_of_contact V hq.2.2.1 (Eventually.of_forall hq.2.2.2)
      scalarLinearYWModulus K (fun z hz v hv _ => hN z hz v hv)
      (Eventually.of_forall fun ω t _ => (C.prefixes j).domain i ω t) hVD Lb hbC h₀
      (Eventually.of_forall fun ω t _ =>
        walls_strictMono G (C.delta_pos j) (C.gap j) _ ω t i.castSucc_lt_succ)
    exact h.mono fun ω hω t ht => hω t (ht.trans (hClock ω).le)
  filter_upwards [ae_all_iff.mpr hEq,U.path_eq] with ω h hX t ht i
  exact ⟨(h i t ht).1.trans (hX t ht i),(h i t ht).2⟩

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
