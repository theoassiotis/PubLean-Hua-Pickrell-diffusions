module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallMixedRegularComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerMixedSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualCDFDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpeedPairMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensity

/-! The finite physical mixed construction agrees with the one-wall lifetime
law, retaining the atom at the genuine absorbing endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}

private theorem closedExit_le_of_hit {q : ℝ≥0 → Ω → ℝ} {T r : ℝ≥0} {ω : Ω}
    (hr : r ≤ T) (h : q r ω ≤ 0) : boundedClosedExitTime q T ω ≤ r :=
  csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hr,h⟩)

private theorem closedExit_le_of_sensor_le (q r : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (h : ∀ t, q t ω ≤ r t ω) : boundedClosedExitTime q T ω ≤ boundedClosedExitTime r T ω := by
  apply le_csInf ⟨T,Or.inr (mem_singleton T)⟩
  intro t ht
  rcases ht with ht | ht
  · exact closedExit_le_of_hit ht.1 ((h t).trans ht.2)
  · exact (boundedClosedExitTime_le q T ω).trans_eq (mem_singleton_iff.mp ht).symm

private theorem absorbingEndpoints_eq (hlu : l < u) :
    scalarAbsorbingLower (Ioo l u) = (l : EReal) ∧
      scalarAbsorbingUpper (Ioo l u) = (u : EReal) := by
  have hCl (e : ℝ) (he : e ∈ Icc l u) : (e : EReal) ∈ closure (Real.toEReal '' Ioo l u) :=
    mem_closure_image continuous_coe_real_ereal.continuousAt (by rwa [closure_Ioo hlu.ne])
  have hBnd : closure (Real.toEReal '' Ioo l u) ⊆
      Icc (scalarAbsorbingLower (Ioo l u)) (scalarAbsorbingUpper (Ioo l u)) :=
    closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact coe_mem_scalarAbsorbingBounds hz) isClosed_Icc
  refine ⟨le_antisymm (hBnd (hCl l ⟨le_rfl,hlu.le⟩)).1 (le_sInf ?_),
    le_antisymm (sSup_le ?_) (hBnd (hCl u ⟨hlu.le,le_rfl⟩)).2⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr hz.1.le
  · rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr hz.2.le

namespace ScalarOneWallFamily

variable {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E (fun _ => x))
  (A : ScalarTwoRegularExtension a b l u)
  (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind A.diffusion A.drift univ
    (l-1) l x u (u+1) ((l+u)/2))
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)

local notation "e" => (if isLower then u else l)

include hWall hlu hnull in
/-- The finite physical path agrees with each compact one-wall
approximation up to its artificial exit clock, including the clock time. -/
theorem compactClock_agrees_finiteMixedPath (n : ℕ) :
    ∀ᵐ ω ∂P, F.clock n ω ≤ G.mixedClock isLower (scalarInteriorHorizon n) ω ∧
      ∀ t ≤ F.clock n ω, F.path t ω = G.path t ω := by
  let T := scalarInteriorHorizon n
  let κ := F.clock n
  let τ := G.mixedClock isLower T
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (F.compact n).path ω t
  let q := halfLineSensor (!isLower) (E.cutoff n) X
  let r := halfLineSensor (!isLower) (E.cutoff n) G.path
  let rPhys := halfLineSensor (!isLower) e G.path
  let z := fun t ω => min (q t ω) (r t ω)
  let θ := boundedClosedExitTime r T
  let η := boundedClosedExitTime z T
  let w : Ω → C(ℝ≥0, ℝ) := scalarConstantWall wall
  have hWeq : compactScalarOneWall isLower l u = w := by
    change scalarConstantWall (if isLower then l else u) = scalarConstantWall wall
    rw [hWall]
  have hw : wall ∈ Icc l u := by
    rw [hWall]
    cases isLower
    · exact ⟨hlu.le,le_rfl⟩
    · exact ⟨le_rfl,hlu.le⟩
  have hSub : Icc (E.lower n) (E.upper n) ⊆ Icc l u := by
    intro y hy
    rcases E.chart_subset_state n hy with rfl | hi
    · exact hw
    · exact Ioo_subset_Icc_self hi
  have hAl : l - 1 < l := by linarith
  have huC : u < u + 1 := by linarith
  have hG := G.path_regular A.regular (mem_univ _) hAl hlu huC (subset_univ _)
  obtain ⟨S,hS,_⟩ : ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * A.diffusion z)) A.drift isLower w τ,
      S.path = G.path ∧ ∀ ω t, t ≤ τ ω → S.path t ω = G.mixedPath isLower t ω := by
    rw [← hWeq]
    exact G.exists_mixed_source_oneWallPrefixEquation A.regular (mem_univ _)
      hAl hlu huC (subset_univ _) hnull isLower T
  have hCutWeq : compactScalarOneWall isLower (E.lower n) (E.upper n) = w := by
    cases isLower <;> rfl
  obtain ⟨U₀,hU₀,_⟩ : ∃ U : OneWallPrefixEquation P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b isLower w κ, U.path = X ∧ U.push = (F.compact n).push := by
    rw [← hCutWeq]
    exact (F.compact n).prefix_equation T
  have hURange : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, U₀.path t ω ∈ Icc l u := by
    rw [hU₀]
    filter_upwards [F.path_mem_prefix,F.path_push_prefix] with ω hm hp t ht
    change (F.compact n).path ω t ∈ Icc l u
    rw [← (hp n t ht).1]
    exact hSub (hm n t ht)
  let U := U₀.congrCoefficients (fun z => Real.sqrt (2 * A.diffusion z)) A.drift
    (hURange.mono fun _ h t ht => congrArg (fun f : ℝ => Real.sqrt (2 * f)) (A.diffusion_eq (h t ht)).symm)
    (hURange.mono fun _ h t ht => (A.drift_eq (h t ht)).symm)
  have hU : U.path = X := hU₀
  have hraw : ∀ᵐ ω ∂P, τ ω = boundedClosedExitTime rPhys T ω := by
    have h := G.mixedClock_eq_source_exit A.regular (mem_univ _) hAl hlu huC (subset_univ _) isLower
    exact h.mono fun _ he => he T
  have hθτ : ∀ᵐ ω ∂P, θ ω ≤ τ ω := by
    filter_upwards [hraw] with ω h
    rw [h]
    apply closedExit_le_of_sensor_le
    intro t
    have hcut := E.cutoff_mem n
    cases isLower
    · change G.path t ω - E.cutoff n ≤ G.path t ω - l
      exact sub_le_sub_left hcut.1.le _
    · change E.cutoff n - G.path t ω ≤ u - G.path t ω
      exact sub_le_sub_right hcut.2.le _
  have hκ : κ = boundedClosedExitTime q T := scalarOneWallClock_eq_closedExit E n X
  have hη (ω : Ω) : η ω = min (θ ω) (κ ω) := by
    rw [hκ]
    simpa only [η,z,min_self, min_comm (boundedClosedExitTime q T ω)] using
      boundedClosedExitTime_min_sensor_horizon q r T T ω
  have hηS : ∀ᵐ ω ∂P, η ω ≤ τ ω :=
    hθτ.mono fun ω h => (hη ω).trans_le ((min_le_left _ _).trans h)
  have hηU (ω : Ω) : η ω ≤ κ ω := (hη ω).trans_le (min_le_right _ _)
  have hqC (ω : Ω) : Continuous (q · ω) :=
    halfLineSensor_continuous (!isLower) (E.cutoff n) X ω ((F.compact n).path ω).continuous
  have hrC : ∀ᵐ ω ∂P, Continuous (r · ω) := hG.mono fun ω h =>
    halfLineSensor_continuous (!isLower) (E.cutoff n) G.path ω h.1
  have hzC : ∀ᵐ ω ∂P, Continuous (z · ω) := hrC.mono fun ω h => (hqC ω).min h
  have hza : StronglyAdapted ℱ z := by
    have hqa : StronglyAdapted ℱ q := halfLineSensor_stronglyAdapted (F.compact n).adapted _ _
    have hra : StronglyAdapted ℱ r := halfLineSensor_stronglyAdapted G.path_adapted _ _
    intro t
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hqa t).prodMk (hra t))
  have hSdom : ∀ᵐ ω ∂P, ∀ t ≤ η ω, S.path t ω ∈ Icc l u := by
    rw [hS]
    exact hG.mono fun _ h t _ => h.2 t
  have hUdom : ∀ᵐ ω ∂P, ∀ t ≤ η ω, U.path t ω ∈ Icc l u :=
    hURange.mono fun ω h t ht => h t (ht.trans (hηU ω))
  have hInit : S.path 0 =ᵐ[P] U.path 0 := by
    rw [hS,hU]
    exact Eventually.of_forall fun ω =>
      (G.path_initial A.regular (mem_univ _) (subset_univ _)
        (Icc_subset_Icc hAl.le huC.le (hSub (F.initial_mem n ω))) ω).trans ((F.compact n).initial ω).symm
  have hAgree := S.path_push_consistent_of_regular_chart U A.regular hw z T hza hzC hηS
    (Eventually.of_forall hηU) hSdom hUdom hInit
  filter_upwards [hAgree,hθτ,hrC,F.path_push_prefix] with ω hAgree hθτ hrC hPrefix
  have hEq (t : ℝ≥0) (ht : t ≤ min (κ ω) (θ ω)) : G.path t ω = X t ω := by
    have ht' : t ≤ η ω := by
      rw [hη ω,min_comm]
      exact ht
    simpa only [hS,hU] using (hAgree t ht').1
  have hClock : κ ω = θ ω := by
    rw [hκ]
    apply scalar_closedExit_eq_of_shared_prefix q r T ω (hqC ω) hrC
    intro t ht
    rw [← hκ] at ht
    simp only [q,r,halfLineSensor,hEq t ht]
  refine ⟨hClock.trans_le hθτ,?_⟩
  intro t ht
  exact ((hPrefix n t ht).1).trans (hEq t (le_min ht (ht.trans_eq hClock))).symm


include hWall hlu hnull in
/-- The first hit of the finite absorbing wall equals the genuine
one-wall lifetime. Before that hit the paths agree, and at and after
the hit the conservative mixed law retains the endpoint. -/
theorem ae_lifetime_and_absorbedPath_eq_finiteMixed :
    ∀ᵐ ω ∂P,
      F.lifetime ω = compactScalarOneWallLifetime isLower l u G.path ω ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < F.lifetime ω → F.path t ω = G.path t ω) ∧
      ∀ t : ℝ≥0, F.absorbedPath t ω = (G.mixedPath isLower t ω : EReal) := by
  let Θ := compactScalarOneWallLifetime isLower l u G.path
  have hAl : l - 1 < l := by linarith
  have huC : u < u + 1 := by linarith
  have hG := G.path_regular A.regular (mem_univ _) hAl hlu huC (subset_univ _)
  have hCap : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (G.mixedClock isLower t ω : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (Θ ω) :=
    (G.mixedClock_eq_source_exit A.regular (mem_univ _) hAl hlu huC (subset_univ _) isLower).mono
      fun ω h t => by rw [h t]; exact compactScalarOneWallExit_eq_min_lifetime isLower l u G.path t ω
  have hStages := ae_all_iff.mpr (F.compactClock_agrees_finiteMixedPath A G hWall hlu hnull)
  have he : E.oppositeEndpoint = Real.toEReal e := by
    obtain ⟨hL,hU⟩ := absorbingEndpoints_eq hlu
    cases isLower
    · exact hL
    · exact hU
  filter_upwards [hStages,hG,hCap,F.clock_tendsto_finite_lifetime,F.finite_lifetime_compact_escape]
    with ω hStages hG hCap hTendsto hEscape
  have hTerminal (s : ℝ≥0) (hs : F.lifetime ω = (s : WithTop ℝ≥0)) :
      (G.path s ω : EReal) = E.oppositeEndpoint := by
    have hPath := ((continuous_coe_real_ereal.comp hG.1).tendsto s).comp
      ((hTendsto s hs).mono_right nhdsWithin_le_nhds)
    apply tendsto_nhds_unique hPath
    apply E.cutoff_tendsto_oppositeEndpoint.congr'
    filter_upwards [hEscape s hs ∅ isCompact_empty (empty_subset _)] with n hn
    exact congrArg Real.toEReal (hn.2.1.symm.trans ((hStages n).2 _ le_rfl))
  have hLe : F.lifetime ω ≤ Θ ω := by
    apply iSup_le
    intro n
    have hn := (WithTop.coe_le_coe.mpr (hStages n).1)
    rw [hCap] at hn
    exact hn.trans (min_le_right _ _)
  have hLife : F.lifetime ω = Θ ω := by
    apply le_antisymm hLe
    by_contra! hlt
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
    have hT : G.path s ω = e := EReal.coe_injective ((hTerminal s hs.symm).trans he)
    have hTouch : halfLineSensor (!isLower) e G.path s ω ≤ 0 := by
      rw [halfLineSensor,hT]
      cases isLower <;> simp
    have hHit : Θ ω ≤ (s : WithTop ℝ≥0) := sInf_le ⟨s,hTouch,rfl⟩
    exact hlt.not_ge (hHit.trans_eq hs)
  have hBefore (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < F.lifetime ω) : F.path t ω = G.path t ω := by
    obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
    exact (hStages n).2 t hn.le
  refine ⟨hLife,hBefore,?_⟩
  intro t
  rw [absorbedPath,ScalarCompactReflectedScaleFamily.mixedPath]
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · have hClock : G.mixedClock isLower t ω = t := by
      apply WithTop.coe_injective
      rw [hCap,min_eq_left (ht.trans_eq hLife).le]
    rw [ite_eq_left ht,hClock,hBefore t ht]
  · have hLeT : F.lifetime ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt ht
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) hLeT)
    have hClock : G.mixedClock isLower t ω = s := by
      apply WithTop.coe_injective
      rw [hCap,← hLife,← hs,min_eq_right (hs.trans_le hLeT)]
    rw [ite_eq_right ht,hClock,hTerminal s hs.symm]

include hWall hlu hnull in
/-- Restriction of the finite mixed law to the half-closed live interval
recovers the actual strict-survival law. The reflecting endpoint stays
in the carrier and the absorbing endpoint is removed. -/
theorem map_finiteMixedPath_restrict_eq_lifetimeLaw (t : ℝ≥0) :
    (P.map (G.mixedPath isLower t)).restrict (insert wall (Ioo l u)) =
      (P.restrict {ω | (t : WithTop ℝ≥0) < F.lifetime ω}).map (F.path t) := by
  let live := {ω | (t : WithTop ℝ≥0) < F.lifetime ω}
  let Z := G.mixedPath isLower t
  have hGm : AEMeasurable Z P := G.mixedPath_aemeasurable_of_regular A.regular
    (mem_univ _) hlu (mem_univ _) (mem_univ _) isLower t
  have hAgree := F.ae_lifetime_and_absorbedPath_eq_finiteMixed A G hWall hlu hnull
  have hPath : ∀ᵐ ω ∂P, ω ∈ live → Z ω = F.path t ω := by
    filter_upwards [hAgree] with ω h hω
    have he := h.2.2 t
    change (t : WithTop ℝ≥0) < F.lifetime ω at hω
    rw [absorbedPath,ite_eq_left hω] at he
    exact EReal.coe_injective he.symm
  have hSet : Z ⁻¹' (insert wall (Ioo l u)) =ᵐ[P] live := by
    filter_upwards [hPath,hAgree,F.path_mem_before_lifetime] with ω hPath hAgree hMem
    apply propext
    change (Z ω ∈ insert wall (Ioo l u)) ↔ ((t : WithTop ℝ≥0) < F.lifetime ω)
    by_cases hω : (t : WithTop ℝ≥0) < F.lifetime ω
    · exact ⟨fun _ => hω,fun _ => (hPath hω).symm ▸ hMem t hω⟩
    · constructor
      · intro hZ
        have he := hAgree.2.2 t
        rw [absorbedPath,ite_eq_right hω] at he
        exact (E.coe_ne_oppositeEndpoint_of_mem hZ he.symm).elim
      · exact fun h => (hω h).elim
  rw [Measure.restrict_map_of_aemeasurable hGm (isOpen_Ioo.measurableSet.insert wall),
    Measure.restrict_congr_set hSet]
  apply Measure.map_congr
  have hLiveSet : MeasurableSet live :=
    measurableSet_lt measurable_const F.lifetime_isStoppingTime.measurable'
  filter_upwards [ae_restrict_mem hLiveSet,ae_restrict_of_ae hPath] with ω hω hPath
  exact hPath hω

end ScalarOneWallFamily


namespace ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

variable {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)

include F hlu Dₗ Dᵤ hnull in
/-- The original right-reflected primal CDF is the left-reflected dual tail.
Both actual one-wall lifetime laws retain their opposite absorbing atom. -/
theorem actualRightReflecting_absorbedCDF_eq_dualTail (x y : Ioo l u) (t : ℝ≥0) :
    X.absorbedRealCDF t x.val y.val =
      ((Y.actual ⟨y.val,mem_insert_of_mem l y.property⟩).absorbedLaw t).real (Ici (x.val : EReal)) := by
  let xw : ↥(insert u (Ioo l u)) := ⟨x.val,mem_insert_of_mem u x.property⟩
  let yw : ↥(insert l (Ioo l u)) := ⟨y.val,mem_insert_of_mem l y.property⟩
  let xc : Icc l u := ⟨x.val,Ioo_subset_Icc_self x.property⟩
  let yc : Icc l u := ⟨y.val,Ioo_subset_Icc_self y.property⟩
  let U := F.primal xc
  let V := F.dual yc
  have hX : (X.actual xw).absorbedLaw t =
      Measure.map (fun ω => (U.mixedPath false t ω : EReal)) P :=
    Measure.map_congr (((X.actual xw).ae_lifetime_and_absorbedPath_eq_finiteMixed A U rfl hlu hnull).mono
      fun _ h => h.2.2 t)
  have hY : (Y.actual yw).absorbedLaw t =
      Measure.map (fun ω => (V.mixedPath true t ω : EReal)) P :=
    Measure.map_congr (((Y.actual yw).ae_lifetime_and_absorbedPath_eq_finiteMixed
      (A.swap Dₗ Dᵤ hlu) V rfl hlu hnull).mono fun _ h => h.2.2 t)
  have hUm := U.mixedPath_aemeasurable_of_regular A.regular (mem_univ _) hlu
    (mem_univ _) (mem_univ _) false t
  have hVm := V.mixedPath_aemeasurable_of_regular A.regular.dual (mem_univ _) hlu
    (mem_univ _) (mem_univ _) true t
  rw [X.absorbedRealCDF_apply xw.property,hX,hY,map_toEReal_real_Iic hUm,map_toEReal_real_Ici hVm]
  exact F.cdf hlu x y false t

end ScalarTwoRegularMixedSiegmundFamily
end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {E : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hnoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "N" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "K" => G.ambientReflectedTimeKernel hlu hNull L hb
local notation "speed" => scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1

include hWall in
/-- The actual killed mixed row is a submeasure of the fully reflected
row driven by the same Brownian path. This includes a start at the
reflecting endpoint and a zero mixed row at the absorbing endpoint. -/
theorem mixed_realTimeKernel_le_ambientReflectedTimeKernel (t : ℝ≥0) (x : ℝ) :
    N t x ≤ K t x := by
  change F.realStartKernel hNull R D L hb hρ hnoise (x,t) ≤ K t x
  by_cases hx : x ∈ insert wall (Ioo l u)
  · rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,t) hx]
    have hxC : x ∈ Icc l u := by
      rcases hx with rfl | h
      · rw [hWall]
        cases isLower
        · exact ⟨hlu.le,le_rfl⟩
        · exact ⟨le_rfl,hlu.le⟩
      · exact Ioo_subset_Icc_self h
    let xc : Icc l u := ⟨x,hxC⟩
    let U := G.reflected xc
    let X := F.actual ⟨x,hx⟩
    have hK : K t x = P.map (U.path t) := by
      change (G.reflectedTimeLaw hlu t (projIcc l u hlu.le x)).map Subtype.val = _
      rw [projIcc_of_mem hlu.le hxC,G.map_reflectedTimeLaw_coe]
    have hPath := X.ae_lifetime_and_absorbedPath_eq_finiteMixed A U hWall hlu
      (fun S _ hS => hNull S hS)
    apply Measure.le_iff.mpr
    intro s hs
    have hUmeas : Measurable (U.path t) := ((U.path_adapted t).mono (ℱ.le t)).measurable
    rw [F.law_apply _ t hs,hK,Measure.map_apply hUmeas hs]
    apply measure_mono_ae
    filter_upwards [hPath] with ω hω hsω
    change U.path t ω ∈ s
    rw [← hω.2.1 t hsω.2]
    exact hsω.1
  · rw [F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (x,t) hx]
    exact bot_le

include G hWall hlu in
/-- On every compact positive-time slab, all actual mixed rows are
uniformly dominated by a finite multiple of the physical speed measure. -/
theorem exists_mixed_realTimeKernel_le_smul_speed_on_timeSlab (δ T : ℝ≥0) (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t ∈ Icc δ T, ∀ x : ℝ, N t x ≤ C • speed := by
  let J : Set (ℝ × ℝ × ℝ) := Icc (δ : ℝ) (T : ℝ) ×ˢ (Icc l u ×ˢ Icc l u)
  let d := G.reflectedRelativeDensity hlu hNull L hb R
  have hJ : IsCompact J := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hCont : ContinuousOn (fun z : ℝ × ℝ × ℝ => d z.1.toNNReal z.2.1 z.2.2) J :=
    (G.reflectedRelativeDensity_continuousOn_positive hlu hNull L hb R).mono
      (fun _ hz => ⟨(NNReal.coe_pos.mpr hδ).trans_le hz.1.1,mem_univ _⟩)
  obtain ⟨M,hM⟩ := hJ.exists_bound_of_continuousOn hCont
  refine ⟨ENNReal.ofReal M,ENNReal.ofReal_lt_top,?_⟩
  intro t ht x
  let z := projIcc l u hlu.le x
  have ht₀ : 0 < t := hδ.trans_le ht.1
  refine (F.mixed_realTimeKernel_le_ambientReflectedTimeKernel G hWall hlu hNull R D L hb hρ hnoise t x).trans ?_
  rw [← G.ambientReflectedTimeKernel_projIcc hlu hNull L hb t x,
    G.ambientReflectedTimeKernel_eq_reflectedRelativeDensity hlu hNull L hb R ht₀,
    ← withDensity_const]
  apply withDensity_mono
  have hSupp : ∀ᵐ y ∂speed, y ∈ Ioo l u :=
    ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R)
  filter_upwards [hSupp] with y hy
  have hMem : ((t : ℝ),z.val,y) ∈ J :=
    ⟨⟨NNReal.coe_le_coe.mpr ht.1,NNReal.coe_le_coe.mpr ht.2⟩,
      z.property,Ioo_subset_Icc_self hy⟩
  have hBound := hM _ hMem
  simp only [Real.toNNReal_coe,Real.norm_eq_abs] at hBound
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hBound)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
