module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneRegularLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneWallSuppliedComparison

/-! A supplied original one-wall equation restarts in its prescribed
physical law, including an arbitrary initial distribution. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hSide : ∀ y ∈ I, if isLower then wall < y else y < wall)

variable (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
  (hXc : ∀ ω, Continuous (fun r => X r ω))
  (hState : ∀ᵐ ω ∂P, ∀ r, X r ω ∈ insert wall I)
  (hEq : ∀ T : ℝ≥0, ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b
    isLower (scalarConstantWall wall) (fun _ => T), ∀ᵐ ω ∂P, ∀ r ≤ T, S.path r ω = X r ω)

include hSide hXa hXc hState hEq in
set_option maxHeartbeats 2100000 in
/-- Exact restart in original coordinates for the supplied continuous
process, with no deterministic-start or YW premise. -/
theorem supplied_restart_of_oneRegular
    (s t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (X (s+t)) =
      ((P.restrict A).map (X s)).bind (fun y => F.realStartKernel_of_regular R D hNull (y,t)) := by
  let τ (n : ℕ) := scalarOneWallClock E n X
  let G (n : ℕ) := {ω | X 0 ω ∈ Icc (E.lower n) (E.upper n)}
  let V (r : ℝ≥0) (n : ℕ) :=
    ((A ∩ G n) ∩ {ω | s+t < scalarInteriorHorizon n}) ∩ {ω | r < τ n ω}
  have hG (n : ℕ) : MeasurableSet[ℱ 0] (G n) := (hXa 0).measurable measurableSet_Icc
  have hClock (n : ℕ) : Measurable (τ n) := stopping_time_nnreal_measurable <|
    compactScalarOneWallExit_isStoppingTime hXa hXc isLower (E.lower n) (E.upper n)
      (scalarInteriorHorizon n)
  have hA' : MeasurableSet A := ℱ.le s _ hA
  have hVm (r : ℝ≥0) (n : ℕ) : MeasurableSet (V r n) := by
    let C := {ω : Ω | s+t < scalarInteriorHorizon n}
    have hC : MeasurableSet C := by by_cases h : s+t < scalarInteriorHorizon n <;> simp [C,h]
    exact ((hA'.inter (ℱ.le 0 _ (hG n))).inter hC).inter (measurableSet_lt measurable_const (hClock n))
  have hτ_mono (ω : Ω) : Monotone (fun n => τ n ω) := by
    intro n m hnm
    let q (j : ℕ) := halfLineSensor (!isLower) (E.cutoff j) X
    have hτ (j : ℕ) : τ j = boundedClosedExitTime (q j) (scalarInteriorHorizon j) :=
      scalarOneWallClock_eq_closedExit E j X
    by_contra! h
    have hCap : τ m ω < scalarInteriorHorizon m := h.trans_le
      ((boundedClosedExitTime_le (q n) (scalarInteriorHorizon n) ω).trans
        (scalarInteriorHorizon_monotone hnm) |> fun h' => by rwa [← hτ n] at h')
    have hM := boundedClosedExitTime_touch (q m) _ ω
      (halfLineSensor_continuous _ _ X ω (hXc ω)) (hτ m ▸ hCap)
    have hN := boundedClosedExitTime_before (q n) (scalarInteriorHorizon n) ω (τ m ω) (hτ n ▸ h)
    rw [← hτ m] at hM
    have hLe : q n (τ m ω) ω ≤ q m (τ m ω) ω := by
      have hOrd := E.ordered n m hnm
      cases isLower
      · exact sub_le_sub_left hOrd _
      · exact sub_le_sub_right hOrd _
    exact hN.not_ge (hLe.trans hM)
  have hCov (ω : Ω) (hω : ∀ r, X r ω ∈ insert wall I) :
      ∃ n, X 0 ω ∈ Icc (E.lower n) (E.upper n) ∧ s+t < scalarInteriorHorizon n ∧ s+t < τ n ω := by
    let C := (fun r => X r ω) '' Icc (0 : ℝ≥0) (s+t)
    have hC : IsCompact C := isCompact_Icc.image (hXc ω)
    have hCn : C.Nonempty := ⟨X 0 ω,⟨0,⟨le_rfl,bot_le⟩,rfl⟩⟩
    have hCI : C ⊆ insert wall I := by
      rintro y ⟨r,_,rfl⟩
      exact hω r
    have hBnd (y : ℝ) (hy : y ∈ insert wall I) : if isLower then wall ≤ y else y ≤ wall := by
      rcases mem_insert_iff.mp hy with rfl | hy
      · cases isLower <;> exact le_rfl
      · have h := hSide y hy
        cases isLower <;> exact h.le
    obtain ⟨j,hj⟩ := scalarInteriorHorizon_covers (s+t)
    have hChart : ∃ n, ∀ r ≤ s+t, 0 < halfLineSensor (!isLower) (E.cutoff n) X r ω := by
      cases isLower
      · have hm := hCI (hC.sInf_mem hCn)
        have hs : ∃ n, E.cutoff n < sInf C := by
          rcases mem_insert_iff.mp hm with he | he
          · exact ⟨0,he ▸ E.wall_gap 0⟩
          · exact E.covers _ he
        obtain ⟨n,hn⟩ := hs
        refine ⟨n,fun r hr => sub_pos.mpr (hn.trans_le ?_)⟩
        exact csInf_le hC.bddBelow ⟨r,⟨bot_le,hr⟩,rfl⟩
      · have hm := hCI (hC.sSup_mem hCn)
        have hs : ∃ n, sSup C < E.cutoff n := by
          rcases mem_insert_iff.mp hm with he | he
          · exact ⟨0,he ▸ E.wall_gap 0⟩
          · exact E.covers _ he
        obtain ⟨n,hn⟩ := hs
        refine ⟨n,fun r hr => ?_⟩
        have hLe : X r ω ≤ sSup C := le_csSup hC.bddAbove ⟨r,⟨bot_le,hr⟩,rfl⟩
        exact sub_pos.mpr (hLe.trans_lt hn)
    obtain ⟨n,hn⟩ := hChart
    let m := max n j
    have hm := hj.trans_le (scalarInteriorHorizon_monotone (le_max_right n j))
    have hPos (r : ℝ≥0) (hr : r ≤ s+t) : 0 < halfLineSensor (!isLower) (E.cutoff m) X r ω := by
      have hOrd := E.ordered n m (le_max_left n j)
      have h := hn r hr
      cases isLower
      · exact h.trans_le (sub_le_sub_left hOrd _)
      · exact h.trans_le (sub_le_sub_right hOrd _)
    refine ⟨m,?_,hm,?_⟩
    · have h0 := hPos 0 bot_le
      have hWall := hBnd _ (hω 0)
      cases isLower
      · exact ⟨(sub_pos.mp h0).le,hWall⟩
      · exact ⟨hWall,(sub_pos.mp h0).le⟩
    · rw [show τ m = _ from scalarOneWallClock_eq_closedExit E m X]
      apply lt_of_not_ge
      intro ht
      have hc := boundedClosedExitTime_touch (halfLineSensor (!isLower) (E.cutoff m) X)
        (scalarInteriorHorizon m) ω (halfLineSensor_continuous _ _ X ω (hXc ω)) (ht.trans_lt hm)
      exact (hPos _ ht).not_ge hc
  have hEvent (r : ℝ≥0) (hr : r ≤ s+t) : ∀ᵐ ω ∂P,
      (ω ∈ A ↔ ∃ n, ω ∈ V r n) ∧ Monotone (fun n => ω ∈ V r n) := by
    filter_upwards [hState] with ω hω
    refine ⟨?_,?_⟩
    · constructor
      · intro ha
        obtain ⟨n,h₀,h₁,h₂⟩ := hCov ω hω
        exact ⟨n,⟨⟨ha,h₀⟩,h₁⟩,hr.trans_lt h₂⟩
      · rintro ⟨n,⟨⟨ha,_⟩,_⟩,_⟩
        exact ha
    · rintro n m hnm ⟨⟨⟨ha,h₀⟩,h₁⟩,h₂⟩
      exact ⟨⟨⟨ha,E.chart_mono hnm h₀⟩,h₁.trans_le (scalarInteriorHorizon_monotone hnm)⟩,
        h₂.trans_le (hτ_mono ω hnm)⟩
  let Kc (n : ℕ) (y : ℝ) := oneWallLifetimeChartLaw F.charts n (y,t)
  let Kl (y : ℝ) := F.realStartKernel_of_regular R D hNull (y,t)
  have hKm (n : ℕ) : Measurable (Kc n) :=
    (measurable_oneWallLifetimeChartLaw_of_regular R D hNull F.charts n).comp
      (measurable_id.prodMk measurable_const)
  have hKlm : Measurable Kl := (F.realStartKernel_of_regular R D hNull).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hKCon : Monotone Kc := fun _ _ h y =>
    oneWallLifetimeChartLaw_monotone_of_regular R D F.charts h (y,t)
  have hKlim (y : ℝ) (U : Set ℝ) (hU : MeasurableSet U) :
      Kl y U = ⨆ n, Kc n y U :=
    F.realStartKernel_of_regular_apply_eq_iSup_chart R D hNull (y,t) hU
  have hPiece (n : ℕ) :
      (P.restrict (V (s+t) n)).map (X (s+t)) = ((P.restrict (V s n)).map (X s)).bind (Kc n) := by
    by_cases hCap : s+t < scalarInteriorHorizon n
    · let T := scalarInteriorHorizon n
      let l := E.lower n
      let u := E.upper n
      let hlu := E.lower_lt_upper n
      let ext := (E.exists_twoRegularExtension_of_bcPlus R D n).some
      have hS : ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b
          isLower (scalarConstantWall (if isLower then l else u)) (fun _ => T),
          ∀ᵐ ω ∂P, ∀ r ≤ T, S.path r ω = X r ω := by
        change ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b
          isLower (scalarConstantWall (if isLower then E.lower n else E.upper n)) (fun _ => T), _
        rw [E.physical_wall n]
        exact hEq T
      obtain ⟨S,hS⟩ := hS
      obtain ⟨C,hC⟩ := suppliedOneWall_matching_compact ext hlu T X hXa (Eventually.of_forall hXc)
        (fun N _ => hNull N) S hS
      let Y (r : ℝ≥0) (ω : Ω) := C.path ω r
      let τY := scalarOneWallClock E n Y
      let ξ (ω : Ω) := (projIcc l u hlu.le (X 0 ω)).val
      have hξa : StronglyMeasurable[ℱ 0] ξ :=
        (continuous_subtype_val.comp continuous_projIcc).comp_stronglyMeasurable (hXa 0)
      have hξ (ω : Ω) : ξ ω ∈ Icc l u := (projIcc l u hlu.le (X 0 ω)).property
      have hAn : MeasurableSet[ℱ s] (A ∩ G n) := hA.inter (ℱ.mono bot_le _ (hG n))
      have hLaw := oneWallLifetimeChart_randomInitial_restart_of_regular R D hNull F.charts n
        hξa hξ C s t hCap hAn
      change (P.restrict ((A ∩ G n) ∩ {ω | s+t < τY ω})).map (Y (s+t)) =
        ((P.restrict ((A ∩ G n) ∩ {ω | s < τY ω})).map (Y s)).bind (Kc n) at hLaw
      have hSet (r : ℝ≥0) : (A ∩ G n) ∩ {ω | r < τY ω} =ᵐ[P] V r n := by
        filter_upwards [hC] with ω hω
        change (ω ∈ A ∩ G n ∧ r < τY ω) =
          ((ω ∈ A ∩ G n ∧ s+t < scalarInteriorHorizon n) ∧ r < τ n ω)
        apply propext
        simp only [hCap,and_true]
        apply and_congr_right
        intro hh
        have h := (hω hh.2).1
        change τ n ω = τY ω at h
        rw [h]
      have hObs (r : ℝ≥0) : Y r =ᵐ[P.restrict (V r n)] X r := by
        filter_upwards [ae_restrict_mem (hVm r n),ae_restrict_of_ae hC] with ω hω hc
        exact ((hc hω.1.1.2).2 r hω.2.le).symm
      rw [Measure.restrict_congr_set (hSet (s+t)),Measure.restrict_congr_set (hSet s),
        Measure.map_congr (hObs (s+t)),Measure.map_congr (hObs s)] at hLaw
      exact hLaw
    · simp [V,hCap]
  have hM (r : ℝ≥0) : Measurable (X r) := ((hXa r).mono (ℱ.le r)).measurable
  exact map_restrict_eq_bind_of_killed_exhaustion P (X s) (X (s+t)) (hM s) (hM (s+t))
    (V s) (V (s+t)) A A (hVm s) (hVm (s+t)) hA' hA'
    (hEvent s le_self_add) (hEvent (s+t) le_rfl) Kc Kl hKm hKlm hKCon hKlim hPiece

variable {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q = ⊤
    else scalarFellerLowerSigma a b I c k q = ⊤)

include hSide hXa hXc hState hEq in
/-- The original earlier-event law on the physical half-closed carrier. -/
theorem supplied_observation_restart_of_oneRegular (z₀ : ↑(insert wall I : Set ℝ))
    (s t : ℝ≥0) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let Y (r : ℝ≥0) (ω : Ω) := observationIn z₀ id (X r ω)
    (P.restrict A).map (Y t) =
      (F.originalOneRegularScalarTransitions R D hNull hc hk hq hSigma).kernel s t ∘ₘ
        (P.restrict A).map (Y s) := by
  let Y (r : ℝ≥0) (ω : Ω) := observationIn z₀ id (X r ω)
  let d := t-s
  have hS := R.isOpen.measurableSet.insert wall
  have hYm (r : ℝ≥0) : Measurable (Y r) :=
    (measurable_observationIn hS z₀ measurable_id).comp (((hXa r).mono (ℱ.le r)).measurable)
  have hRead (r : ℝ≥0) : (Subtype.val : ↑(insert wall I : Set ℝ) → ℝ) ∘ Y r =ᵐ[P.restrict A] X r :=
    ae_restrict_of_ae (hState.mono fun ω h => observationIn_coe_of_mem z₀ id _ (h r))
  have hKm : Measurable (fun y : ℝ => F.realStartKernel_of_regular R D hNull (y,d)) :=
    (F.realStartKernel_of_regular R D hNull).measurable.comp (measurable_id.prodMk measurable_const)
  have hRestart := F.supplied_restart_of_oneRegular R D hNull hSide X hXa hXc hState hEq
    s d hA
  rw [show s+d=t from add_tsub_cancel_of_le hst] at hRestart
  change (P.restrict A).map (Y t) =
    F.oneRegularScalarKernel R D hNull d ∘ₘ (P.restrict A).map (Y s)
  apply (MeasurableEmbedding.subtype_coe hS).map_injective
  rw [Measure.map_map measurable_subtype_coe (hYm t),Measure.map_congr (hRead t),
    Measure.map_comp _ _ measurable_subtype_coe,hRestart,← Measure.map_congr (hRead s),
    ← Measure.map_map measurable_subtype_coe (hYm s),
    Measure.bind_map measurable_subtype_coe.aemeasurable hKm.aemeasurable]
  congr 1
  funext z
  rw [Kernel.map_apply _ measurable_subtype_coe,F.oneRegularScalarKernel_map R D hNull,
    realStartKernel_of_regular,extendStartKernel_apply_of_mem hS _ _ z.property]
  rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
