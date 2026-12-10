module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneWallInitialEvent
public import InterlacingDiffusions.Stochastic.RegularOneWallConstruction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedScale

/-! Compare the original arbitrary-start supplied path with a genuine
compact one-wall solution through the actual shared compact cutoff. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {isLower : Bool}

set_option maxHeartbeats 1700000 in
theorem suppliedOneWall_matching_compact
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (S : OneWallPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b
      isLower (scalarConstantWall (if isLower then l else u)) (fun _ => T))
    (hS : ∀ᵐ ω ∂P, ∀ r ≤ T, S.path r ω = X r ω) :
    let ξ (ω : Ω) := (projIcc l u hlu.le (X 0 ω)).val
    ∃ C : CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b isLower l u ξ,
      let Y (r : ℝ≥0) (ω : Ω) := C.path ω r
      ∀ᵐ ω ∂P, X 0 ω ∈ Icc l u →
        compactScalarOneWallExit isLower l u X T ω = compactScalarOneWallExit isLower l u Y T ω ∧
        ∀ r ≤ compactScalarOneWallExit isLower l u X T ω, X r ω = Y r ω := by
  classical
  let ξ (ω : Ω) := (projIcc l u hlu.le (X 0 ω)).val
  have hξa : StronglyMeasurable[ℱ 0] ξ :=
    (continuous_subtype_val.comp continuous_projIcc).comp_stronglyMeasurable (hXa 0)
  have hξ (ω : Ω) : ξ ω ∈ Icc l u := (projIcc l u hlu.le (X 0 ω)).property
  let σ' := fun r => Real.sqrt (2*E.diffusion r)
  have hσ : EqOn σ' (fun r => Real.sqrt (2*a r)) (Icc l u) :=
    fun _ hr => congrArg (fun d : ℝ => Real.sqrt (2*d)) (E.diffusion_eq hr)
  obtain ⟨C'⟩ := exists_compactScalarOneWallSolution_of_regular_chart hB ℱ hBa hind hNull
    E.regular isLower l u hlu ξ hξa hξ
  let C := C'.congrCoefficients hξ _ _ hσ E.drift_eq
  refine ⟨C,?_⟩
  let Y (r : ℝ≥0) (ω : Ω) := C.path ω r
  let w := if isLower then l else u
  let d := if isLower then u else l
  let qX := halfLineSensor (!isLower) d X
  let qY := halfLineSensor (!isLower) d Y
  let q (r : ℝ≥0) (ω : Ω) := min (qX r ω) (qY r ω)
  let τX := compactScalarOneWallExit isLower l u X T
  let τY := compactScalarOneWallExit isLower l u Y T
  let τ := boundedClosedExitTime q T
  let A := {ω | X 0 ω ∈ Icc l u}
  have hAF : MeasurableSet[ℱ 0] A := (hXa 0).measurable measurableSet_Icc
  have hτ (ω : Ω) : τ ω = min (τX ω) (τY ω) := by
    change boundedClosedExitTime q T ω = min (boundedClosedExitTime qX T ω) (boundedClosedExitTime qY T ω)
    have h := boundedClosedExitTime_min_sensor_horizon qX qY T T ω
    simpa only [min_self,q] using h
  have hτX (ω : Ω) : τ ω ≤ τX ω := (hτ ω).trans_le (min_le_left _ _)
  have hτY (ω : Ω) : τ ω ≤ τY ω := (hτ ω).trans_le (min_le_right _ _)
  have hτT (ω : Ω) : τ ω ≤ T := boundedClosedExitTime_le _ _ _
  have hYa : StronglyAdapted ℱ Y := C.adapted
  have hYc (ω : Ω) : Continuous (fun r => Y r ω) := (C.path ω).continuous
  have hqa : StronglyAdapted ℱ q := by
    have h1 := halfLineSensor_stronglyAdapted hXa (!isLower) d
    have h2 := halfLineSensor_stronglyAdapted hYa (!isLower) d
    intro r
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((h1 r).prodMk (h2 r))
  have hqXc : ∀ᵐ ω ∂P, Continuous (qX · ω) :=
    hXc.mono fun ω hc => halfLineSensor_continuous _ _ X ω hc
  have hqYc (ω : Ω) : Continuous (qY · ω) := halfLineSensor_continuous _ _ Y ω (hYc ω)
  have hqc : ∀ᵐ ω ∂P, Continuous (q · ω) := hqXc.mono fun ω hc => hc.min (hqYc ω)
  obtain ⟨U,hU,hUP⟩ : ∃ U : OneWallPrefixEquation P B hB ℱ hBa hind
    (fun r => Real.sqrt (2*a r)) b isLower (scalarConstantWall w) τY,
      U.path = Y ∧ U.push = C.push := by cases isLower <;> exact C.prefix_equation T
  let S' := S.restrictPrefix τ (Eventually.of_forall hτT)
  let U' := U.restrictPrefix τ (Eventually.of_forall hτY)
  let J := S'.pasteInitialEvent U' A hAF
  have hJ (r : ℝ≥0) (ω : Ω) (hω : ω ∈ A) : J.path r ω = S.path r ω := by
    simp [J,Set.piecewise,hω,S',OneWallPrefixEquation.restrictPrefix]
  have hJ' (r : ℝ≥0) (ω : Ω) (hω : ω ∉ A) : J.path r ω = Y r ω := by
    simp [J,Set.piecewise,hω,U',OneWallPrefixEquation.restrictPrefix,hU]
  have hUDom : ∀ᵐ ω ∂P, ∀ r ≤ τ ω, U'.path r ω ∈ Icc l u := by
    filter_upwards [C.wall_bound] with ω hc r hr
    have h0 : Y 0 ω ∈ Icc l u := by simpa only [Y,C.initial] using hξ ω
    change U.path r ω ∈ Icc l u
    rw [hU]
    exact compactScalarOneWallExit_prefix_mem isLower l u (hYc ω) h0 hc (hr.trans (hτY ω))
  have hJDom : ∀ᵐ ω ∂P, ∀ r ≤ τ ω, J.path r ω ∈ Icc l u := by
    filter_upwards [hUDom,hXc,hS,S.wall_bound] with ω hu hc he hb r hr
    by_cases hω : ω ∈ A
    · rw [hJ r ω hω,he r (hr.trans (hτT ω))]
      have hStart : X 0 ω ∈ Icc l u := hω
      have hHalf : X 0 ω ∈ closedHalfLine (!isLower) d := by
        cases isLower
        · exact hStart.1
        · exact hStart.2
      have hArt := halfLineExitClock_prefix_mem (!isLower) d X ω T hc hHalf r (hr.trans (hτX ω))
      have hPhys := hb r (hr.trans (hτT ω))
      rw [he r (hr.trans (hτT ω))] at hPhys
      cases isLower
      · exact ⟨hArt,hPhys⟩
      · exact ⟨hPhys,hArt⟩
    · rw [hJ' r ω hω,← hU]
      exact hu r hr
  let J' := J.congrCoefficients σ' E.drift
    (hJDom.mono fun _ h r hr => (hσ (h r hr)).symm)
    (hJDom.mono fun _ h r hr => (E.drift_eq (h r hr)).symm)
  let V' := U'.congrCoefficients σ' E.drift
    (hUDom.mono fun _ h r hr => (hσ (h r hr)).symm)
    (hUDom.mono fun _ h r hr => (E.drift_eq (h r hr)).symm)
  have hInit : J'.path 0 =ᵐ[P] V'.path 0 := by
    filter_upwards [hS] with ω he
    change J.path 0 ω = U.path 0 ω
    rw [hU]
    by_cases hω : ω ∈ A
    · rw [hJ 0 ω hω,he 0 bot_le,show Y 0 ω = ξ ω from C.initial ω]
      exact congrArg Subtype.val (projIcc_of_mem hlu.le hω).symm
    · exact hJ' 0 ω hω
  have hw : w ∈ Icc l u := by cases isLower <;> simp [w,hlu.le]
  have hMatch := J'.path_push_unique_on_regular_chart V' E.regular hw hqa hqc hJDom hUDom hInit
  filter_upwards [hMatch,hS,hqXc] with ω hm hs hc hω
  have hPath (r : ℝ≥0) (hr : r ≤ τ ω) : X r ω = Y r ω := by
    have he := (hm r hr).1
    change J.path r ω = U.path r ω at he
    rw [hJ r ω hω,hU,hs r (hr.trans (hτT ω))] at he
    exact he
  have hExit : τX ω = τY ω := by
    apply scalar_closedExit_eq_of_shared_prefix qX qY T ω hc (hqYc ω)
    intro r hr
    have h := hPath r ((hτ ω).symm ▸ hr)
    simp only [qX,qY,halfLineSensor,h]
  exact ⟨hExit,fun r hr => hPath r ((hτ ω).symm ▸ le_min hr (hExit ▸ hr))⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
