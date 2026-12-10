module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobRestartChartUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeConfluentActualDoob
public import InterlacingDiffusions.Stochastic.PositiveTimeChartSurvivalTransfer
public import InterlacingDiffusions.Stochastic.PositiveTimeObservedRowRestart
public import InterlacingDiffusions.Kernel.ConfluentDoobUniformConvergence
public import InterlacingDiffusions.Kernel.ConfluentDoobDeterminantMeasurable

/-! The actual punctured determinant-Doob row is dominated on one local
chart by the Gaussian confluent entrance law. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
attribute [local instance] constructedBrownianDriverMeasure_probability

/-- The actual punctured entrance row, restricted to paths that never
left one interior chart by the observation time, is bounded by a fixed
multiple of the translated Gaussian entrance measure at that time. -/
theorem oneWallDoob_punctured_chart_terminalMeasure_le_gaussianEntrance
    {a b : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {isLower : Bool}
    {W : ScalarOneWallExhaustion I isLower wall} {N : ℕ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (Cb : ℝ≥0) (hb : LipschitzOnWith Cb b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (K : ℝ≥0 → Kernel (interiorStrictChamber I (N+1)) (interiorStrictChamber I (N+1)))
    [∀ t, IsSFiniteKernel (K t)] (hK0 : K 0 = Kernel.id)
    (hRef : ∀ x : interiorStrictChamber I (N+1),
      let z (i : Fin (N+1)) : ↑(insert wall I : Set ℝ) := ⟨x.val i,mem_insert_of_mem _ (x.property.2 i)⟩
      OneWallUpperKilledCarrierReference (constructedBrownianDriverMeasure (Fin (N+1)))
        (constructedBrownianDriverFiltration (Fin (N+1))) wall x K
        (oneWallUpperVectorPath (constructedOneWallUpperFamilies (W := W) R D Cb hb hρ hNoise) z)
        (oneWallUpperJointClock (constructedOneWallUpperFamilies (W := W) R D Cb hb hρ hNoise) z))
    {c : ℝ} (hc : c ∈ I)
    {Cd : ℝ≥0}
    (hdual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x₀)
    (hW : derivativeDeterminant h x₀ ≠ 0)
    (d : ℝ≥0 → ℝ → ℝ → ℝ)
    (hd : ∀ t, Measurable (uncurry (d t)))
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((N+1)-1 : ℕ) (fun z => d t z y) x₀)
    (hMeas : Measurable (fun y : interiorStrictChamber I (N+1) => evaluationDeterminant h y.val))
    (hPos : ∀ y : interiorStrictChamber I (N+1), 0 < evaluationDeterminant h y.val)
    (hEig : ∀ (t : ℝ≥0) (y : interiorStrictChamber I (N+1)),
      ∫⁻ z, ENNReal.ofReal (evaluationDeterminant h z.val) ∂K t y =
        fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h y.val))
    (hDensity :
      letI : SigmaFinite (interiorChamberReferenceMeasure (n := N+1) (volume : Measure ℝ) I) :=
        sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
      ∀ t > 0,
      densityKernel (interiorChamberReferenceMeasure (volume : Measure ℝ) I)
        (strictDoobDeterminantDensity (I := I) d h rate t) =
      hTransform (K t) (fellerDoobEigenvalue rate t)
        (fun z => ENNReal.ofReal (evaluationDeterminant h z.val)))
    (hν : ∀ t > 0, IsProbabilityMeasure
      (confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure (volume : Measure ℝ) I) d h rate x₀ t))
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel (interiorStrictChamber I (N+1)) C(ℝ≥0,E)) [IsMarkovKernel κ]
    (read : C(E,Fin (N+1) → ℝ))
    (Y : interiorStrictChamber I (N+1) → ℝ≥0 → C(ℝ≥0,E) → interiorStrictChamber I (N+1))
    (hY : ∀ x t, StronglyMeasurable (Y x t))
    (hRead : ∀ x t, (fun p => (Y x t p).val) =ᵐ[κ x] fun p => read (p t))
    (hLive : ∀ x, ∀ᵐ p ∂κ x, ∀ t, StrictMono (read (p t)))
    (U : MarkovTransitionFamily (interiorStrictChamber I (N+1)))
    (hKernel : ∀ s t, U.kernel s t = hTransform (K (t-s))
      (fellerDoobEigenvalue rate (t-s)) (fun z => ENNReal.ofReal (evaluationDeterminant h z.val)))
    (hFDD : ∀ x, HasMarkovFiniteDimensionalLaws (κ x) (Y x) (Measure.dirac x) U)
    (P : Measure C(PositiveTime,E))
    (hTail : ∀ s : PositiveTime, P.map (restrict s) = κ ∘ₘ
      confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure (volume : Measure ℝ) I)
        d h rate x₀ s.val) :
    let φ := scalarLampertiPrimitive a c
    ∃ l u : ℝ, x₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧
      ∃ (C : ℝ≥0∞) (g : (Fin (N+1) → ℝ) → Fin (N+1) → ℝ),
        C ≠ ∞ ∧ Measurable g ∧
        (∀ y : interiorStrictChamber I (N+1), g y.val = (lampertiChamber R hc y).val) ∧
        ∀ T : PositiveTime, T.val < 1 →
          ((P.restrict (puncturedChartSurvival read (interiorStrictChamber (Ioo l u) (N+1)) T)).map
            (fun p => g (read (p T)))) ≤
            C • (translatedBrownianEntranceMeasure (N+1) (φ x₀) T).map Subtype.val := by
  classical
  let n := N+1
  let J := interiorStrictChamber I n
  let φ := scalarLampertiPrimitive a c
  let σ := interiorChamberReferenceMeasure (n := n) (volume : Measure ℝ) I
  let : SigmaFinite σ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  let ν := confluentDoobDeterminantMeasure σ d h rate x₀
  let Kd (t : ℝ≥0) := hTransform (K t) (fellerDoobEigenvalue rate t)
    (fun z : J => ENNReal.ofReal (evaluationDeterminant h z.val))
  let G (t : ℝ≥0) := densityKernel σ (strictDoobDeterminantDensity (I := I) d h rate t)
  have hGK (t : ℝ≥0) (ht : 0 < t) : G t = Kd t := hDensity t ht
  have hHom : ∀ s t : ℝ≥0, U.kernel s t = Kd (t-s) := hKernel
  have hShift := entranceShiftTransitions_eq_of_elapsed_family U Kd hHom
  obtain ⟨l,u,hChart,hseg,C,g,hC,hg,hG,hUpper,hEarly⟩ :=
    oneWallDoob_restartKernel_uniform_chart_upper R D Cb hb hρ hNoise K hK0 hRef hc hdual hx₀ h rate hh hW
      hMeas hPos hEig κ read Y hY hRead hLive U hKernel hFDD
  obtain ⟨v,hv⟩ := exists_interior_coalescing_sequence n R.isOpen hx₀
  have hv₀ : Tendsto (fun j => (v j).val) atTop (𝓝 (fun _ => x₀)) := hv.mono_right nhdsWithin_le_nhds
  have hvChart : ∀ᶠ j in atTop, ∀ i, (v j).val i ∈ Ioo l u :=
    eventually_all.mpr fun i => (((continuous_apply i).tendsto _).comp hv₀).eventually
      (isOpen_Ioo.mem_nhds hChart)
  let V := interiorStrictChamber (Ioo l u) n
  have hV : IsOpen V := isOpen_interiorStrictChamber isOpen_Ioo n
  let F (p : C(ℝ≥0,E)) := read.comp p
  have hF : Measurable F := (read.continuous_postcomp (X := ℝ≥0)).measurable
  let κ' := observedPathKernel κ read
  let μ (j : ℕ) := κ' (v j)
  let L (s : ℝ≥0) := openPathSurvival V (fun t (p : C(ℝ≥0,Fin n → ℝ)) => p t) s
  have hLm (s : ℝ≥0) : MeasurableSet (L s) :=
    measurableSet_openPathSurvival hV _ s (fun t _ => ContinuousMap.measurable_eval t)
      (fun p => p.continuous)
  refine ⟨l,u,hChart,hseg,C,g,hC,hg,hG,?_⟩
  intro T hT
  let y (j : ℕ) := lampertiChamber R hc (v j)
  let β (j : ℕ) := (gaussianDyson n T.val (y j)).map Subtype.val
  let ρ := (translatedBrownianEntranceMeasure n (φ x₀) T).map Subtype.val
  have hRef (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
      Tendsto (fun j => β j S) atTop (𝓝 (ρ S)) := by
    let S' : Set (StrictY n) := Subtype.val ⁻¹' S
    have hS' := hS.preimage (f := (Subtype.val : StrictY n → Fin n → ℝ)) measurable_subtype_coe
    let f : StrictY n → ℝ := S'.indicator 1
    let : IsProbabilityMeasure (translatedBrownianEntranceMeasure n (φ x₀) T) :=
      isProbabilityMeasure_translatedBrownianEntranceMeasure _ _ _
    have hf : Measurable f := measurable_const.indicator hS'
    have hf₁ (z : StrictY n) : |f z| ≤ (1 : ℝ) := by
      unfold f
      by_cases h : z ∈ S'
      · rw [indicator_of_mem h]
        simp
      · rw [indicator_of_notMem h]
        norm_num
    have hy₀ := (tendsto_lampertiChamber_coalescingStarts R hc hx₀ v hv₀).mono_right nhdsWithin_le_nhds
    have hReal := tendsto_integral_gaussianDyson_coalescence (φ x₀) T y hy₀ hf hf₁
    have hEval (Q : Measure (StrictY n)) [IsProbabilityMeasure Q] :
        ENNReal.ofReal (∫ z, f z ∂Q) = Q.map Subtype.val S := by
      rw [Measure.map_apply measurable_subtype_coe hS]
      have he : (∫ z, f z ∂Q) = (Q S').toReal := by
        change (∫ z, S'.indicator (fun _ => (1 : ℝ)) z ∂Q) = _
        rw [integral_indicator hS',integral_const]
        simp only [smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ]
        rfl
      rw [he,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hLim := ENNReal.tendsto_ofReal hReal
    rw [hEval] at hLim
    exact hLim.congr (fun j => hEval _)
  apply puncturedChart_terminalMeasure_le_of_strict_restarts P read μ β ρ V hV g hg T C hC hRef
  · filter_upwards [hvChart] with j hj
    have hSource := hUpper (v j) hj T.val T.property hT
    change (((μ j).restrict (L T.val)).map (fun p => g (p T.val))) ≤ C • β j
    rw [show μ j = (κ (v j)).map F from observedPathKernel_apply κ read (v j),
      Measure.restrict_map hF (hLm T.val)]
    change (((κ (v j)).restrict (F ⁻¹' L T.val)).map F).map
      (g ∘ fun p => p T.val) ≤ _
    rw [Measure.map_map (hg.comp (ContinuousMap.measurable_eval T.val)) hF]
    exact hSource
  · intro ε hε
    obtain ⟨r,hr,U₀,hU₀,hExit⟩ := hEarly ε hε
    let s : PositiveTime := ⟨min U₀ (T.val/2),lt_min hU₀ (div_pos T.property (by norm_num))⟩
    have hs : s.val < T.val := (min_le_right _ _).trans_lt (by
      change T.val/2 < T.val
      exact div_lt_self T.property (by norm_num))
    refine ⟨s,hs,?_⟩
    have hvNear := hv₀.eventually (Metric.ball_mem_nhds (fun _ => x₀) hr)
    filter_upwards [hvNear] with j hj
    change μ j (L s.val)ᶜ ≤ ε
    rw [show μ j = (κ (v j)).map F from observedPathKernel_apply κ read (v j),
      Measure.map_apply hF (hLm s.val).compl]
    refine (measure_mono ?_).trans (hExit (v j) hj)
    intro p hp
    change p ∉ openPathSurvival V (fun t p => read (p t)) U₀
    intro h
    apply hp
    exact fun t ht => h t (ht.trans (min_le_left _ _))
  · intro s _ ε hε
    let : IsProbabilityMeasure (ν s.val) := hν s.val s.property
    have hKG : U.kernel 0 s.val = G s.val := by
      rw [hHom,tsub_zero,hGK s.val s.property]
    let : IsMarkovKernel (U.kernel 0 s.val) := U.markov _ _
    let : IsMarkovKernel (G s.val) := hKG ▸ inferInstance
    have hErr := eventually_strictDoobDeterminant_restart_add_comparison σ d h rate x₀ hh hW
      s.property (hJet s.val s.property)
      (measurable_strictDoobDeterminantDensity_of_scalar h rate (hd s.val) hMeas)
      hv ε hε κ'
    have hP : P.map (fun p => read.comp (restrict s p)) = κ' ∘ₘ ν s.val := by
      change P.map (F ∘ restrict s) = κ' ∘ₘ ν s.val
      rw [← Measure.map_map hF (measurable_restrict s), hTail s, Measure.map_comp _ _ hF]
      rfl
    filter_upwards [hErr] with j hj
    intro S hS
    rw [hP,show (μ j).map (shift s.val) = κ' ∘ₘ (U.kernel 0 s.val) (v j) from
      observedPathKernel_shift_eq_comp (isOpen_interiorStrictChamber R.isOpen n).measurableSet
        (v 0) κ read Y hRead U hShift hFDD (v j) s.val,hKG]
    exact (hj S hS).2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
