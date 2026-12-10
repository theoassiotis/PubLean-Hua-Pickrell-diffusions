module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobChartUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobRestartLocalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobRestartLocalization

/-! Observable chart bounds for any continuous reference with the actual
strict determinant Doob laws. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
attribute [local instance] constructedBrownianDriverMeasure_probability

theorem oneWallDoob_restartKernel_uniform_chart_upper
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
    (hMeas : Measurable (fun y : interiorStrictChamber I (N+1) => evaluationDeterminant h y.val))
    (hPos : ∀ y : interiorStrictChamber I (N+1), 0 < evaluationDeterminant h y.val)
    (hEig : ∀ (t : ℝ≥0) (y : interiorStrictChamber I (N+1)),
      ∫⁻ z, ENNReal.ofReal (evaluationDeterminant h z.val) ∂K t y =
        fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h y.val))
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
    (hFDD : ∀ x, HasMarkovFiniteDimensionalLaws (κ x) (Y x) (Measure.dirac x) U) :
    let X (s : ℝ≥0) (p : C(ℝ≥0,E)) := read (p s)
    ∃ l u : ℝ, x₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧
      ∃ (C : ℝ≥0∞) (g : (Fin (N+1) → ℝ) → Fin (N+1) → ℝ),
        C ≠ ∞ ∧ Measurable g ∧
        (∀ y : interiorStrictChamber I (N+1), g y.val = (lampertiChamber R hc y).val) ∧
        (∀ (y : interiorStrictChamber I (N+1)), (∀ i, y.val i ∈ Ioo l u) →
          ∀ T : ℝ≥0, 0 < T → T < 1 →
          (((κ y).restrict (openPathSurvival (interiorStrictChamber (Ioo l u) (N+1)) X T)).map
            (g ∘ X T)) ≤ C • (gaussianDyson (N+1) T (lampertiChamber R hc y)).map Subtype.val) ∧
        (∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∃ T : ℝ≥0, 0 < T ∧
          ∀ y : interiorStrictChamber I (N+1), dist y.val (fun _ => x₀) < r →
            κ y (openPathSurvival (interiorStrictChamber (Ioo l u) (N+1)) X T)ᶜ ≤ δ) := by
  classical
  let n := N+1
  let J := interiorStrictChamber I n
  let X (s : ℝ≥0) (p : C(ℝ≥0,E)) := read (p s)
  obtain ⟨l,u,hx,hseg,C,hC,hComp⟩ :=
    exists_oneWallDoob_uniform_chart_terminalMeasure_le_gaussianDyson R D Cb hb hρ hNoise K hK0 hRef hc
      hdual hx₀ h rate hh hW hMeas hPos hEig
  let V := interiorStrictChamber (Ioo l u) n
  have hV : IsOpen V := isOpen_interiorStrictChamber isOpen_Ioo n
  let e : J → Fin n → ℝ := Subtype.val
  let f (y : J) : Fin n → ℝ := (lampertiChamber R hc y).val
  let g := Function.extend e f (fun _ => 0)
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen n).measurableSet
  have hf : Measurable f := (measurableEmbedding_lampertiCoordinates_subtype R hc).measurable
  have hg : Measurable g := he.measurable_extend hf measurable_const
  have hG (y : J) : g y.val = f y := he.injective.extend_apply _ _ _
  refine ⟨l,u,hx,hseg,C,g,hC,hg,hG,?_,?_⟩
  · intro y hy T hT hTC
    let paths := constructedOneWallUpperFamilies (W := W) (n := N) R D Cb hb hρ hNoise
    let z (i : Fin (N+1)) : ↑(insert wall I : Set ℝ) := ⟨y.val i,mem_insert_of_mem _ (y.property.2 i)⟩
    let A := oneWallUpperVectorPath paths z
    let τ := oneWallUpperJointClock paths z
    let H (z : J) := ENNReal.ofReal (evaluationDeterminant h z.val)
    let Q := nnrealKilledRandomInitialDoobMeasure (constructedBrownianDriverMeasure (Fin (N+1))) y A τ H
      (fellerDoobEigenvalue rate) T
    let Z (s : ℝ≥0) (ω : ConstructedBrownianDriverSpace (Fin (N+1))) := liveCarrierPath y A (min s T : ℝ≥0) ω
    let raw (s : ℝ≥0) (ω : ConstructedBrownianDriverSpace (Fin (N+1))) := A (min s T) ω
    obtain ⟨M,hZ,hQ,hInit,hK,hMark,hRm,hReq,hCont,hBound⟩ := hComp y hy T hT hTC
    let : IsProbabilityMeasure Q := hQ
    have hMU (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) : M.kernel s t = U.kernel s t := by
      rw [hK,hKernel,min_eq_left ht,min_eq_left (hst.trans ht)]
    have hTransfer := map_restrict_rawSurvival_eq_of_common_markovFDD_through
      Q (κ y) T Z hZ (Y y) (hY y) Subtype.val measurable_subtype_coe read raw hRm
      (fun t => (hReq t).symm) hCont (hRead y) y hInit hMark (hFDD y) hMU hV g hg
    change (((κ y).restrict (openPathSurvival V X T)).map (g ∘ X T)) ≤ _
    rw [← hTransfer]
    have hrawMeas : NullMeasurableSet (openPathSurvival V raw T) Q := by
      obtain ⟨F,hF,hFEq⟩ := exists_measurable_lowerContinuousPath Q raw hRm hCont
      have hEv := measurableSet_openPathSurvival hV (fun t ω => F ω t) T
        (fun t _ => (ContinuousMap.measurable_eval t).comp hF) (fun ω => (F ω).continuous)
      exact (hEv.nullMeasurableSet.congr (hFEq.mono fun ω hω => by
        apply propext
        constructor <;> intro hw t ht <;> simpa only [hω t] using hw t ht))
    have he : (g ∘ raw T) =ᵐ[Q.restrict (openPathSurvival V raw T)]
        (lampertiCoordinates a c ∘ raw T) := by
      filter_upwards [ae_restrict_mem₀ hrawMeas] with ω hω
      have hv := hω T le_rfl
      exact hG ⟨raw T ω,hv.1,fun i => hseg (Ioo_subset_Icc_self (hv.2 i))⟩
    rw [Measure.map_congr he]
    exact hBound
  · intro δ hδ
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx)
    obtain ⟨r,hr,T,hT,hExit⟩ :=
      oneWallDoob_restartKernel_uniform_exit_of_prefix
        (constructedOneWallUpperFamilies (W := W) (n := N) R D Cb hb hρ hNoise) K x₀ h rate
        (fun ε hε q hq => exists_oneWallDoob_uniform_short_raw_prefix_survival_of_reference
          R D Cb hb hρ hNoise K hK0 hRef hdual hx₀ h rate hh hW hMeas hPos hEig hε hq)
        κ read Y hY hRead U hKernel hFDD ε hε δ hδ
    refine ⟨r,hr,T,hT,?_⟩
    intro y hy
    refine (measure_mono_ae ?_).trans (hExit y hy)
    filter_upwards [hLive y] with p hp hBad
    change p ∈ elapsedExit read (fun _ => x₀) ε T
    by_contra hNotExit
    apply hBad
    intro t ht
    have hNear : dist (read (p t)) (fun _ => x₀) < ε := by
      by_contra! hBadDist
      exact hNotExit ⟨t,ht,hBadDist⟩
    refine ⟨hp t,fun i => hBall ?_⟩
    exact (dist_pi_lt_iff hε).mp hNear i

end InterlacingDiffusions.Stochastic.ScalarStartLaw
