module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobChartUpperComparison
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

/-- On a single chart around the common initial point, the restriction of
each genuine strict restart is bounded by the Gaussian Dyson terminal
transition. The same chart has a uniformly small initial exit probability. -/
theorem lifetimeDoob_restartKernel_uniform_chart_upper
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {hBa₀ : StronglyAdapted ℱ₀ B₀}
    {hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
    (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I)
    (hdual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    {N : ℕ} {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x₀)
    (hW : derivativeDeterminant h x₀ ≠ 0)
    (hMeas : Measurable (fun y : interiorStrictChamber I (N+1) => evaluationDeterminant h y.val))
    (hPos : ∀ y : interiorStrictChamber I (N+1), 0 < evaluationDeterminant h y.val)
    (hEig : ∀ (t : ℝ≥0) (y : interiorStrictChamber I (N+1)),
      ∫⁻ z, ENNReal.ofReal (evaluationDeterminant h z.val) ∂actualFellerKMKernel F₀ R hNull₀ hc hk t y =
        fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h y.val))
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel (interiorStrictChamber I (N+1)) C(ℝ≥0,E)) [IsMarkovKernel κ]
    (read : C(E,Fin (N+1) → ℝ))
    (Y : interiorStrictChamber I (N+1) → ℝ≥0 → C(ℝ≥0,E) → interiorStrictChamber I (N+1))
    (hY : ∀ x t, StronglyMeasurable (Y x t))
    (hRead : ∀ x t, (fun p => (Y x t p).val) =ᵐ[κ x] fun p => read (p t))
    (hLive : ∀ x, ∀ᵐ p ∂κ x, ∀ t, read (p t) ∈ interiorStrictChamber I (N+1))
    (U : MarkovTransitionFamily (interiorStrictChamber I (N+1)))
    (hKernel : ∀ s t, U.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk (t-s)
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
    exists_lifetimeDoob_uniform_chart_terminalMeasure_le_gaussianDyson F₀ R hNull₀ hc hk
      hb hdual hx₀ h rate hh hW hMeas hPos hEig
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
    obtain ⟨Q,Z,M,hQ,hZ,hF,hK,hCont,hBound⟩ := hComp y hy T hT hTC
    let : IsProbabilityMeasure Q := hQ
    have hZM (t : ℝ≥0) : StronglyMeasurable (Z t) := (hZ t).stronglyMeasurable
    have hNatur := hasNaturalMarkovProperty_of_markovFDD Q (Measure.dirac y) M Z hZM hF
    have hMU (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) : M.kernel s t = U.kernel s t := by
      rw [hK,hKernel,min_eq_left ht,min_eq_left (hst.trans ht)]
    have hTransfer := map_restrict_openPathSurvival_eq_of_common_markovFDD_through
      Q (κ y) T Z hZM (Y y) (hY y) Subtype.val measurable_subtype_coe read
      hCont (hRead y) y hF.initial hNatur (hFDD y) hMU hV g hg
    change (((κ y).restrict (openPathSurvival V X T)).map (g ∘ X T)) ≤ _
    rw [← hTransfer]
    convert hBound using 2
    funext ω
    exact hG (Z T ω)
  · intro δ hδ
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx)
    obtain ⟨r,hr,T,hT,hExit⟩ :=
      lifetimeDoob_restartKernel_uniform_exit F₀ R hNull₀ hc hk hb hdual hx₀
        h rate hh hW hMeas hPos hEig κ read Y hY hRead U hKernel hFDD ε hε δ hδ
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
    refine ⟨(hp t).1,fun i => hBall ?_⟩
    exact (dist_pi_lt_iff hε).mp hNear i

end InterlacingDiffusions.Stochastic.ScalarStartLaw
