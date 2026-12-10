module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobUniformLocalization
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonOpenEvent

/-! The original-coefficient localization bound for any continuous
restart kernel with the actual upper Doob observations. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon PositiveTimePathLaw

/-- Exact agreement of the upper Markov observations transfers the
strict source prefix bound to the actual restart path kernel. -/
theorem lifetimeDoob_restartKernel_uniform_exit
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
    (U : MarkovTransitionFamily (interiorStrictChamber I (N+1)))
    (hKernel : ∀ s t, U.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk (t-s)
      (fellerDoobEigenvalue rate (t-s)) (fun z => ENNReal.ofReal (evaluationDeterminant h z.val)))
    (hFDD : ∀ x, HasMarkovFiniteDimensionalLaws (κ x) (Y x) (Measure.dirac x) U) :
    ∀ (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∃ T : ℝ≥0, 0 < T ∧
      ∀ x : interiorStrictChamber I (N+1), dist x.val (fun _ => x₀) < r →
        κ x (elapsedExit read (fun _ => x₀) ε T) ≤ δ := by
  intro ε hε δ hδ
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  let q := 1-δ'
  have hq : q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ'.ne'
  obtain ⟨r,hr,T,hT,hLocal⟩ := exists_lifetimeDoob_uniform_short_prefix_survival F₀ R hNull₀ hc hk
    hb hdual hx₀ h rate hh hW hMeas hPos hEig hε hq
  refine ⟨r,hr,T,hT,?_⟩
  intro x hx
  obtain ⟨Q,Z,M,hZ,hQ,hInit,hM,hNatur,hCont,hSurv⟩ :=
    hLocal x ((dist_pi_lt_iff hr).mp hx) T hT le_rfl
  let : IsProbabilityMeasure Q := hQ
  have hML (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) : M.kernel s t = U.kernel s t := by
    rw [hM, hKernel, min_eq_left ht, min_eq_left (hst.trans ht)]
  have hTransfer := openPathSurvival_measure_eq_of_common_markovFDD_through
    Q (κ x) T Z hZ (Y x) (hY x) Subtype.val measurable_subtype_coe read hCont (hRead x)
    x hInit hNatur (hFDD x) hML
  let V := Metric.ball (fun _ : Fin (N+1) => x₀) ε
  let A := openPathSurvival V (fun t (p : C(ℝ≥0,E)) => read (p t)) T
  have hA : MeasurableSet A := measurableSet_openPathSurvival Metric.isOpen_ball _ T
    (fun t _ => read.continuous.measurable.comp (ContinuousMap.measurable_eval t))
    (fun p => read.continuous.comp p.continuous)
  have hExit : elapsedExit read (fun _ => x₀) ε T = Aᶜ := by
    ext p
    simp only [elapsedExit, A, V, openPathSurvival, mem_ofPred_eq, mem_compl_iff, Metric.mem_ball]
    push Not
    rfl
  rw [hExit, measure_compl hA (measure_ne_top _ _), measure_univ,
    ← (hTransfer.1 V Metric.isOpen_ball).1]
  calc
    _ ≤ 1-q := tsub_le_tsub_left hSurv.le 1
    _ = δ' := ENNReal.sub_sub_cancel ENNReal.one_ne_top (min_le_right _ _)
    _ ≤ δ := min_le_left _ _

end InterlacingDiffusions.Stochastic.ScalarStartLaw
