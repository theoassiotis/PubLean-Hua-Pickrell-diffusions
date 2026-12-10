module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonRawObservation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobUniformLocalization

/-! Transfer the actual one-wall upper prefix bound to a continuous
coupling restart with the same fixed-time strict upper observations. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw OneWallLifetimeKernelFamily

attribute [local instance] constructedBrownianDriverMeasure_probability

variable {a b : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {n : ℕ}

local notation "Ids" => Fin (n+1)
local notation "Ωdrv" => ConstructedBrownianDriverSpace Ids
local notation "Pdrv" => constructedBrownianDriverMeasure Ids
local notation "Fdrv" => constructedBrownianDriverFiltration Ids
local notation "Cdrv" => constructedBrownianDrivers_contract Ids
local notation "Xi" => interiorStrictChamber I (n+1)

/-- A continuous restart path kernel inherits uniform small-time
localization from the raw one-wall reference. -/
theorem oneWallDoob_restartKernel_uniform_exit_of_prefix
    (V : ∀ i : Ids, OneWallLifetimeKernelFamily a b W
      (Cdrv.1 i) Fdrv (Cdrv.2.1 i) (Cdrv.2.2.1 i))
    (K : ℝ≥0 → Kernel Xi Xi) [∀ t, IsSFiniteKernel (K t)]
    (x₀ : ℝ) (g : Ids → ℝ → ℝ) (rate : ℝ)
    (hPrefix : ∀ ε > 0, ∀ q : ℝ≥0∞, q < 1 → OneWallUniformShortDoobPrefix V K x₀ g rate ε q)
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel Xi C(ℝ≥0,E)) [IsMarkovKernel κ]
    (read : C(E,Ids → ℝ))
    (Zpath : Xi → ℝ≥0 → C(ℝ≥0,E) → Xi)
    (hZpath : ∀ x t, StronglyMeasurable (Zpath x t))
    (hRead : ∀ x t, (fun p => (Zpath x t p).val) =ᵐ[κ x] fun p => read (p t))
    (U : MarkovTransitionFamily Xi)
    (hKernel : ∀ s t, U.kernel s t = hTransform (K (t-s))
      (fellerDoobEigenvalue rate (t-s)) (fun z => ENNReal.ofReal (evaluationDeterminant g z.val)))
    (hFDD : ∀ x, HasMarkovFiniteDimensionalLaws (κ x) (Zpath x) (Measure.dirac x) U) :
    ∀ (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∃ T : ℝ≥0, 0 < T ∧
      ∀ x : Xi, dist x.val (fun _ => x₀) < r → κ x (elapsedExit read (fun _ => x₀) ε T) ≤ δ := by
  intro ε hε δ hδ
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  let q := 1-δ'
  have hq : q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ'.ne'
  have hl := hPrefix ε hε q hq
  unfold OneWallUniformShortDoobPrefix at hl
  obtain ⟨r,hr,T,hT,hLocal⟩ := hl
  refine ⟨r,hr,T,hT,?_⟩
  intro x hx
  obtain ⟨M,hZ,hQ,hInit,hM,hMark,hRm,hReq,hCont,hSurv⟩ :=
    hLocal x ((dist_pi_lt_iff hr).mp hx) T hT le_rfl
  let z (i : Ids) : ↑(insert wall I : Set ℝ) := ⟨x.val i,mem_insert_of_mem _ (x.property.2 i)⟩
  let A := oneWallUpperVectorPath V z
  let τ := oneWallUpperJointClock V z
  let H (y : Xi) := ENNReal.ofReal (evaluationDeterminant g y.val)
  let Q := nnrealKilledRandomInitialDoobMeasure Pdrv x A τ H (fellerDoobEigenvalue rate) T
  let Z (s : ℝ≥0) (ω : Ωdrv) := liveCarrierPath x A (min s T : ℝ≥0) ω
  let raw (s : ℝ≥0) (ω : Ωdrv) := A (min s T) ω
  let : IsProbabilityMeasure Q := hQ
  have hML (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) : M.kernel s t = U.kernel s t := by
    rw [hM,hKernel]
    let transition (d : ℝ≥0) := hTransform (K d) (fellerDoobEigenvalue rate d) H
    exact congrArg transition (by rw [min_eq_left ht,min_eq_left (hst.trans ht)])
  have hTransfer := elapsedExit_measure_eq_of_common_markovFDD_raw_through
    Q (κ x) T Z hZ (Zpath x) (hZpath x) Subtype.val measurable_subtype_coe read raw hRm hReq
    (hCont.mono fun _ hw => hw.1) (hRead x) x hInit hMark (hFDD x) hML (fun _ => x₀) ε
  rw [hTransfer]
  calc
    _ ≤ 1-q := tsub_le_tsub_left hSurv.le 1
    _ = δ' := ENNReal.sub_sub_cancel ENNReal.one_ne_top (min_le_right _ _)
    _ ≤ δ := min_le_left _ _

end InterlacingDiffusions.Stochastic.ScalarStartLaw
