module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartEstimate
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizon

/-! Restrict any bounded-horizon path payoff to the identical original
finite-horizon law before applying an estimate on that original basis. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- A capped exit depends only on the continuous positions through the cap. -/
theorem continuousChartExit_congr_of_prefix {E : Type*} [MetricSpace E]
    (sensor : C(E,ℝ)) (T : ℝ≥0) {p q : C(ℝ≥0,E)} (he : EqOn p q (Iic T)) :
    continuousChartExit sensor T p = continuousChartExit sensor T q := by
  unfold continuousChartExit boundedClosedExitTime
  congr 1
  ext t
  simp only [mem_union,mem_singleton_iff,mem_ofPred_eq]
  by_cases ht : t ≤ T
  · simp [ht,he ht]
  · simp [ht]

namespace ContinuousPathHorizon

/-- A measurable payoff determined by the path through T is evaluated on
the original finite-horizon law, extended constantly after that horizon. -/
theorem lintegral_pathPayoff_eq_of_horizonLaw
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure C(ℝ≥0,E)) (Q : Measure Ω) (M : ℕ)
    (F : Ω → Segment E M) (hF : Measurable F) (hLaw : ν.map (restrict M) = Q.map F)
    (T : ℝ≥0) (hTM : T ≤ M)
    (payoff : C(ℝ≥0,E) → ℝ≥0∞) (hPay : Measurable payoff)
    (hAgree : ∀ p q : C(ℝ≥0,E), EqOn p q (Iic T) → payoff p = payoff q) :
    (∫⁻ p, payoff p ∂ν) = ∫⁻ ω, payoff (extendByConstant (M : ℝ≥0) (F ω)) ∂Q := by
  let E₀ := extendByConstant (H := E) (M : ℝ≥0)
  have hClip (p : C(ℝ≥0,E)) : payoff (E₀ (restrict M p)) = payoff p := by
    apply hAgree
    intro t ht
    exact (extendByConstant_apply_of_le _ (ht.trans hTM)).trans rfl
  have hPaySeg : Measurable (payoff ∘ E₀) := hPay.comp (measurable_extendByConstant _)
  calc
    _ = ∫⁻ p, (payoff ∘ E₀ ∘ restrict M) p ∂ν := lintegral_congr (fun p => (hClip p).symm)
    _ = ∫⁻ p, (payoff ∘ E₀) p ∂ν.map (restrict M) := (lintegral_map hPaySeg (measurable_restrict M)).symm
    _ = _ := by rw [hLaw,lintegral_map hPaySeg hF]; rfl

end ContinuousPathHorizon

namespace PositiveTimePathLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)

theorem coincidenceStoppedPushPayoff_canonical_eq_of_prefix
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (lower : Bool) (i : ι)
    {p q : C(ℝ≥0,V)} (he : EqOn p q (Iic T)) :
    coincidenceStoppedPushPayoff sensor T lower i (canonicalReflectedPositionPushPaths p) =
      coincidenceStoppedPushPayoff sensor T lower i (canonicalReflectedPositionPushPaths q) := by
  have hPos : EqOn (canonicalReflectedPositions p) (canonicalReflectedPositions q) (Iic T) :=
    fun _ ht => congrArg Prod.fst (he ht)
  let t := continuousChartExit sensor T (canonicalReflectedPositions q)
  have ht : t ≤ T := continuousChartExit_le sensor T _
  change ENNReal.ofReal (physicalPushValue lower i
    (p (continuousChartExit sensor T (canonicalReflectedPositions p)))) =
      ENNReal.ofReal (physicalPushValue lower i (q t))
  rw [continuousChartExit_congr_of_prefix sensor T hPos]
  exact congrArg (fun v : V => ENNReal.ofReal (physicalPushValue lower i v)) (he ht)

theorem coincidenceStoppedOccupationPayoff_canonical_eq_of_prefix
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (cost : Pair → ℝ≥0∞)
    {p q : C(ℝ≥0,V)} (he : EqOn p q (Iic T)) :
    coincidenceStoppedOccupationPayoff sensor T cost (canonicalReflectedPositionPushPaths p) =
      coincidenceStoppedOccupationPayoff sensor T cost (canonicalReflectedPositionPushPaths q) := by
  have hPos : EqOn (canonicalReflectedPositions p) (canonicalReflectedPositions q) (Iic T) :=
    fun _ ht => congrArg Prod.fst (he ht)
  let t := continuousChartExit sensor T (canonicalReflectedPositions q)
  have ht : t ≤ T := continuousChartExit_le sensor T _
  change (∫⁻ r in Ioo (0 : ℝ) (continuousChartExit sensor T (canonicalReflectedPositions p) : ℝ),
      cost ((p r.toNNReal).1)) = ∫⁻ r in Ioo (0 : ℝ) (t : ℝ), cost ((q r.toNNReal).1)
  rw [continuousChartExit_congr_of_prefix sensor T hPos]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact congrArg (fun v : V => cost v.1) (he ((Real.toNNReal_le_iff_le_coe.mpr hr.2.le).trans ht))

end PositiveTimePathLaw
end InterlacingDiffusions.Stochastic
