module

public import InterlacingDiffusions.Stochastic.CanonicalStoppedPayoffHorizon

/-! Transfer a stopped physical middle-push estimate from the original
basis to the exact canonical joint row, including its stopped occupation. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon PositiveTimePathLaw

set_option maxHeartbeats 1500000 in
/-- The two readouts depend only on the same horizon segment. The
constant and scaled occupation from the original bound therefore carry
to the canonical row without a change of the stopped chart. -/
theorem lintegral_canonicalChartMiddlePush_le_of_horizonLaw
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (ν : Measure C(ℝ≥0, ReflectedPathValues ι κ)) (Q : Measure Ω)
    (M : ℕ) (F : Ω → Segment (ReflectedPathValues ι κ) M) (hF : Measurable F)
    (hLaw : ν.map (restrict M) = Q.map F)
    (T : ℝ≥0) (hTM : T ≤ M)
    (sensor : C((ι → ℝ) × (κ → ℝ),ℝ))
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ))
    (pL pU : ℝ≥0 → Ω → ι → ℝ) (B : ι → ℝ≥0 → Ω → ℝ)
    (hRead : ∀ᵐ ω ∂Q, ∀ t : Iic (M : ℝ≥0), F ω t = reflectedPathValues Z pL pU B t ω)
    (lower : Bool) (i : ι) (hZero : ∀ᵐ ω ∂Q, pL 0 ω i = 0 ∧ pU 0 ω i = 0)
    (cost : ((ι → ℝ) × (κ → ℝ)) → ℝ≥0∞) (hCost : Measurable cost)
    (C₀ a₀ : ℝ≥0∞)
    (hOriginal :
      let p (ω : Ω) := canonicalReflectedPositions (extendByConstant (M : ℝ≥0) (F ω))
      let s (ω : Ω) := continuousChartExit sensor T (p ω)
      (∫⁻ ω, ENNReal.ofReal (if lower then pL (s ω) ω i-pL 0 ω i
        else pU (s ω) ω i-pU 0 ω i) ∂Q) ≤ C₀ + a₀ *
          ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) (s ω : ℝ), cost (p ω t.toNNReal)) ∂Q) :
    (∫⁻ p, coincidenceStoppedPushPayoff sensor T lower i (canonicalReflectedPositionPushPaths p) ∂ν) ≤
      C₀ + ∫⁻ p, coincidenceStoppedOccupationPayoff sensor T (fun z => a₀ * cost z)
        (canonicalReflectedPositionPushPaths p) ∂ν := by
  let E (ω : Ω) := extendByConstant (M : ℝ≥0) (F ω)
  let p (ω : Ω) := canonicalReflectedPositions (E ω)
  let s (ω : Ω) := continuousChartExit sensor T (p ω)
  let push (q : C(ℝ≥0,ReflectedPathValues ι κ)) :=
    coincidenceStoppedPushPayoff sensor T lower i (canonicalReflectedPositionPushPaths q)
  let occ (q : C(ℝ≥0,ReflectedPathValues ι κ)) :=
    coincidenceStoppedOccupationPayoff sensor T cost (canonicalReflectedPositionPushPaths q)
  let occScale (q : C(ℝ≥0,ReflectedPathValues ι κ)) :=
    coincidenceStoppedOccupationPayoff sensor T (fun z => a₀ * cost z) (canonicalReflectedPositionPushPaths q)
  have hPushM : Measurable push :=
    (measurable_coincidenceStoppedPushPayoff sensor T lower i).comp
      measurable_canonicalReflectedPositionPushPaths
  have hOccM : Measurable occ :=
    (measurable_coincidenceStoppedOccupationPayoff sensor T cost hCost).comp
      measurable_canonicalReflectedPositionPushPaths
  have hOccScaleM : Measurable occScale :=
    (measurable_coincidenceStoppedOccupationPayoff sensor T _ (measurable_const.mul hCost)).comp
      measurable_canonicalReflectedPositionPushPaths
  have hPush := lintegral_pathPayoff_eq_of_horizonLaw ν Q M F hF hLaw T hTM push hPushM
    (fun _ _ he => coincidenceStoppedPushPayoff_canonical_eq_of_prefix sensor T lower i he)
  have hOcc := lintegral_pathPayoff_eq_of_horizonLaw ν Q M F hF hLaw T hTM occScale hOccScaleM
    (fun _ _ he => coincidenceStoppedOccupationPayoff_canonical_eq_of_prefix sensor T _ he)
  have hPushRead : (fun ω => push (E ω)) =ᵐ[Q] fun ω =>
      ENNReal.ofReal (if lower then pL (s ω) ω i-pL 0 ω i else pU (s ω) ω i-pU 0 ω i) := by
    filter_upwards [hRead,hZero] with ω hw hZ
    have ht : s ω ≤ M := (continuousChartExit_le sensor T (p ω)).trans hTM
    have he : E ω (s ω) = reflectedPathValues Z pL pU B (s ω) ω :=
      (extendByConstant_apply_of_le _ ht).trans (hw ⟨s ω,ht⟩)
    change ENNReal.ofReal (physicalPushValue lower i (E ω (s ω))) = _
    rw [he]
    cases lower <;> simp [physicalPushValue,physicalPushCoordinate,reflectedPathValues,hZ.1,hZ.2]
  have hScale (ω : Ω) : occScale (E ω) = a₀ * occ (E ω) := by
    change (∫⁻ t in Ioo (0 : ℝ) (s ω : ℝ), a₀ * cost (p ω t.toNNReal)) =
      a₀ * ∫⁻ t in Ioo (0 : ℝ) (s ω : ℝ), cost (p ω t.toNNReal)
    exact lintegral_const_mul _ (hCost.comp ((p ω).continuous.measurable.comp
      continuous_real_toNNReal.measurable))
  have hEm : Measurable E := (measurable_extendByConstant _).comp hF
  have hEOcc : Measurable (fun ω => occ (E ω)) := hOccM.comp hEm
  change (∫⁻ q, push q ∂ν) ≤ C₀ + ∫⁻ q, occScale q ∂ν
  rw [hPush,hOcc,lintegral_congr_ae hPushRead]
  change _ ≤ C₀ + ∫⁻ ω, occScale (E ω) ∂Q
  rw [lintegral_congr hScale,lintegral_const_mul _ hEOcc]
  exact hOriginal

end InterlacingDiffusions.Stochastic
