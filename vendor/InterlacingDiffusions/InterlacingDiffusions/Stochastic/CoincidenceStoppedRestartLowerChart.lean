module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartClock
public import InterlacingDiffusions.Analysis.ScalarLampertiLipschitz
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import Mathlib.MeasureTheory.Integral.Prod

/-! The common upper-and-lower clock is dominated by the lower-only
chart survivor used in the reciprocal-gap and logarithmic drift bounds.
Physical reciprocal gaps also bound the Lamperti reciprocal gaps. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

open PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- The literal physical position record of a punctured canonical path. -/
def positiveTimeReflectedPositions {ι κ : Type*}
    (p : C(PositiveTime,ReflectedPathValues ι κ)) : C(PositiveTime,(ι → ℝ) × (κ → ℝ)) :=
  canonicalReflectedPair.comp p

@[fun_prop] theorem measurable_positiveTimeReflectedPositions
    {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Measurable (positiveTimeReflectedPositions (ι := ι) (κ := κ)) :=
  (canonicalReflectedPair.continuous_postcomp (X := PositiveTime)).measurable

/-- Recover on the anchored full record the same continuous position
paths whose puncture law has already been identified. The coincident
value is assigned at zero even on null representatives. -/
theorem exists_measurable_attach_positiveTimeReflectedPositions
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Measure C(PositiveTime,ReflectedPathValues ι κ))
    (Q : Measure C(ℝ≥0,(ι → ℝ) × (κ → ℝ))) (x : (ι → ℝ) × (κ → ℝ))
    (hLaw : N.map positiveTimeReflectedPositions = Q.map puncture)
    (hInit : ∀ᵐ p ∂Q, p 0 = x) :
    ∃ F : C(PositiveTime,ReflectedPathValues ι κ) → C(ℝ≥0,(ι → ℝ) × (κ → ℝ)),
      Measurable F ∧ (∀ p, F p 0 = x) ∧
      ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1 := by
  let E := (ι → ℝ) × (κ → ℝ)
  have hDense : DenseRange ((↑) : PositiveTime → ℝ≥0) := by
    rw [denseRange_iff_closure_range,Subtype.range_coe,closure_Ioi]
    ext t
    simp only [mem_Ici,mem_univ,iff_true]
    exact bot_le
  have hInj : Injective (puncture (E := E)) := by
    intro p q he
    apply ContinuousMap.ext
    exact funext_iff.mp (hDense.equalizer p.continuous q.continuous
      (funext fun t => congrArg (fun f : C(PositiveTime,E) => f t) he))
  have hEmb := (measurable_puncture (E := E)).measurableEmbedding hInj
  have hLim : ∀ᵐ p ∂Q, Tendsto (puncture p) zeroGerm (𝓝 x) := by
    filter_upwards [hInit] with p hp
    rw [← hp]
    exact (p.continuous.continuousAt (x := 0)).tendsto.comp tendsto_comap
  obtain ⟨F,hFm,hF0,hF⟩ := exists_measurable_attach_zero (Q.map puncture) (fun _ => x)
    measurable_const (hEmb.ae_map_iff.2 hLim)
  refine ⟨F ∘ positiveTimeReflectedPositions,hFm.comp measurable_positiveTimeReflectedPositions,
    fun p => hF0 _,?_⟩
  rw [← hLaw] at hF
  filter_upwards [ae_of_ae_map measurable_positiveTimeReflectedPositions.aemeasurable hF] with p hp t
  exact congrArg (fun f : C(PositiveTime,E) => f t) hp

/-- Joint time-position integrability transfers to the genuine punctured
position-and-push law through its literal position projection. -/
theorem integrable_timeCost_comp_positiveTimeReflectedPositions
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Measure C(PositiveTime,ReflectedPathValues ι κ)) [SFinite N]
    (B : Measure ℝ) (P : Measure C(PositiveTime,(ι → ℝ) × (κ → ℝ)))
    (hProject : N.map positiveTimeReflectedPositions = P)
    (cost : ℝ × C(PositiveTime,(ι → ℝ) × (κ → ℝ)) → ℝ)
    (hCost : Integrable cost (B.prod P)) :
    Integrable (fun q => cost (q.1,positiveTimeReflectedPositions q.2)) (B.prod N) := by
  let read := Prod.map (id : ℝ → ℝ) (positiveTimeReflectedPositions (ι := ι) (κ := κ))
  have hRead : Measurable read := measurable_id.prodMap measurable_positiveTimeReflectedPositions
  have hLaw : (B.prod N).map read = B.prod P := by
    rw [← Measure.map_prod_map B N measurable_id measurable_positiveTimeReflectedPositions,
      Measure.map_id,hProject]
  rw [← hLaw] at hCost
  exact (integrable_map_measure hCost.aestronglyMeasurable hRead.aemeasurable).mp hCost

/-- While the common chart of all coordinates survives, the lower row
survives in its strict chamber. The weak coincident state at zero is
excluded from this lower event. -/
theorem puncturedLowerChartSurvival_of_jointIntervalChartExit
    {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    {l u : ℝ} {T : ℝ≥0} (p : C(ℝ≥0,(ι → ℝ) × (Fin n → ℝ)))
    (hStrict : ∀ t > (0 : ℝ≥0), StrictMono (p t).2)
    (s : PositiveTime) (hs : s.val < continuousChartExit (jointIntervalChartSensor l u) T p) :
    puncture p ∈ puncturedChartSurvival ⟨Prod.snd,continuous_snd⟩
      (interiorStrictChamber (Ioo l u) n) s := by
  have hT := hs.trans_le (continuousChartExit_le (jointIntervalChartSensor l u) T p)
  have hPrefix := (continuousChartExit_survives_iff (jointIntervalChartSensor l u) hT p).mp hs
  intro t ht
  exact ⟨hStrict t.val t.property,((jointIntervalChartSensor_pos_iff l u (p t.val)).mp
    (hPrefix t.val ht)).2⟩

/-- The positive Lamperti slope has a uniform lower bound on an actual
compact interior chart. Consequently a Lamperti reciprocal gap is
bounded by its physical reciprocal gap times a fixed constant. -/
theorem exists_lampertiInverseGap_le_mul_physicalInverseGap
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) {c l u : ℝ}
    (hc : c ∈ I) (hlu : l ≤ u) (hI : Icc l u ⊆ I) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x < y →
      (scalarLampertiPrimitive a c y - scalarLampertiPrimitive a c x)⁻¹ ≤ K * (y-x)⁻¹ := by
  let φ := scalarLampertiPrimitive a c
  let w := scalarLampertiSlope a
  have hPos (q : ℝ) (hq : q ∈ I) : 0 < w q :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive q hq)))
  obtain ⟨z,hz,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlu)
    (R.lampertiSlope_contDiffOn.continuousOn.mono hI)
  have hzPos := hPos z (hI hz)
  refine ⟨(w z)⁻¹,inv_pos.mpr hzPos,?_⟩
  intro x hx y hy hxy
  have hSub : Icc x y ⊆ Icc l u := Icc_subset_Icc hx.1 hy.2
  obtain ⟨q,hq,hDer⟩ := exists_hasDerivAt_eq_slope φ w hxy
    ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono (hSub.trans hI))
    (fun r hr => R.hasDerivAt_lampertiPrimitive hc (hI (hSub (Ioo_subset_Icc_self hr))))
  have hGap : 0 < y-x := sub_pos.mpr hxy
  have hLower : w z * (y-x) ≤ φ y - φ x :=
    (mul_le_mul_of_nonneg_right ((isMinOn_iff.mp hMin) q (hSub (Ioo_subset_Icc_self hq))) hGap.le).trans_eq
      ((eq_div_iff hGap.ne').mp hDer)
  have hInv : (φ y - φ x)⁻¹ ≤ (w z * (y-x))⁻¹ :=
    (inv_le_inv₀ ((mul_pos hzPos hGap).trans_le hLower) (mul_pos hzPos hGap)).2 hLower
  simpa only [mul_inv] using hInv

end InterlacingDiffusions.Stochastic
