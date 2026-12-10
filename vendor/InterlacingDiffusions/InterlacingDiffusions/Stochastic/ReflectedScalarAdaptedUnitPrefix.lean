module

public import InterlacingDiffusions.Stochastic.ReflectedScalarUnitEquation
public import InterlacingDiffusions.Stochastic.AdaptedWeightedStieltjesRegulator
public import InterlacingDiffusions.Stochastic.CompleteFiltrationContinuousVersion
public import InterlacingDiffusions.Analysis.DiffusionCoefficientApproximation

/-! Adapted unit-noise coordinates and the actual individual transformed
regulators on a physical compact prefix. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 m}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {ρ : Ω → ℝ≥0} {lower upper : Ω → C(ℝ≥0,ℝ)}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b lower upper ρ)
  (c : ℝ)

/-- Unit-noise data on the actual scalar compact equation. The changed
coordinate retains the Brownian driver, and each transformed regulator
is the physical Stieltjes measure weighted by the coordinate derivative. -/
structure ScalarLampertiPrefixData where
  path : ℝ≥0 → Ω → ℝ
  drift : ℝ≥0 → Ω → ℝ
  lowerPush : Ω → StieltjesFunction ℝ≥0
  upperPush : Ω → StieltjesFunction ℝ≥0
  path_adapted : StronglyAdapted ℱ path
  path_continuous : ∀ ω, Continuous (fun t => path t ω)
  drift_adapted : StronglyAdapted ℱ drift
  drift_continuous : ∀ ω, Continuous (fun t => drift t ω)
  lower_adapted : StronglyAdapted ℱ (fun t ω => lowerPush ω t)
  upper_adapted : StronglyAdapted ℱ (fun t ω => upperPush ω t)
  lower_continuous : ∀ ω, Continuous (lowerPush ω)
  upper_continuous : ∀ ω, Continuous (upperPush ω)
  lower_zero : ∀ ω, lowerPush ω 0 = 0
  upper_zero : ∀ ω, upperPush ω 0 = 0
  physical_path : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, path t ω = scalarLampertiPrimitive a c (S.path t ω)
  physical_drift : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
    drift t ω = scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) (S.path t ω)
  physical_push : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
    lowerPush ω t =
      stieltjesPrimitive (S.lowerPush ω) (fun r => scalarLampertiSlope a (S.path r ω)) t ∧
    upperPush ω t =
      stieltjesPrimitive (S.upperPush ω) (fun r => scalarLampertiSlope a (S.path r ω)) t
  lower_ac : ∀ᵐ ω ∂P, (lowerPush ω).measure ≪ (S.lowerPush ω).measure
  upper_ac : ∀ᵐ ω ∂P, (upperPush ω).measure ≪ (S.upperPush ω).measure
  equation : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
    path t ω-path 0 ω-(∫ r in Ioc (0 : ℝ) (t : ℝ), drift r.toNNReal ω)-
      (lowerPush ω t-upperPush ω t)=B t ω-B 0 ω

variable {c}

/-- Supply the original-filtration continuous and adapted unit-noise
data required by compact weighted contact Itô. -/
theorem ReflectedPrefixEquation.exists_scalarLampertiPrefixData
    {I : Set ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hlu : l ≤ u) (hSeg : Icc l u ⊆ I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hRange : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, S.path t ω ∈ Icc l u)
    (hL : StronglyAdapted ℱ (fun t ω => S.lowerPush ω t))
    (hU : StronglyAdapted ℱ (fun t ω => S.upperPush ω t)) :
    Nonempty (ScalarLampertiPrefixData S c) := by
  let φ := scalarLampertiPrimitive a c
  let β := scalarDiffusionGenerator a b φ
  let φe := Analysis.retractCoefficient φ l u hlu
  let βe := Analysis.retractCoefficient β l u hlu
  let se := Analysis.retractCoefficient (scalarLampertiSlope a) l u hlu
  have hφe : Continuous φe := (Analysis.retractCoefficient_uniformContinuous hlu
    ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hSeg)).continuous
  have hβe : Continuous βe := (Analysis.retractCoefficient_uniformContinuous hlu
    ((R.lamperti_generator_continuousOn hc).mono hSeg)).continuous
  have hse : Continuous se := (Analysis.retractCoefficient_uniformContinuous hlu
    (R.lampertiSlope_contDiffOn.continuousOn.mono hSeg)).continuous
  have hse₀ (x : ℝ) : 0 ≤ se x := by
    dsimp only [se,Analysis.retractCoefficient,scalarLampertiSlope]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨V,hVa,hVc,hV⟩ :=
    exists_everywhereContinuous_adapted_version hNull S.adapted S.continuous_path l
  let w (t : ℝ≥0) (ω : Ω) := se (V t ω)
  have hwa : StronglyAdapted ℱ w := fun t => hse.comp_stronglyMeasurable (hVa t)
  have hwc : ∀ᵐ ω ∂P, Continuous (fun t => w t ω) :=
    Eventually.of_forall fun ω => hse.comp (hVc ω)
  have hw₀ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ w t ω := Eventually.of_forall fun ω t => hse₀ (V t ω)
  obtain ⟨L,hLc,hL0,hLa,hLm⟩ :=
    exists_adapted_weightedStieltjesRegulator P ℱ hNull S.lowerPush w hL hwa S.continuous_lower hwc hw₀
  obtain ⟨U,hUc,hU0,hUa,hUm⟩ :=
    exists_adapted_weightedStieltjesRegulator P ℱ hNull S.upperPush w hU hwa S.continuous_upper hwc hw₀
  have hPath : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, φe (V t ω) = φ (S.path t ω) := by
    filter_upwards [hV,hRange] with ω he hr t ht
    rw [he t]
    exact Analysis.retractCoefficient_eq hlu (hr t ht)
  have hDrift : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, βe (V t ω) = β (S.path t ω) := by
    filter_upwards [hV,hRange] with ω he hr t ht
    rw [he t]
    exact Analysis.retractCoefficient_eq hlu (hr t ht)
  have hPush : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      L ω t = stieltjesPrimitive (S.lowerPush ω) (fun r => scalarLampertiSlope a (S.path r ω)) t ∧
      U ω t = stieltjesPrimitive (S.upperPush ω) (fun r => scalarLampertiSlope a (S.path r ω)) t := by
    filter_upwards [hV,hRange,hLm,hUm] with ω he hr hl hu t ht
    have hcongr (k : StieltjesFunction ℝ≥0) :
        stieltjesPrimitive k (fun r => w r ω) t =
          stieltjesPrimitive k (fun r => scalarLampertiSlope a (S.path r ω)) t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr'
      change se (V r ω) = _
      rw [he r]
      exact Analysis.retractCoefficient_eq hlu (hr r (hr'.2.trans ht))
    exact ⟨(hl.1 t).trans (hcongr _),(hu.1 t).trans (hcongr _)⟩
  refine ⟨{
    path := fun t ω => φe (V t ω)
    drift := fun t ω => βe (V t ω)
    lowerPush := L
    upperPush := U
    path_adapted := fun t => hφe.comp_stronglyMeasurable (hVa t)
    path_continuous := fun ω => hφe.comp (hVc ω)
    drift_adapted := fun t => hβe.comp_stronglyMeasurable (hVa t)
    drift_continuous := fun ω => hβe.comp (hVc ω)
    lower_adapted := hLa
    upper_adapted := hUa
    lower_continuous := hLc
    upper_continuous := hUc
    lower_zero := hL0
    upper_zero := hU0
    physical_path := hPath
    physical_drift := hDrift
    physical_push := hPush
    lower_ac := hLm.mono fun ω h => by rw [h.2]; exact withDensity_absolutelyContinuous _ _
    upper_ac := hUm.mono fun ω h => by rw [h.2]; exact withDensity_absolutelyContinuous _ _
    equation := ?_
  }⟩
  filter_upwards [hPath,hDrift,hPush,S.lampertiMovingEquation_of_regular R hc hlu hSeg hRange]
    with ω hp hd hK hE t ht
  have hI : (∫ r in Ioc (0 : ℝ) (t : ℝ), βe (V r.toNNReal ω)) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), β (S.path r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact hd r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)
  rw [hp t ht,hp 0 zero_le,hI,(hK t ht).1,(hK t ht).2]
  linarith only [hE t ht]

end InterlacingDiffusions.Stochastic
