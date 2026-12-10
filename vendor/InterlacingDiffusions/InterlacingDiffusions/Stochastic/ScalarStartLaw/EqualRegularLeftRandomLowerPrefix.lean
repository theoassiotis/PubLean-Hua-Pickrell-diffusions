module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallPicardLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedTransformedSystem
public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits

/-! Random initial fixed-wall prefixes with the literal coefficients on
both closed barriers. The Brownian driver and regulators are retained when
lifting the prefix from the lower filtration to the joint filtration. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

/-- The random start, continuous compact path, and exact equation driven
by the given Brownian motion in the filtration where the start is known. -/
structure RandomFixedWallPrefix (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (σ d : ℝ → ℝ) (l u : ℝ) (T : ℝ≥0) (ξ : Ω → ℝ) where
  equation : ReflectedPrefixEquation P B hB ℱ hBa hind σ d
    (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u) (fun _ => T)
  initial : ∀ ω, equation.path 0 ω = ξ ω
  continuous : ∀ ω, Continuous (equation.path · ω)
  domain : ∀ ω t, equation.path t ω ∈ Icc l u

/-- Construct the genuine fixed-wall random prefix from Lipschitz
coefficients on its closed compact interval. -/
theorem exists_randomFixedWallPrefix_of_lipschitzOn
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (σ d : ℝ → ℝ) (l u : ℝ) (hlu : l < u) (Lσ Ld : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hd : LipschitzOnWith Ld d (Icc l u))
    (T : ℝ≥0) (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ : ∀ ω, ξ ω ∈ Icc l u) :
    Nonempty (RandomFixedWallPrefix P B hB ℱ hBa hind σ d l u T ξ) := by
  let σe := retractCoefficient σ l u hlu.le
  let de := retractCoefficient d l u hlu.le
  obtain ⟨Cσ,hσe,hσeq,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cd,hde,hdeq,hdb⟩ := bounded_lipschitz_drift_extension_Icc d l u hlu.le Ld hd
  obtain ⟨Z⟩ := ScalarStartLaw.exists_fixedWallPicardPrefix (hB := hB) (hBa := hBa) (hind := hind)
    hNull σe de Lσ Ld Cσ Cd hσe hde hσb hdb l u hlu T ξ hξa hξ
  let S : ReflectedPrefixEquation P B hB ℱ hBa hind σ d
      (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u) (fun _ => T) :=
    { Z.solution with
      noise_prefix := by
        filter_upwards [Z.solution.noise_prefix] with ω h t ht
        exact (h t ht).trans (hσeq _ (Z.path_mem ω t))
      drift_prefix := by
        filter_upwards [Z.solution.drift_prefix] with ω h t ht
        exact (h t ht).trans (hdeq _ (Z.path_mem ω t)) }
  exact ⟨⟨S,Z.initial,Z.continuous_path,Z.path_mem⟩⟩

/-- Moving to a larger Brownian filtration does not change the
constructed path, either regulator, or the random initial value. -/
def RandomFixedWallPrefix.enlargeFiltration
    {𝒢 : Filtration ℝ≥0 mΩ} {hBg : StronglyAdapted 𝒢 B}
    {hindg : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (𝒢 s) P}
    {σ d : ℝ → ℝ} {l u : ℝ} {T : ℝ≥0} {ξ : Ω → ℝ}
    (S : RandomFixedWallPrefix P B hB ℱ hBa hind σ d l u T ξ) (hFG : ℱ ≤ 𝒢) :
    RandomFixedWallPrefix P B hB 𝒢 hBg hindg σ d l u T ξ where
  equation := S.equation.monotoneFiltrationLift hFG
  initial := S.initial
  continuous := S.continuous
  domain := S.domain

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
