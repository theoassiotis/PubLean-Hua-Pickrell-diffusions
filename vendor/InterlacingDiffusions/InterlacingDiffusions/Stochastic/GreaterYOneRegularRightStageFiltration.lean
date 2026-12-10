module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomSource
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration

/-! The actual autonomous lower paths, regulators, scalar clocks and original
Brownian equations survive enlargement from the lower filtration to the
joint filtration. No lower coordinate is reconstructed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B} {hBg : StronglyAdapted 𝒢 B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {hindg : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (𝒢 s) P}
  {σ d : ℝ → ℝ} {isLower : Bool} {wallPath : Ω → C(ℝ≥0,ℝ)} {κ : Ω → ℝ≥0}

/-- Enlarge only the filtration in the genuine one-wall equation. -/
def OneWallPrefixEquation.enlargeFiltration
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ d isLower wallPath κ) (hFG : ℱ ≤ 𝒢) :
    OneWallPrefixEquation P B hB 𝒢 hBg hindg σ d isLower wallPath κ where
  path := S.path
  noise := S.noise
  drift := S.drift
  push := S.push
  adapted := fun t => (S.adapted t).mono (hFG t)
  continuous_path := S.continuous_path
  continuous_push := S.continuous_push
  push_zero := S.push_zero
  push_adapted := fun t => (S.push_adapted t).mono (hFG t)
  wall_bound := S.wall_bound
  contact := S.contact
  noise_adapted := fun t => (S.noise_adapted t).mono (hFG t)
  noise_continuous := S.noise_continuous
  drift_adapted := fun t => (S.drift_adapted t).mono (hFG t)
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := S.noise_prefix
  drift_prefix := S.drift_prefix
  integral_equation := by
    have heq := continuousLocalIto_absolutelyContinuous_agreement_of_filtrations
      hB hB ℱ 𝒢 hBa hBg hind hindg (Measure.AbsolutelyContinuous.rfl)
      S.noise S.noise_adapted (fun t => (S.noise_adapted t).mono (hFG t)) S.noise_continuous
    filter_upwards [heq,S.integral_equation] with ω he hs t ht
    exact (hs t ht).trans (he t)

variable {l u : ℝ} {ξ : Ω → ℝ}

/-- Retain the compact path and the actual single regulator. -/
def CompactScalarOneWallSolution.enlargeFiltration
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ d isLower l u ξ) (hFG : ℱ ≤ 𝒢) :
    CompactScalarOneWallSolution P B hB 𝒢 hBg hindg σ d isLower l u ξ where
  path := S.path
  push := S.push
  adapted := fun t => (S.adapted t).mono (hFG t)
  initial := S.initial
  push_adapted := fun t => (S.push_adapted t).mono (hFG t)
  push_continuous := S.push_continuous
  push_zero := S.push_zero
  wall_bound := S.wall_bound
  contact := S.contact
  prefix_equation := by
    intro T
    obtain ⟨N,hN,hP⟩ := S.prefix_equation T
    exact ⟨N.enlargeFiltration hFG,hN,hP⟩

variable {I : Set ℝ} {wall : ℝ} {E : ScalarOneWallExhaustion I isLower wall}

/-- The entire actual scalar family is unchanged as a path-and-push family. -/
def ScalarOneWallFamily.enlargeFiltration
    (F : ScalarOneWallFamily P B hB ℱ hBa hind σ d E ξ) (hFG : ℱ ≤ 𝒢) :
    ScalarOneWallFamily P B hB 𝒢 hBg hindg σ d E ξ where
  initial_mem := F.initial_mem
  initial_gap := F.initial_gap
  compact := fun n => (F.compact n).enlargeFiltration hFG
  consistent := F.consistent

@[simp] theorem ScalarOneWallFamily.enlargeFiltration_path
    (F : ScalarOneWallFamily P B hB ℱ hBa hind σ d E ξ) (hFG : ℱ ≤ 𝒢) :
    (F.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG).path = F.path := rfl

@[simp] theorem ScalarOneWallFamily.enlargeFiltration_push
    (F : ScalarOneWallFamily P B hB ℱ hBa hind σ d E ξ) (hFG : ℱ ≤ 𝒢) :
    (F.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG).push = F.push := rfl

@[simp] theorem ScalarOneWallFamily.enlargeFiltration_clock
    (F : ScalarOneWallFamily P B hB ℱ hBa hind σ d E ξ) (hFG : ℱ ≤ 𝒢) (j : ℕ) :
    (F.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG).clock j = F.clock j := rfl

@[simp] theorem ScalarOneWallFamily.enlargeFiltration_lifetime
    (F : ScalarOneWallFamily P B hB ℱ hBa hind σ d E ξ) (hFG : ℱ ≤ 𝒢) :
    (F.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG).lifetime = F.lifetime := rfl

namespace GreaterYOneRegularRightStage.LowerRow

variable {n : ℕ} {y : Ω → Fin (n+1) → ℝ}

/-- The autonomous repaired lower path is retained literally. -/
def enlargeFiltration (G : LowerRow ℱ n I wall y) (hFG : ℱ ≤ 𝒢) : LowerRow 𝒢 n I wall y where
  path := G.path
  adapted := fun t => (G.adapted t).mono (hFG t)
  continuous := G.continuous
  initial := G.initial
  domain := G.domain

@[simp] theorem enlargeFiltration_path (G : LowerRow ℱ n I wall y) (hFG : ℱ ≤ 𝒢) :
    (G.enlargeFiltration hFG).path = G.path := rfl

@[simp] theorem enlargeFiltration_collisionTime (G : LowerRow ℱ n I wall y) (hFG : ℱ ≤ 𝒢) :
    (G.enlargeFiltration hFG).collisionTime = G.collisionTime := rfl

end GreaterYOneRegularRightStage.LowerRow
end InterlacingDiffusions.Stochastic
