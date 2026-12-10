module

public import InterlacingDiffusions.Stochastic.RandomInitialSourceBrownianBasis
public import InterlacingDiffusions.Stochastic.ConstructedBrownian
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel

/-! Actual regular-wall primal and interior absorbing-dual scalar families on
one completed Brownian basis. The canonical instance uses the constructed
Gaussian Brownian motion. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.RandomInitialSourceBrownianBasis
open ScalarStartLaw

attribute [local instance] completion_probability

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

/-- Actual scalar kernels for a primal reflecting wall and a dual physical
exit. The primal has a fixed physical wall, while the dual uses its open
interior exhaustion. -/
structure OneWallKernelFamilies (a b : ℝ → ℝ) (I : Set ℝ) (c : ℝ)
    (isLower : Bool) (wall : ℝ) where
  interior : ScalarInteriorExhaustion I c
  reflecting : ScalarOneWallExhaustion I isLower wall
  primal : OneWallLifetimeKernelFamily a b reflecting (scalar_isBrownian P B hB)
    (scalarFiltration P B hB) (scalar_adapted P B hB) (scalar_indep_past P B hB)
  dual : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) interior (scalar_isBrownian P B hB)
    (scalarFiltration P B hB) (scalar_adapted P B hB) (scalar_indep_past P B hB)

/-- Build both actual scalar families on the completed basis of the same
Brownian motion. The reflecting primal uses its stated regular endpoint
limits and the original Yamada–Watanabe assumptions. -/
theorem exists_oneWallKernelFamilies {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hc : c ∈ I) (hWall : wall ∈ closure I)
    (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|) :
    Nonempty (OneWallKernelFamilies P B hB a b I c isLower wall) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  let W := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hSide
  have hPrimal := exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := scalar_isBrownian P B hB) (hBa := scalar_adapted P B hB) (hind := scalar_indep_past P B hB)
    (scalar_null_initial P B hB) R D L hb hρ hNoise hWall hSide
  have hDual := exists_lifetimeScalarKernelFamily_of_regular (scalar_isBrownian P B hB)
    (scalarFiltration P B hB) (scalar_adapted P B hB) (scalar_indep_past P B hB)
    (fun N _ => scalar_null_initial P B hB N) R.dual hc E
  exact ⟨⟨E,W,hPrimal.some,hDual.some⟩⟩

end InterlacingDiffusions.Stochastic.RandomInitialSourceBrownianBasis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis

attribute [local instance] gaussianSequenceMeasure_probability completion_probability

/-- The actual regular primal and interior dual on the constructed Gaussian
Brownian space. All assumptions concern the original diffusion. -/
def canonicalOneWallKernelFamilies {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hc : c ∈ I) (hWall : wall ∈ closure I)
    (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|) :
    OneWallKernelFamilies gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
      a b I c isLower wall :=
  (exists_oneWallKernelFamilies gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
    R D hc hWall hSide L hb hρ hNoise).some

end InterlacingDiffusions.Stochastic.ScalarStartLaw
