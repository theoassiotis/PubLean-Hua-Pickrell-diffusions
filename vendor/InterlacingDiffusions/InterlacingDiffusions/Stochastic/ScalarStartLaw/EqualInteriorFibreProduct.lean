module

public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftNormalizedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedNormalizedKernel

/-! The checked generic initial sampler gives exactly the two new
source-normalized initial laws under the same completed product measure. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {a b : ℝ → ℝ} {I : Set ℝ} {c k : ℝ} {n : ℕ}

local notation "Upper" => interiorStrictChamber I (n+1)
local notation "S" => EqualInitialLive I (n+1)

/-- Sampling the strict lower fibre on the independent product gives the
literal absorbing-left normalized link without changing either initial coordinate. -/
theorem absorbingLeftEqualStrictFibre_product_start
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (h : Upper → ℝ≥0∞) (hh : Measurable h) (x : Upper)
    (hH : 0 < actualAbsorbingLeftEqualNormalizer (c := c) (k := k) R h x ∧
      actualAbsorbingLeftEqualNormalizer (c := c) (k := k) R h x < ∞) :
    let hf (z : ℝ) : actualPhysicalDualSpeed I a b c k z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
    let μ := StrictEqualInitialFibre.measure (x := x) R.isOpen hf (h ∘ (liveYProjection : S → Upper))
    IsProbabilityMeasure μ ∧
      HasLaw (fun p : InitialProductSpace μ P => p.1.pair)
        (actualAbsorbingLeftEqualNormalizedLink (c := c) (k := k) R h x)
        (Measure.prod μ P).completion := by
  intro hf μ
  exact ⟨StrictEqualInitialFibre.isProbabilityMeasure_measure R.isOpen
    (measurable_actualPhysicalDualSpeed R hc k) hf (h ∘ (liveYProjection : S → Upper)) (hh.comp measurable_liveYProjection) hH,
    StrictEqualInitialFibre.product_initial_hasLaw R.isOpen
      (measurable_actualPhysicalDualSpeed R hc k) hf (h ∘ (liveYProjection : S → Upper)) P⟩

/-- The same strict sampler specializes to the mixed interval's midpoint
speed scale and its actual normalized link. -/
theorem finiteMixedEqualStrictFibre_product_start {l u : ℝ} (hlu : l < u)
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (x : interiorStrictChamber (Ioo l u) (n+1))
    (hH : 0 < ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x ∧
      ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x < ∞) :
    let hf (z : ℝ) : actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z ≠ ∞ :=
      actualPhysicalDualSpeed_ne_top z
    let μ := StrictEqualInitialFibre.measure (x := x) R.isOpen hf (h ∘ liveYProjection)
    IsProbabilityMeasure μ ∧
      HasLaw (fun p : InitialProductSpace μ P => p.1.pair)
        (ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizedLink R h x)
        (Measure.prod μ P).completion :=
  absorbingLeftEqualStrictFibre_product_start P R (c := (l+u)/2) (k := 1)
    (show (l+u)/2 ∈ Ioo l u from ⟨by linarith,by linarith⟩) h hh x hH

end InterlacingDiffusions.Stochastic
