module

public import HuaPickrell.MultilevelContactLaw
public import InterlacingDiffusions.Stochastic.CanonicalReflectedLawReadout

/-! The checked canonical reflected-law uniqueness theorem transports
literal occupation normalization from a reference model with the same
joint continuous position law. All its SDER and noncontact inputs remain
explicit; no position-to-regulator law identification is assumed.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace HuaPickrell

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local notation "Bundle" => C(Time, ReflectedPathValues ι κ)

/-- Equality of the actual joint continuous position laws identifies the
entire canonical reflected laws and hence transfers the literal smooth
occupation limit, including its target original individual regulator. -/
theorem canonicalContactOccupation_limit_of_equal_position_laws
    {a₀ b₀ : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a₀ b₀ I)
    (w : InterlacingWallIndices ι κ)
    (ν ν' : Measure Bundle) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : HasCanonicalReflectedSDER ν a₀ b₀ I w)
    (h' : HasCanonicalReflectedSDER ν' a₀ b₀ I w)
    (hStrict : ∀ᵐ p ∂ν, ∀ t : Time, StrictMono (p t).1.2)
    (hStrict' : ∀ᵐ p ∂ν', ∀ t : Time, StrictMono (p t).1.2)
    (hNoContact : ∀ t : Time, 0 < t → ∀ i : ι, ∀ j : κ,
      ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoContact' : ∀ t : Time, 0 < t → ∀ i : ι, ∀ j : κ,
      ∀ᵐ p ∂ν', (p t).1.1 i ≠ (p t).1.2 j)
    (hPositionLaw : ν.map canonicalReflectedPositions = ν'.map canonicalReflectedPositions)
    (q : Bundle → Time) (i : ι) (j : κ) (lower : Bool)
    (hLimit : TendstoInMeasure ν (canonicalContactOccupation a₀ q i j) atTop
      (fun p => 2 * canonicalContactPush lower q i p)) :
    TendstoInMeasure ν' (canonicalContactOccupation a₀ q i j) atTop
      (fun p => 2 * canonicalContactPush lower q i p) := by
  have hLaw := canonicalReflectedSDER_law_eq_of_position_law R w ν ν' h h'
    hStrict hStrict' hNoContact hNoContact' hPositionLaw
  rwa [← hLaw]

end HuaPickrell
