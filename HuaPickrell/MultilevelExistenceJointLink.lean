module

public import HuaPickrell.MultilevelFixedTimeContact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointStateRestartKernel

/-! The exact joint Gibbs fibre on the live interlacing pair carrier. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

/-- The literal normalized joint fibre above the fixed upper row. -/
def hpJointFibreLink (s : ℂ) (n : ℕ) :
    Kernel (GTInteriorRow whole (n + 1)) (UnequalInitialLive whole (n + 1)) :=
  let hw := isClosed_unequalInterlacing (n + 1)
  let hf := actualPhysicalDualSpeed_ne_top (I := whole) (a := a) (b := drift s (n+2)) (c := 0) (k := 1)
  let _ := physicalWeightedFibreKernel_isSFinite isOpen_univ hw hf
  normalizedLink (physicalWeightedFibreKernel isOpen_univ hw (actualPhysicalDualSpeed whole a (drift s (n+2)) 0 1))
    (physicalLowerWeight s (n+1) ∘ liveYProjection)

theorem hpJointFibreLink_map_lower (s : ℂ) (n : ℕ) :
    (hpJointFibreLink s n).map liveYProjection = hpLowerLink s (n+1) := rfl

set_option backward.isDefEq.respectTransparency false in
instance hpJointFibreLink_isMarkov (s : ℂ) (n : ℕ) : IsMarkovKernel (hpJointFibreLink s n) := by
  let _ := physicalWeightedFibreKernel_isSFinite isOpen_univ (isClosed_unequalInterlacing (n + 1))
    (actualPhysicalDualSpeed_ne_top (I := whole) (a := a) (b := drift s (n+2)) (c := 0) (k := 1))
  unfold hpJointFibreLink
  exact isMarkovKernel_normalizedLink _ ((measurable_physicalLowerWeight s (n+1)).comp measurable_liveYProjection)
    (hpFibreNormalizer_pos_finite s (n+1))

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized fibre leaves the given upper row fixed and
puts its joint mass on strict adjacent pairs. -/
theorem hpJointFibreLink_ae_strict (s : ℂ) (n : ℕ) (x : GTInteriorRow whole (n+1)) :
    ∀ᵐ z ∂hpJointFibreLink s n x, z ∈ nonregularUnequalStrictStates whole (n+1) := by
  have hU : ∀ᵐ z ∂hpJointFibreLink s n x, z.val.1 = x.val := by
    unfold hpJointFibreLink
    exact ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_univ (isClosed_unequalInterlacing (n+1))
      (measurable_actualPhysicalDualSpeed (hp_fibre_regular s (n+2)) (mem_univ (0 : ℝ)) 1)
      (actualPhysicalDualSpeed_ne_top (I := whole) (a := a) (b := drift s (n+2)) (c := 0) (k := 1))
      ((measurable_physicalLowerWeight s (n+1)).comp measurable_liveYProjection) x
  have hL : ∀ᵐ z ∂hpJointFibreLink s n x, ∀ i j, z.val.2 j ≠ x.val i := by
    apply ae_of_ae_map (f := liveYProjection) measurable_liveYProjection.aemeasurable
      (p := fun y : GTInteriorRow whole n => ∀ i j, y.val j ≠ x.val i)
    rw [← Kernel.map_apply _ measurable_liveYProjection, hpJointFibreLink_map_lower]
    exact hpLowerLink_ae_cross_ne s (n+1) x
  filter_upwards [hU, hL] with z hz hne
  apply mem_nonregularUnequalStrictStates_of_noContact z
  rw [hz]
  exact fun i j => (hne i j).symm

/-- Mixing the strict normalized fibres against any top measure supplies a
joint initial law on the strict restart carrier. -/
theorem hpJointFibreLink_mixture_ae_strict (s : ℂ) (n : ℕ)
    (ν : Measure (GTInteriorRow whole (n+1))) :
    ∀ᵐ z ∂(hpJointFibreLink s n ∘ₘ ν), z ∈ nonregularUnequalStrictStates whole (n+1) :=
  Measure.ae_comp_of_ae_ae (measurableSet_nonregularUnequalStrictStates whole (n+1))
    (Eventually.of_forall fun x => hpJointFibreLink_ae_strict s n x)

end HuaPickrell.Multilevel
