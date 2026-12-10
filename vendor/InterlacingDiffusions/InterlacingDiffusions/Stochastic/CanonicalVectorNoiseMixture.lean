module

public import InterlacingDiffusions.Stochastic.CanonicalLawMixture
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER

/-! A fixed joint driver law carries vector independence through mixtures of
canonical reflected paths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon

variable {ι κ D : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace D]

local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)
local notation "BPath" => C(ℝ≥0,ι → ℝ)

/-- The joint driver path has its common row law under a mixture.
Its future increments are independent of the canonical past and its full
path is independent of the lower row under the same mixed measure. -/
theorem canonicalReflectedVectorNoise_mixture
    (ξ : Measure D) [IsProbabilityMeasure ξ] (Q : Kernel D Path) [IsMarkovKernel Q]
    (ρ : Measure BPath) [IsProbabilityMeasure ρ]
    (hρ : ∀ x, (Q x).map (fun p : Path => canonicalReflectedDriverVector.comp p) = ρ)
    (hVec : ∀ x (s t : ℝ≥0), s ≤ t →
      Indep (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration (E := V) s) (Q x))
    (hLower : ∀ x, IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
      (fun p : Path => canonicalReflectedLowerRow.comp p) (Q x)) :
    (Q ∘ₘ ξ).map (fun p : Path => canonicalReflectedDriverVector.comp p) = ρ ∧
    (∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration (E := V) s) (Q ∘ₘ ξ)) ∧
    IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
      (fun p : Path => canonicalReflectedLowerRow.comp p) (Q ∘ₘ ξ) := by
  let B (p : Path) : BPath := canonicalReflectedDriverVector.comp p
  let Y (p : Path) : C(ℝ≥0,κ → ℝ) := canonicalReflectedLowerRow.comp p
  have hB : Measurable B := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedDriverVector.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have hY : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedLowerRow.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  refine ⟨map_mixture_eq_of_fixed_row_law ξ Q B hB ρ hρ,?_,
    indepFun_mixture_of_fixed_row_law ξ Q B Y hB hY ρ hρ hLower⟩
  intro s t hst
  let F (p : BPath) := p t-p s
  let f := F ∘ B
  let g (p : Path) (r : Iic s) := p r.val
  have hF : Measurable F := (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  have hf : Measurable f := hF.comp hB
  have hg : Measurable g := Measurable.of_eval fun r => ContinuousMap.measurable_eval r.val
  let : IsProbabilityMeasure (ρ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  change Indep (MeasurableSpace.comap f inferInstance) (canonicalFiltration (E := V) s) (Q ∘ₘ ξ)
  rw [canonicalFiltration_eq_comap]
  apply indepFun_mixture_of_fixed_row_law ξ Q f g hf hg (ρ.map F)
  · intro x
    rw [← Measure.map_map hF hB,hρ x]
  · intro x
    have h := hVec x s t hst
    rw [canonicalFiltration_eq_comap] at h
    exact h

end InterlacingDiffusions.Stochastic
