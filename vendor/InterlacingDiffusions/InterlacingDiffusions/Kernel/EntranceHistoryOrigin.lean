module

public import InterlacingDiffusions.Kernel.EntranceHistoryInitial
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic

/-! The actual time-zero conditional entrance law when the physical start is
only almost surely fixed. No transition kernel at an excluded boundary state
is introduced. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

lemma natural_zero_eq_comap
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t)) :
    Filtration.natural X hX 0 = MeasurableSpace.comap (X 0) inferInstance := by
  rw [natural_eq_observationSpace]
  change (⨆ r : Iic (0 : ℝ≥0), (inferInstance : MeasurableSpace A).comap (X r.val)) = _
  apply le_antisymm
  · apply iSup_le
    intro r
    have hr : r.val = 0 := le_antisymm r.property bot_le
    rw [hr]
  · exact le_iSup_of_le ⟨0,le_rfl⟩ le_rfl

/-- An actual almost-sure deterministic start gives the actual time-zero
conditional entrance law. Positive-time marginals are supplied as genuine
measure equalities; no upper Markov property is assumed. -/
theorem entranceHistory_initial_condExp_of_fixed_ae
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → A)
    (hX : ∀ t, StronglyMeasurable (X t)) (x₀ : A) (h0 : ∀ᵐ ω ∂μ, X 0 ω = x₀)
    (t : ℝ≥0) (ν : Measure A) (hMarg : μ.map (X t) = ν)
    (f : A → ℝ) (hf : Measurable f) :
    μ[(fun ω => f (X t ω)) | Filtration.natural X hX 0] =ᵐ[μ]
      fun _ => ∫ a, f a ∂ν := by
  let F := fun ω => f (X t ω)
  have hFm : Measurable F := hf.comp (hX t).measurable
  have hind : IndepFun F (X 0) μ :=
    (indepFun_const_right F x₀).congr EventuallyEq.rfl (h0.mono fun _ hh => hh.symm)
  have hce := condExp_indep_eq hFm.comap_le (hX 0).measurable.comap_le
    (comap_measurable F).stronglyMeasurable hind
  rw [natural_zero_eq_comap]
  have hi : (∫ ω, F ω ∂μ) = ∫ a, f a ∂ν := by
    rw [← hMarg]
    exact (integral_map_of_stronglyMeasurable (hX t).measurable hf.stronglyMeasurable).symm
  exact hce.trans (Eventually.of_forall fun _ => hi)

end InterlacingDiffusions
