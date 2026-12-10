module

public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Basic

/-! Unequal interlacing transfers a coincident limit of the upper row
to the entire pair. Only the upper row needs a zero-time estimate. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- Every coordinate of the other row is squeezed between consecutive
upper coordinates approaching the same common starting point. -/
theorem tendsto_pair_of_unequalInterlaces_at_coincidence
    {T : Type*} {F : Filter T} {n : ℕ} {z : ℝ}
    {X : T → Fin (n+1) → ℝ} {Y : T → Fin n → ℝ}
    (hX : Tendsto X F (𝓝 (fun _ => z)))
    (hGeom : ∀ᶠ t in F, unequalInterlaces (X t) (Y t)) :
    Tendsto (fun t => (X t,Y t)) F
      (𝓝 ((fun _ : Fin (n+1) => z),(fun _ : Fin n => z))) := by
  apply hX.prodMk_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  apply (tendsto_pi_nhds.mp hX i.castSucc).squeeze' (tendsto_pi_nhds.mp hX i.succ)
  · exact hGeom.mono fun t ht => (ht i).1
  · exact hGeom.mono fun t ht => (ht i).2

/-- An almost-sure coincident limit of the upper row suffices to attach
the common starting point to the continuous joint position law. Its
exact positive-time path law, including every restart, is retained. -/
theorem exists_attach_unequal_coincidence
    {n : ℕ} (z : ℝ)
    (ν : Measure C(PositiveTime,((Fin (n+1) → ℝ) × (Fin n → ℝ))))
    [IsProbabilityMeasure ν]
    (hGeom : ∀ᵐ p ∂ν, ∀ t : PositiveTime, unequalInterlaces (p t).1 (p t).2)
    (hLim : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (fun _ => z))) :
    ∃ Q : Measure C(ℝ≥0,((Fin (n+1) → ℝ) × (Fin n → ℝ))), IsProbabilityMeasure Q ∧
      Q.map puncture = ν ∧ (∀ᵐ p ∂Q, p 0 = ((fun _ => z),(fun _ => z))) := by
  let Pair := (Fin (n+1) → ℝ) × (Fin n → ℝ)
  let a : Pair := (fun _ => z,fun _ => z)
  have he : ∀ᵐ (p : C(PositiveTime,Pair)) ∂ν, Tendsto p zeroGerm (𝓝 a) := by
    filter_upwards [hGeom,hLim] with p hG hX
    exact tendsto_pair_of_unequalInterlaces_at_coincidence hX (Eventually.of_forall hG)
  obtain ⟨F,hF,hInit,hPhys⟩ := exists_measurable_attach_zero ν (fun _ => a) measurable_const he
  let Q := ν.map F
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  refine ⟨Q,hQ,?_,?_⟩
  · rw [Measure.map_map measurable_puncture hF]
    exact (Measure.map_congr hPhys).trans (Measure.map_id (μ := ν))
  · exact (ae_map_iff hF.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).2
      (Eventually.of_forall hInit)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
