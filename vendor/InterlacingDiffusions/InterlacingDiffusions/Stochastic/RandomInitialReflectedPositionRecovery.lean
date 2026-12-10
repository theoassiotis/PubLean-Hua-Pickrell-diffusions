module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartLowerChart

/-! Recover the genuine random time-zero position from a positive-time
position-and-regulator record. Puncturing continuous full paths is a Borel
embedding, so the complete existing position law is preserved. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace InterlacingDiffusions.Stochastic
open PositiveTimePathLaw
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- The full random position law is recovered without choosing a constant
initial pair or imposing any independence from that initial pair. -/
theorem exists_measurable_attach_random_positiveTimeReflectedPositions
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Measure C(PositiveTime,ReflectedPathValues ι κ))
    (Q : Measure C(ℝ≥0,(ι → ℝ) × (κ → ℝ)))
    (hLaw : N.map positiveTimeReflectedPositions = Q.map puncture) :
    ∃ F : C(PositiveTime,ReflectedPathValues ι κ) → C(ℝ≥0,(ι → ℝ) × (κ → ℝ)),
      Measurable F ∧ N.map F = Q ∧
      ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1 := by
  let E := (ι → ℝ) × (κ → ℝ)
  have hDense : DenseRange ((↑) : PositiveTime → ℝ≥0) := by
    rw [denseRange_iff_closure_range,Subtype.range_coe,closure_Ioi]
    ext t
    simp only [mem_Ici,mem_univ,iff_true]
    exact bot_le
  have hInj : Injective (puncture (E := E)) := by
    intro p q he
    apply ContinuousMap.ext
    exact funext_iff.mp (hDense.equalizer p.continuous q.continuous
      (funext fun t => congrArg (fun f : C(PositiveTime,E) => f t) he))
  let emb := (measurable_puncture (E := E)).measurableEmbedding hInj
  let F := emb.invFun ∘ positiveTimeReflectedPositions (ι := ι) (κ := κ)
  have hF : Measurable F := emb.measurable_invFun.comp measurable_positiveTimeReflectedPositions
  have hFQ : N.map F = Q := by
    rw [show F = emb.invFun ∘ positiveTimeReflectedPositions from rfl,
      ← Measure.map_map emb.measurable_invFun measurable_positiveTimeReflectedPositions,hLaw,
      Measure.map_map emb.measurable_invFun measurable_puncture]
    have he : emb.invFun ∘ puncture = (id : C(ℝ≥0,E) → C(ℝ≥0,E)) :=
      funext fun p => emb.leftInverse_invFun p
    rw [he,Measure.map_id]
  have hRight : ∀ᵐ p ∂Q.map puncture, puncture (emb.invFun p) = p := by
    apply emb.ae_map_iff.mpr
    exact Eventually.of_forall fun p => by rw [emb.leftInverse_invFun p]
  rw [← hLaw] at hRight
  refine ⟨F,hF,hFQ,?_⟩
  filter_upwards [ae_of_ae_map measurable_positiveTimeReflectedPositions.aemeasurable hRight] with p hp t
  exact congrArg (fun f : C(PositiveTime,E) => f t) hp

end InterlacingDiffusions.Stochastic
