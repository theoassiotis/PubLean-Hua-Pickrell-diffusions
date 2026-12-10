module

public import InterlacingDiffusions.Stochastic.KilledProgressiveObservation
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Progressive versions of adapted observations with paths continuous before killing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

private def meshTime (j k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (j + 1 : ℝ≥0)

private def meshIndex (j : ℕ) (t : ℝ≥0) : ℕ := ⌊t * (j + 1 : ℝ≥0)⌋₊

private theorem meshTime_le (j : ℕ) (t : ℝ≥0) : meshTime j (meshIndex j t) ≤ t := by
  unfold meshTime meshIndex
  exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le bot_le)

private theorem tendsto_meshTime (t : ℝ≥0) :
    Tendsto (fun j => meshTime j (meshIndex j t)) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.1
  have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlower : Tendsto (fun j : ℕ => (t : ℝ) - ((j : ℝ) + 1)⁻¹) atTop (𝓝 (t : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (t : ℝ))).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
  · intro j
    have hFloor : (t : ℝ) * ((j : ℝ) + 1) < (meshIndex j t : ℝ) + 1 := by
      unfold meshIndex
      exact_mod_cast Nat.lt_floor_add_one (t * (j + 1 : ℝ≥0))
    change (t : ℝ) - ((j : ℝ) + 1)⁻¹ ≤ (meshTime j (meshIndex j t) : ℝ)
    rw [meshTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, le_div_iff₀ (by positivity)]
    rw [sub_mul, inv_mul_cancel₀ (by positivity)]
    linarith only [hFloor]
  · intro j
    exact_mod_cast meshTime_le j t

private theorem isProgressive_mesh
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → E} (hZ : StronglyAdapted ℱ Z) (j : ℕ) :
    IsProgressive ℱ (fun t ω => Z (meshTime j (meshIndex j t)) ω) := by
  intro T
  let : MeasurableSpace Ω := ℱ T
  let W (p : ℕ × Ω) := Z (min (meshTime j p.1) T) p.2
  have hW : Measurable W := measurable_from_prod_countable_right fun k =>
    ((hZ _).mono (ℱ.mono (min_le_right (meshTime j k) T))).measurable
  have hIndex : Measurable (fun p : Iic T × Ω => meshIndex j p.1.val) :=
    Nat.measurable_floor.comp ((measurable_subtype_coe.comp measurable_fst).mul_const _)
  have hComp := hW.comp (hIndex.prodMk measurable_snd)
  convert hComp using 1
  funext p
  simp only [W, Function.comp_apply]
  rw [min_eq_left ((meshTime_le j p.1.val).trans p.1.property)]

/-- Sampling the original adapted observation at deterministic left grid
times and masking at its original stopping time gives a progressive
version equal to the observation at every live time on one full event. -/
theorem exists_progressive_killed_observation_of_continuous_live
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (z₀ : E) (Z : ℝ≥0 → Ω → E) (hZ : StronglyAdapted ℱ Z)
    (hCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => Z s ω) t) :
    ∃ X : ℝ≥0 → Ω → E, IsProgressive ℱ X ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = if (t : WithTop ℝ≥0) < τ ω then Z t ω else z₀ := by
  classical
  obtain ⟨A, _, hA, hGood⟩ := exists_measurable_full_set hCont
  have hA₀ : MeasurableSet[ℱ 0] A := (hNull Aᶜ (ae_iff.mp hA)).of_compl
  let Y (j : ℕ) (t : ℝ≥0) (ω : Ω) :=
    if ω ∈ A ∧ (t : WithTop ℝ≥0) < τ ω then Z (meshTime j (meshIndex j t)) ω else z₀
  let X (t : ℝ≥0) (ω : Ω) :=
    if ω ∈ A ∧ (t : WithTop ℝ≥0) < τ ω then Z t ω else z₀
  have hY (j : ℕ) : IsProgressive ℱ (Y j) := by
    intro T
    let : MeasurableSpace Ω := ℱ T
    have hA' : MeasurableSet (Prod.snd ⁻¹' A : Set (Iic T × Ω)) :=
      measurable_snd (ℱ.mono bot_le _ hA₀)
    have hMask := hA'.inter (stoppingTime_survival_measurableSet hτ T)
    exact Measurable.ite hMask (isProgressive_mesh hZ j T) measurable_const
  have hLim : Tendsto Y atTop (𝓝 X) := by
    rw [tendsto_pi_nhds]
    intro t
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ A ∧ (t : WithTop ℝ≥0) < τ ω
    · simpa only [Y, X, ite_eq_left hω, Function.comp_def] using (hGood ω hω.1 t hω.2).tendsto.comp (tendsto_meshTime t)
    · simp only [Y, X, ite_eq_right hω, tendsto_const_nhds]
  refine ⟨X, (isStronglyProgressive_of_tendsto (fun j => (hY j).isStronglyProgressive)
    hLim).isProgressive, ?_⟩
  filter_upwards [hA] with ω hω t
  simp only [X, hω, true_and]

end InterlacingDiffusions.Stochastic
