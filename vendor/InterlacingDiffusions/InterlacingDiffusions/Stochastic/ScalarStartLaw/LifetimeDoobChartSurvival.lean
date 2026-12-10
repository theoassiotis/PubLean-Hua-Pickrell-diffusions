module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiDoobComparison
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictReference

/-! Compact-prefix survival under the actual terminal Doob tilt. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The weighted law of chart survivors is part of the full strict
finite-horizon Doob path law on the same original scalar basis. This
comparison preserves the entire prefix, not just its terminal state. -/
theorem lintegral_compact_chart_le_lifetimeDoob_prefix_survival
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} {I : Set ℝ} {l u : ℝ}
    (hSub : Ioo l u ⊆ I) (x : interiorStrictChamber I n)
    (Y X : ℝ≥0 → Ω → Fin n → ℝ)
    (hYm : ∀ s, Measurable (Y s)) (hYc : ∀ ω, Continuous (fun s => Y s ω))
    (hInit : ∀ ω, X 0 ω = x.val)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (hLife : ∀ᵐ ω ∂P, ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) n) Y T →
      (T : WithTop ℝ≥0) < τ ω ∧ ∀ s ≤ T, X s ω = Y s ω)
    (H : interiorStrictChamber I n → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞)
    (w : (Fin n → ℝ) → ℝ≥0∞) (hw : Measurable w)
    (hW : ∀ z (hz : z ∈ interiorStrictChamber (Ioo l u) n),
      w z = (η T)⁻¹ / H x * H ⟨z,hz.1,fun i => hSub (hz.2 i)⟩)
    {V : Set (Fin n → ℝ)} (hV : interiorStrictChamber (Ioo l u) n ⊆ V) :
    let Q := nnrealKilledRandomInitialDoobMeasure P x X τ H η T
    let Z (s : ℝ≥0) (ω : Ω) := (liveCarrierPath x X (min s T : ℝ≥0) ω).val
    (∫⁻ z, w z ∂openSurvivalTerminalMeasure P Y (interiorStrictChamber (Ioo l u) n) T (fun _ => 1)) ≤
      Q (openPathSurvival V Z T) := by
  let C := interiorStrictChamber (Ioo l u) n
  let A := openPathSurvival C Y T
  let Q := nnrealKilledRandomInitialDoobMeasure P x X τ H η T
  let Z (s : ℝ≥0) (ω : Ω) := (liveCarrierPath x X (min s T : ℝ≥0) ω).val
  have hC : IsOpen C := isOpen_interiorStrictChamber isOpen_Ioo n
  have hA : MeasurableSet A := measurableSet_openPathSurvival hC Y T (fun s _ => hYm s) hYc
  have hObs {ω : Ω} {s : ℝ≥0} (hs : s ≤ T) (hPos : Y s ω ∈ C)
      (hX : X s ω = Y s ω) :
      liveCarrierPath x X (s : ℝ) ω =
        ⟨Y s ω,hPos.1,fun i => hSub (hPos.2 i)⟩ := by
    apply Subtype.ext
    have hIn : X s ω ∈ interiorStrictChamber I n := hX ▸ ⟨hPos.1,fun i => hSub (hPos.2 i)⟩
    have he := liveCarrierPath_coe_of_mem x X (s : ℝ) ω (by simpa only [Real.toNNReal_coe] using hIn)
    simpa only [Real.toNNReal_coe,hX] using he
  have hStart (ω : Ω) : liveCarrierPath x X 0 ω = x := by
    apply Subtype.ext
    have he := liveCarrierPath_coe_of_mem x X 0 ω (by simpa only [Real.toNNReal_zero,hInit] using x.property)
    simpa only [Real.toNNReal_zero,hInit] using he
  have hMass : (∫⁻ z, w z ∂openSurvivalTerminalMeasure P Y C T (fun _ => 1)) = Q A := by
    rw [lintegral_openSurvivalTerminalMeasure P Y T (fun s => (hYm s).aemeasurable)
      (ae_of_all _ hYc) hC _ aemeasurable_const _ hw]
    simp only [one_mul]
    change (∫⁻ ω, A.indicator (fun ω => w (Y T ω)) ω ∂P) = Q A
    rw [lintegral_indicator hA]
    unfold Q nnrealKilledRandomInitialDoobMeasure
    rw [withDensity_apply _ hA]
    apply lintegral_congr_ae
    refine (ae_restrict_iff' hA).mpr (hLife.mono fun ω hω ha => ?_)
    obtain ⟨hτ,hYX⟩ := hω ha
    have hd : ω ∈ {ω : Ω | (T : WithTop ℝ≥0) < τ ω} := hτ
    rw [indicator_of_mem hd,hStart,hObs le_rfl (ha T le_rfl) (hYX T le_rfl)]
    exact hW _ (ha T le_rfl)
  rw [hMass]
  apply measure_mono_ae
  have hAC : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hSupport : ∀ᵐ ω ∂Q, ω ∈ A → ω ∈ openPathSurvival V Z T :=
    (hLife.filter_mono hAC.ae_le).mono fun ω hω ha s hs => by
      have he := congrArg Subtype.val (hObs hs (ha s hs) ((hω ha).2 s hs))
      change (liveCarrierPath x X (min s T : ℝ≥0) ω).val ∈ V
      rw [min_eq_left hs,he]
      exact hV (ha s hs)
  exact hSupport

end InterlacingDiffusions.Stochastic.ScalarStartLaw
