module

public import InterlacingDiffusions.Stochastic.FoldedBrownianStoppedPath

/-! The actual chart path is continuous, lasts a finite physical time before
the artificial upper hit, and remains at the exit thereafter. Its reflecting
edge has zero time occupation before that hit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

theorem foldedBrownianStoppedStage_eq_timeChanged_min
    {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x d : ℝ) (A : Ω → C(ℝ≥0,ℝ)) (T : ℝ≥0)
    (ω : Ω) (hA : StrictMono (A ω)) (u : ℝ) :
    foldedBrownianStoppedStage B x d A T u ω =
      foldedBrownianTimeChangedPath B x A T (min u (A ω (foldedBrownianSpatialExit B x d T ω))) ω := by
  let τ (u : ℝ) := boundedClosedExitTime (fun t η => u - A η t) T ω
  let σ := foldedBrownianSpatialExit B x d T ω
  have hτ : Monotone τ := capped_clock_inverse_monotone A ω T
  have ht : τ (A ω σ) = σ := capped_clock_inverse_eq_of_level A ω hA
    (foldedBrownianSpatialExit_le B x d T ω) rfl
  change |x + B (min (τ u) σ) ω| = |x + B (τ (min u (A ω σ))) ω|
  rw [hτ.map_min,ht]

section Geometry

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {x d : ℝ} (hx : |x| ≤ d)
    (A : Ω → C(ℝ≥0,ℝ)) (hA0 : ∀ ω, A ω 0 = 0)
    (hA : ∀ᵐ ω ∂P, StrictMono (A ω))

include hB hBa hBc hind hx hA0 hA

theorem foldedBrownianStoppedPath_ae_geometry :
    ∀ᵐ ω ∂P, let X (u : ℝ) := foldedBrownianStoppedPath B x d A u ω
      let κ := foldedBrownianPhysicalExit B x d A ω
      foldedBrownianUncappedSpatialExit B x d ω ≠ ⊤ ∧ Continuous X ∧
        X 0 = |x| ∧ (∀ u, X u ∈ Icc 0 d) ∧ 0 ≤ κ ∧
        (∀ u, κ ≤ u → X u = d) ∧ ∀ u, 0 ≤ u → u < κ → X u < d := by
  filter_upwards [foldedBrownianSpatialExit_ae_lt_cap hB ℱ hBa hBc hind hx,hA,hB.eval_zero_ae_eq_zero]
    with ω hHit hMon hB0
  change B 0 ω = 0 at hB0
  obtain ⟨n,hn⟩ := hHit
  let T : ℝ≥0 := n
  let σ := foldedBrownianSpatialExit B x d T ω
  let Y (u : ℝ) := foldedBrownianTimeChangedPath B x A T u ω
  have hσT : σ ≤ T := foldedBrownianSpatialExit_le B x d T ω
  have hσHit : σ < T := hn
  have hσEq := foldedBrownianUncappedSpatialExit_eq_of_cap_hit ω hn
  have hκ : foldedBrownianPhysicalExit B x d A ω = A ω σ := by
    rw [foldedBrownianPhysicalExit,hσEq,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hY (u : ℝ) : foldedBrownianStoppedPath B x d A u ω = Y (min u (A ω σ)) :=
    (foldedBrownianStoppedPath_eq_of_cap_hit A ω hn u).trans
      (foldedBrownianStoppedStage_eq_timeChanged_min B x d A T ω hMon u)
  have hκ0 : 0 ≤ A ω σ := hA0 ω ▸ hMon.monotone (show 0 ≤ σ from bot_le)
  have hκT : A ω σ ≤ A ω T := hMon.monotone hσT
  have hStart : |x + B 0 ω| ≤ d := by simpa only [hB0,add_zero] using hx
  refine ⟨hσEq.trans_ne WithTop.coe_ne_top, ?_, ?_, ?_, hκ ▸ hκ0, ?_, ?_⟩
  · simp_rw [hY]
    exact (foldedBrownianTimeChanged_continuous B x A T ω (hBc ω) (hA0 ω) hMon).comp
      (continuous_id.min continuous_const)
  · dsimp only
    rw [hY,min_eq_left hκ0]
    change |x + B (boundedClosedExitTime (fun t η => (0 : ℝ) - A η t) T ω) ω| = |x|
    have h0 := capped_clock_inverse_eq_of_level A ω hMon (show (0 : ℝ≥0) ≤ T from bot_le) (hA0 ω)
    rw [h0,hB0,add_zero]
  · intro u
    dsimp only
    rw [hY]
    exact foldedBrownianTimeChanged_in_spatialChart B A T ω (hBc ω) hMon hStart (min_le_right _ _)
  · intro u hu
    dsimp only at hu ⊢
    have hu' : A ω σ ≤ u := hκ ▸ hu
    rw [hY,min_eq_right hu']
    exact foldedBrownianTimeChanged_spatialExit_eq_right B A T ω (hBc ω) hMon hStart hσHit
  · intro u hu huκ
    dsimp only at huκ ⊢
    have hlt : u < A ω σ := hκ ▸ huκ
    rw [hY,min_eq_left hlt.le]
    let τ := boundedClosedExitTime (fun t η => u - A η t) T ω
    have ht : A ω τ = u := (capped_clock_inverse_apply_min A ω (hA0 ω) hMon T hu).trans
      (min_eq_left (hlt.le.trans hκT))
    have hτlt : τ < σ := hMon.lt_iff_lt.mp (ht ▸ hlt)
    exact sub_pos.mp (boundedClosedExitTime_before (fun t ω => d - |x + B t ω|) T ω τ hτlt)

end Geometry
end InterlacingDiffusions.Stochastic
