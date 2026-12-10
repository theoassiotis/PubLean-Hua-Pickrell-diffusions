module

public import InterlacingDiffusions.Stochastic.FoldedBrownianStoppedDynkin

/-! The exact gradient-zero folded Brownian test transports to the physical
clock, including at the physical clock of any bounded spatial stopping time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

section BrownianClock

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (x : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfint : Integrable f volume)
    (A : Ω → C(ℝ≥0,ℝ))
    (hA : ∀ᵐ ω ∂P, (∀ t, A ω t = foldedBrownianClock B x f t ω) ∧ StrictMono (A ω))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hEven : Function.Even g) (C₀ C₁ C₂ : ℝ≥0)
    (h₀ : ∀ z, ‖g z‖ ≤ (C₀ : ℝ)) (h₁ : ∀ z, ‖deriv g z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖iteratedDeriv 2 g z‖ ≤ (C₂ : ℝ))

/-- Fold the Brownian path and evaluate it at the literal capped inverse. -/
def foldedBrownianTimeChangedPath {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (A : Ω → C(ℝ≥0,ℝ)) (T : ℝ≥0)
    (u : ℝ) (ω : Ω) : ℝ :=
  |x + B (boundedClosedExitTime (fun t ω => u - A ω t) T ω) ω|

include hB hBa hBc hind hf hfpos hfint hA hg hEven h₀ h₁ h₂

/-- The generator in the new clock is `g'' / (2 f)`. Here `ρ` is any
original Brownian stopping time bounded by the inverse's construction cap. -/
theorem foldedBrownianTimeChanged_stopped_dynkin
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) :
    let Z := foldedBrownianTimeChangedPath B x A T
    Integrable (fun ω => g (Z (A ω (ρ ω)) ω)) P ∧
      Integrable (fun ω => ∫ u in Ioc (0 : ℝ) (A ω (ρ ω)),
        ((1 / 2 : ℝ) * iteratedDeriv 2 g (Z u ω)) / f (Z u ω)) P ∧
      (∫ ω, g (Z (A ω (ρ ω)) ω) ∂P) - g |x| =
        ∫ ω, (∫ u in Ioc (0 : ℝ) (A ω (ρ ω)),
          ((1 / 2 : ℝ) * iteratedDeriv 2 g (Z u ω)) / f (Z u ω)) ∂P := by
  intro Z
  obtain ⟨hGi,hDi,hEq⟩ := foldedBrownian_stopped_dynkin hB ℱ hBa hBc hind x hg hEven C₀ C₁ C₂
    h₀ h₁ h₂ ρ hρ T hρT
  have hBm : Measurable (uncurry B) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hBc
      (fun t => (hBa t).mono (ℱ.le t))).measurable
  have hInt := foldedBrownian_integrableOn_ae hB hBm x hf (fun z => (hfpos z).le) hfint
  have hObserv : (fun ω => g (Z (A ω (ρ ω)) ω)) =ᵐ[P] (fun ω => g |x + B (ρ ω) ω|) := by
    filter_upwards [hA] with ω hω
    dsimp only [Z,foldedBrownianTimeChangedPath]
    rw [capped_clock_inverse_eq_of_level A ω hω.2 (hρT ω) rfl]
  have hOcc : (fun ω => ∫ u in Ioc (0 : ℝ) (A ω (ρ ω)),
      ((1 / 2 : ℝ) * iteratedDeriv 2 g (Z u ω)) / f (Z u ω)) =ᵐ[P]
      (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        (1 / 2 : ℝ) * iteratedDeriv 2 g |x + B r.toNNReal ω|) := by
    filter_upwards [hA,hInt] with ω hω hi
    let G (r : ℝ) := (1 / 2 : ℝ) * iteratedDeriv 2 g |x + B r.toNNReal ω|
    have hG : Measurable G := measurable_const.mul ((hg.continuous_iteratedDeriv' 2).measurable.comp
      (continuous_abs.measurable.comp (measurable_const.add ((hBc ω).measurable.comp measurable_real_toNNReal))))
    have he := integral_foldedBrownian_oldTime_eq_inverseClock hf hfpos A ω (hBc ω) hω.2 hω.1
      (hρT ω) (hi (ρ ω : ℝ) (ρ ω).coe_nonneg) hG
    simpa only [G,Z,foldedBrownianTimeChangedPath,Real.toNNReal_coe] using he
  exact ⟨hGi.congr hObserv.symm,hDi.congr hOcc.symm,by
    rw [integral_congr_ae hObserv,integral_congr_ae hOcc]
    exact hEq⟩

/-- Stop at a deterministic physical time or at the physical image of a
bounded Brownian stopping time, whichever is earlier. -/
theorem foldedBrownianTimeChanged_dynkin_until_stopping
    (hStopping : ∀ (u : ℝ) (T : ℝ≥0), IsStoppingTime ℱ (fun ω =>
      (boundedClosedExitTime (fun t ω => u - A ω t) T ω : WithTop ℝ≥0)))
    (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hσT : ∀ ω, σ ω ≤ T) (u : ℝ) (hu : 0 ≤ u) :
    let Z := foldedBrownianTimeChangedPath B x A T
    let V ω := min u (A ω (σ ω))
    Integrable (fun ω => g (Z (V ω) ω)) P ∧
      Integrable (fun ω => ∫ v in Ioc (0 : ℝ) (V ω),
        ((1 / 2 : ℝ) * iteratedDeriv 2 g (Z v ω)) / f (Z v ω)) P ∧
      (∫ ω, g (Z (V ω) ω) ∂P) - g |x| =
        ∫ ω, (∫ v in Ioc (0 : ℝ) (V ω),
          ((1 / 2 : ℝ) * iteratedDeriv 2 g (Z v ω)) / f (Z v ω)) ∂P := by
  intro Z V
  let τ (u : ℝ) (ω : Ω) := boundedClosedExitTime (fun t ω => u - A ω t) T ω
  let ρ ω := min (τ u ω) (σ ω)
  have hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)) := by
    simpa only [ρ,τ,WithTop.coe_min] using (hStopping u T).min hσ
  have hρT : ∀ ω, ρ ω ≤ T := fun ω => (min_le_right _ _).trans (hσT ω)
  have ht : (fun ω => A ω (ρ ω)) =ᵐ[P] V := by
    filter_upwards [hA] with ω hω
    have hMon : Monotone (fun z => τ z ω) := capped_clock_inverse_monotone A ω T
    have hσ' : τ (A ω (σ ω)) ω = σ ω := capped_clock_inverse_eq_of_level A ω hω.2 (hσT ω) rfl
    have hEq : ρ ω = τ (V ω) ω := by
      dsimp only [ρ,V]
      rw [hMon.map_min,hσ']
    have hA0 : A ω 0 = 0 := (hω.1 0).trans (foldedBrownianClock_zero B x f ω)
    have hV0 : 0 ≤ V ω := le_min hu (hA0 ▸ hω.2.monotone (show 0 ≤ σ ω from bot_le))
    have hVT : V ω ≤ A ω T := (min_le_right _ _).trans (hω.2.monotone (hσT ω))
    rw [hEq]
    exact (capped_clock_inverse_apply_min A ω hA0 hω.2 T hV0).trans (min_eq_left hVT)
  obtain ⟨hI,hD,hEq⟩ := foldedBrownianTimeChanged_stopped_dynkin hB ℱ hBa hBc hind x hf hfpos hfint A hA
    hg hEven C₀ C₁ C₂ h₀ h₁ h₂ ρ hρ T hρT
  have ho : (fun ω => g (Z (A ω (ρ ω)) ω)) =ᵐ[P] (fun ω => g (Z (V ω) ω)) :=
    ht.mono fun ω h => by dsimp only at h ⊢; rw [h]
  have hd : (fun ω => ∫ v in Ioc (0 : ℝ) (A ω (ρ ω)),
      ((1 / 2 : ℝ) * iteratedDeriv 2 g (Z v ω)) / f (Z v ω)) =ᵐ[P]
      (fun ω => ∫ v in Ioc (0 : ℝ) (V ω),
        ((1 / 2 : ℝ) * iteratedDeriv 2 g (Z v ω)) / f (Z v ω)) :=
    ht.mono fun ω h => by dsimp only at h ⊢; rw [h]
  exact ⟨hI.congr ho,hD.congr hd,by rw [← integral_congr_ae ho,← integral_congr_ae hd]; exact hEq⟩

end BrownianClock
end InterlacingDiffusions.Stochastic
