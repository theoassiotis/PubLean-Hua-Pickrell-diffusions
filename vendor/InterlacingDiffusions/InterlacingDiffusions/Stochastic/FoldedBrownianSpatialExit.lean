module

public import InterlacingDiffusions.Stochastic.FoldedBrownianClockNoSojourn
public import LaguerreEvolution.Internal.BrownianSquareCompensation

/-! The artificial interior chart exit of a folded Brownian trajectory has
bounded mean in Brownian time and occurs almost surely. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The literal first upper-chart hit, capped at the old Brownian time. -/
def foldedBrownianSpatialExit {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x d : ℝ)
    (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime (fun t ω => d - |x + B t ω|) T ω

theorem foldedBrownianSpatialExit_le {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x d : ℝ)
    (T : ℝ≥0) (ω : Ω) : foldedBrownianSpatialExit B x d T ω ≤ T :=
  boundedClosedExitTime_le _ _ _

theorem foldedBrownianSpatialExit_isStoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (hBa : StronglyAdapted ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (x d : ℝ) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => (foldedBrownianSpatialExit B x d T ω : WithTop ℝ≥0)) := by
  apply boundedClosedExitTime_isStoppingTime_of_continuous
  · intro t
    apply stronglyMeasurable_const.sub
    exact continuous_abs.comp_stronglyMeasurable (stronglyMeasurable_const.add (hBa t))
  · exact fun ω => continuous_const.sub (continuous_abs.comp (continuous_const.add (hBc ω)))

theorem foldedBrownianSpatialExit_through
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {x d : ℝ} (T : ℝ≥0) (ω : Ω)
    (hBc : Continuous (B · ω)) (hStart : |x + B 0 ω| ≤ d) {r : ℝ≥0}
    (hr : r ≤ foldedBrownianSpatialExit B x d T ω) : |x + B r ω| ≤ d :=
  sub_nonneg.mp (closedExit_sensor_nonneg_through (fun t ω => d - |x + B t ω|) T ω
    (continuous_const.sub (continuous_abs.comp (continuous_const.add hBc))) (sub_nonneg.mpr hStart) r hr)

section ExitLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {x d : ℝ} (hx : |x| ≤ d)

include hB hBa hBc hind hx

theorem foldedBrownianSpatialExit_mean_le (T : ℝ≥0) :
    Integrable (fun ω => (foldedBrownianSpatialExit B x d T ω : ℝ)) P ∧
      (∫ ω, (foldedBrownianSpatialExit B x d T ω : ℝ) ∂P) ≤ (d + |x|)^2 := by
  let τ := foldedBrownianSpatialExit B x d T
  have hτ := foldedBrownianSpatialExit_isStoppingTime ℱ hBa hBc x d T
  have hτT (ω : Ω) : τ ω ≤ T := foldedBrownianSpatialExit_le B x d T ω
  have hDet : StronglyAdapted ℱ (fun t (_ : Ω) => (t : ℝ)) := fun _ => stronglyMeasurable_const
  have hτM : Measurable (fun ω => (τ ω : ℝ)) := by
    have h := stronglyMeasurable_stoppedValue_of_le
      (hDet.isStronglyProgressive_of_continuous fun _ => NNReal.continuous_coe) hτ
      (fun ω => WithTop.coe_le_coe.mpr (hτT ω))
    exact (h.mono (ℱ.le T)).measurable
  have hτI : Integrable (fun ω => (τ ω : ℝ)) P := Integrable.of_bound hτM.aestronglyMeasurable T
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (τ ω).coe_nonneg]; exact hτT ω)
  have hMc : ∀ᵐ ω ∂P, Continuous (brownianSquareCompensation B · ω) :=
    ae_of_all _ fun ω => ((hBc ω).pow 2).sub NNReal.continuous_coe
  obtain ⟨hMi,_,hMean⟩ := continuous_martingale_bounded_stopping_mean ℱ
    (brownianSquareCompensation B) (brownianSquareCompensation_martingale hB.toIsPreBrownianReal ℱ hBa hind)
    hMc τ hτ T hτT
  have hM0 : brownianSquareCompensation B 0 =ᵐ[P] fun _ => 0 := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h
    change B 0 ω = 0 at h
    simp [brownianSquareCompensation,h]
  have hJ : Integrable (fun ω => B (τ ω) ω ^ 2) P := (hMi.add hτI).congr
    (ae_of_all _ fun ω => by dsimp [brownianSquareCompensation]; ring)
  have he := integral_sub hJ hτI
  change (∫ ω, brownianSquareCompensation B (τ ω) ω ∂P) = _ at he
  rw [hMean,integral_congr_ae hM0,integral_zero] at he
  have hBound : ∀ᵐ ω ∂P, B (τ ω) ω ^ 2 ≤ (d + |x|)^2 := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    change B 0 ω = 0 at h0
    have hStart : |x + B 0 ω| ≤ d := by simpa only [h0,add_zero] using hx
    have hThrough := foldedBrownianSpatialExit_through T ω (hBc ω) hStart (show τ ω ≤ τ ω from le_rfl)
    have hAbs : |B (τ ω) ω| ≤ d + |x| := calc
      _ = |(x + B (τ ω) ω) - x| := by ring_nf
      _ ≤ |x + B (τ ω) ω| + |x| := by simpa [sub_eq_add_neg] using abs_add_le (x + B (τ ω) ω) (-x)
      _ ≤ _ := add_le_add_left hThrough _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  have hb := integral_mono_ae hJ (integrable_const ((d + |x|)^2)) hBound
  have hb' : (∫ ω, B (τ ω) ω ^ 2 ∂P) ≤ (d + |x|)^2 := by simpa using hb
  refine ⟨hτI,?_⟩
  change (∫ ω, (τ ω : ℝ) ∂P) ≤ (d + |x|)^2
  linarith only [he,hb']

theorem foldedBrownianSpatialExit_ae_lt_cap :
    ∀ᵐ ω ∂P, ∃ n : ℕ, foldedBrownianSpatialExit B x d (n : ℝ≥0) ω < n := by
  let D := {ω | ¬ ∃ n : ℕ, foldedBrownianSpatialExit B x d (n : ℝ≥0) ω < n}
  have hZeroReal : P.real D = 0 := by
    by_contra! hne
    have hp : 0 < P.real D := lt_of_le_of_ne ENNReal.toReal_nonneg hne.symm
    obtain ⟨n,hn⟩ := exists_nat_gt ((d + |x|)^2 / P.real D)
    have hbig := (div_lt_iff₀ hp).mp hn
    let τ := foldedBrownianSpatialExit B x d (n : ℝ≥0)
    obtain ⟨hi,hMean⟩ := foldedBrownianSpatialExit_mean_le hB ℱ hBa hBc hind hx (n : ℝ≥0)
    have hd : D ⊆ {ω | (n : ℝ) ≤ (τ ω : ℝ)} := fun ω hw => by
      change ¬ ∃ n : ℕ, foldedBrownianSpatialExit B x d (n : ℝ≥0) ω < n at hw
      exact_mod_cast le_of_not_gt (fun h => hw ⟨n,h⟩)
    have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (τ ω).coe_nonneg) hi (n : ℝ)
    have hLe := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hd) (Nat.cast_nonneg n)).trans (hM.trans hMean)
    exact (not_lt_of_ge hLe) hbig
  have hZero : P D = 0 := by
    exact ((ENNReal.toReal_eq_zero_iff (P D)).mp hZeroReal).resolve_right (measure_ne_top P D)
  exact ae_iff.mpr hZero

end ExitLaw
end InterlacingDiffusions.Stochastic
