module

public import InterlacingDiffusions.Stochastic.FoldedBrownianStoppingInverse
public import InterlacingDiffusions.Stochastic.FellerClockSubstitution

/-! The actual capped folded-clock inverse transports integrals along each
Brownian path to integrals along that same time-changed path. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

theorem capped_clock_inverse_monotone
    {Ω : Type*} (A : Ω → C(ℝ≥0,ℝ)) (ω : Ω) (T : ℝ≥0) :
    Monotone (fun u : ℝ => boundedClosedExitTime (fun t ω => u - A ω t) T ω) := by
  intro u v huv
  by_contra! h
  have hv := boundedClosedExitTime_touch (fun t ω => v - A ω t) T ω
    (continuous_const.sub (A ω).continuous)
    (h.trans_le (boundedClosedExitTime_le (fun t ω => u - A ω t) T ω))
  have hu := boundedClosedExitTime_before (fun t ω => u - A ω t) T ω _ h
  linarith

theorem capped_clock_inverse_apply_min {Ω : Type*} (A : Ω → C(ℝ≥0,ℝ)) (ω : Ω)
    (hA0 : A ω 0 = 0) (hA : StrictMono (A ω)) (T : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    A ω (boundedClosedExitTime (fun t ω => u - A ω t) T ω) = min u (A ω T) := by
  by_cases ht : u ≤ A ω T
  · have hM : MonotoneOn (A ω) (Icc 0 T) := hA.monotone.monotoneOn _
    have hu' : u ∈ (A ω) '' Icc 0 T := by
      rw [(A ω).continuous.continuousOn.image_Icc_of_monotoneOn (show (0 : ℝ≥0) ≤ T from bot_le) hM,hA0]
      exact ⟨hu,ht⟩
    obtain ⟨t, htm, htu⟩ := hu'
    rw [capped_clock_inverse_eq_of_level A ω hA htm.2 htu,htu,min_eq_left ht]
  · have hT' : boundedClosedExitTime (fun t ω => u - A ω t) T ω = T := by
      apply le_antisymm (boundedClosedExitTime_le _ _ _)
      by_contra! hm
      have hh := boundedClosedExitTime_touch (fun t ω => u - A ω t) T ω
        (continuous_const.sub (A ω).continuous) hm
      exact ht ((sub_nonpos.mp hh).trans (hA hm).le)
    rw [hT',min_eq_right (le_of_not_ge ht)]

/-- The Brownian-time function `g` may already include a generator factor. Its
physical-time counterpart divides by the actual positive clock density. -/
theorem integral_foldedBrownian_oldTime_eq_inverseClock
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {x : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (A : Ω → C(ℝ≥0,ℝ)) (ω : Ω)
    (hBc : Continuous (B · ω)) (hA : StrictMono (A ω))
    (hAgree : ∀ t, A ω t = foldedBrownianClock B x f t ω)
    {S T : ℝ≥0} (hST : S ≤ T)
    (hInt : IntegrableOn (fun r : ℝ => f |x + B r.toNNReal ω|) (Ioc 0 (S : ℝ)))
    {g : ℝ → ℝ} (hg : Measurable g) :
    let C (u : ℝ) : ℝ := (boundedClosedExitTime (fun t ω => u - A ω t) T ω : ℝ≥0)
    (∫ u in Ioc 0 (A ω S), g (C u) / f |x + B (C u).toNNReal ω|) =
      ∫ r in Ioc 0 (S : ℝ), g r := by
  intro C
  let A' (r : ℝ) := A ω r.toNNReal
  let w (r : ℝ) := f |x + B r.toNNReal ω|
  have hCMon : Monotone C := fun _ _ h => NNReal.coe_le_coe.mpr (capped_clock_inverse_monotone A ω T h)
  have hCont : Continuous A' := (A ω).continuous.comp continuous_real_toNNReal
  have hMono : StrictMonoOn A' (Icc 0 (S : ℝ)) := by
    intro r hr s _hrs hrs
    exact hA ((Real.toNNReal_lt_toNNReal_iff (hr.1.trans_lt hrs)).mpr hrs)
  have hA0 : A' 0 = 0 := by simpa only [A',Real.toNNReal_zero,hAgree] using foldedBrownianClock_zero B x f ω
  have hInv : ∀ r ∈ Ioc 0 (S : ℝ), C (A' r) = r := by
    intro r hr
    have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hST)
    have he := capped_clock_inverse_eq_of_level A ω hA hrT (u := A' r) rfl
    dsimp only [C]
    rw [he,Real.coe_toNNReal _ hr.1.le]
  have hw : Measurable w := hf.comp (continuous_abs.measurable.comp (measurable_const.add
    (hBc.measurable.comp measurable_real_toNNReal)))
  have hClock : ∀ t ∈ Icc 0 (S : ℝ), A' t = ∫ r in Ioc 0 t, w r := by
    intro t ht
    dsimp only [A']
    rw [hAgree,foldedBrownianClock,Real.coe_toNNReal _ ht.1]
  have he := integral_clock_inverse_eq_integral S.coe_nonneg hCont hMono hA0 hCMon.measurable hInv
    hw (fun z => hfpos _) hInt hClock hg
  simpa only [A',Real.toNNReal_coe] using he

end InterlacingDiffusions.Stochastic
