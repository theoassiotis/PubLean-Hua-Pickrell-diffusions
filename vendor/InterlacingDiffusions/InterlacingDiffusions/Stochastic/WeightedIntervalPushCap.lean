module

public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-! Genuine stopping times that cap the individual pushes on a fixed chart
prefix and eventually agree with that prefix on each path. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- A continuous adapted version of the sum of the two actual regulators
provides increasing caps that are eventually inactive, path by path. The
version is only required to agree through the given stop. -/
theorem exists_stoppedRegulatorPair_caps
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ}
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL0 : ∀ᵐ ω ∂P, kL ω 0 = 0) (hkU0 : ∀ᵐ ω ∂P, kU ω 0 = 0)
    (f : ℝ≥0 → Ω → ℝ) (hfa : StronglyAdapted ℱ f)
    (hfc : ∀ ω, Continuous (fun t => f t ω))
    (hf : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, f t ω = kL ω t + kU ω t) :
    ∃ σ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime ℱ (fun ω => (σ n ω : WithTop ℝ≥0))) ∧
      (∀ n ω, σ n ω ≤ ρ ω) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, σ n ω = ρ ω) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ σ n ω,
        kL ω t ≤ (n : ℝ) + 1 ∧ kU ω t ≤ (n : ℝ) + 1 := by
  let g (n : ℕ) (t : ℝ≥0) (ω : Ω) := (n : ℝ) + 1 - f t ω
  let τ (n : ℕ) (ω : Ω) := boundedClosedExitTime (g n) T ω
  let σ (n : ℕ) (ω : Ω) := min (ρ ω) (τ n ω)
  have hga (n : ℕ) : StronglyAdapted ℱ (g n) := fun t =>
    stronglyMeasurable_const.sub (hfa t)
  have hgc (n : ℕ) (ω : Ω) : Continuous (fun t => g n t ω) :=
    continuous_const.sub (hfc ω)
  have hτ (n : ℕ) : IsStoppingTime ℱ (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ (g n) (hga n) (hgc n) T
  refine ⟨σ,fun n => ?_,fun _ _ => min_le_left _ _,?_,?_⟩
  · simpa only [σ,WithTop.coe_min] using hρ.min (hτ n)
  · filter_upwards [hf] with ω hω
    obtain ⟨N,hN⟩ := exists_nat_ge (kL ω (ρ ω) + kU ω (ρ ω))
    filter_upwards [eventually_ge_atTop N] with n hn
    apply min_eq_left
    by_contra h
    have hτLt : τ n ω < ρ ω := lt_of_not_ge h
    have htouch : g n (τ n ω) ω ≤ 0 :=
      boundedClosedExitTime_touch (g n) T ω (hgc n ω) (hτLt.trans_le (hρT ω))
    have hsum := add_le_add ((kL ω).mono hτLt.le) ((kU ω).mono hτLt.le)
    have hM : kL ω (ρ ω) + kU ω (ρ ω) ≤ (n : ℝ) :=
      hN.trans (Nat.cast_le.mpr hn)
    dsimp only [g] at htouch
    rw [hω _ hτLt.le] at htouch
    linarith only [htouch,hsum,hM]
  · intro n
    filter_upwards [hf,hkL0,hkU0] with ω hω hLω hUω t ht
    have hL : 0 ≤ kL ω t := hLω ▸ (kL ω).mono zero_le
    have hU : 0 ≤ kU ω t := hUω ▸ (kU ω).mono zero_le
    have hinit : 0 ≤ g n 0 ω := by
      dsimp only [g]
      simp only [hω 0 zero_le,hLω,hUω,add_zero,sub_zero]
      positivity
    have hNN := closedExit_sensor_nonneg_through (g n) T ω (hgc n ω) hinit t
      (ht.trans (min_le_right _ _))
    dsimp only [g] at hNN
    rw [hω t (ht.trans (min_le_left _ _))] at hNN
    constructor <;> linarith only [hNN,hL,hU]

/-- A continuous positive chart observation admits deterministic
lower bounds on shorter genuine stops. Each shorter stop eventually agrees
with the original prefix for each path that stays strictly positive. -/
theorem exists_positivePrefix_caps
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    (u : ℝ≥0 → Ω → ℝ) (hua : StronglyAdapted ℱ u)
    (huc : ∀ ω, Continuous (fun t => u t ω))
    (ε : ℝ) (hε : 0 < ε) (hInit : ∀ᵐ ω ∂P, ε ≤ u 0 ω)
    (hPos : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 < u t ω) :
    ∃ σ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime ℱ (fun ω => (σ n ω : WithTop ℝ≥0))) ∧
      (∀ n ω, σ n ω ≤ ρ ω) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, σ n ω = ρ ω) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ σ n ω, ε / ((n : ℝ) + 1) ≤ u t ω := by
  let d (n : ℕ) : ℝ := ε / ((n : ℝ) + 1)
  let g (n : ℕ) (t : ℝ≥0) (ω : Ω) := u t ω - d n
  let τ (n : ℕ) (ω : Ω) := boundedClosedExitTime (g n) T ω
  let σ (n : ℕ) (ω : Ω) := min (ρ ω) (τ n ω)
  have hga (n : ℕ) : StronglyAdapted ℱ (g n) := fun t =>
    (hua t).sub stronglyMeasurable_const
  have hgc (n : ℕ) (ω : Ω) : Continuous (fun t => g n t ω) :=
    (huc ω).sub continuous_const
  have hτ (n : ℕ) : IsStoppingTime ℱ (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ (g n) (hga n) (hgc n) T
  refine ⟨σ,fun n => ?_,fun _ _ => min_le_left _ _,?_,?_⟩
  · simpa only [σ,WithTop.coe_min] using hρ.min (hτ n)
  · filter_upwards [hPos] with ω hω
    obtain ⟨s,hs,hMin⟩ := (isCompact_Icc (α := ℝ≥0)).exists_isMinOn
      (nonempty_Icc.mpr (zero_le (a := ρ ω))) (huc ω).continuousOn
    have hm := hω s hs.2
    obtain ⟨N,hN⟩ := exists_nat_ge (ε / u s ω)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd : d n < u s ω := by
      apply (div_lt_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).2
      have hN' := (div_le_iff₀ hm).1 (hN.trans (Nat.cast_le.mpr hn))
      nlinarith only [hm,hN']
    apply min_eq_left
    by_contra h
    have hτLt : τ n ω < ρ ω := lt_of_not_ge h
    have htouch : g n (τ n ω) ω ≤ 0 :=
      boundedClosedExitTime_touch (g n) T ω (hgc n ω) (hτLt.trans_le (hρT ω))
    have hObs := (isMinOn_iff.mp hMin) _ ⟨zero_le,hτLt.le⟩
    exact (not_le_of_gt (hd.trans_le hObs)) (sub_nonpos.mp htouch)
  · intro n
    filter_upwards [hInit] with ω hω t ht
    have hd : d n ≤ ε := div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hinit : 0 ≤ g n 0 ω := sub_nonneg.mpr (hd.trans hω)
    exact sub_nonneg.mp (closedExit_sensor_nonneg_through (g n) T ω (hgc n ω) hinit t
      (ht.trans (min_le_right _ _)))

end InterlacingDiffusions.Stochastic
