module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensitySmallTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows

/-! The first terminal derivative inherits the compact and separated
small-time estimates by actual pointwise speed symmetry. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k
local notation "mhat" => scalarScaleDensity a b c k
local notation "CEntry" =>
  (fun (t : ℝ≥0) (x y : ℝ) => scalarBlockCEntry a b c k
    (fun (s z : ℝ) => p (Real.toNNReal s) z y) (t : ℝ) x)

/-- Differentiate the terminal coordinate by differentiating the actual
speed-symmetry equality on the open state interval. -/
theorem actualLifetimeRegularDensity_terminalDeriv_eq_startDeriv
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    deriv (p t x.val) y.val =
      (deriv m y.val / m x.val) * p t y.val x.val -
        (m y.val * mhat y.val / m x.val) * CEntry t y.val x.val := by
  have hP := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  have hmx : m x.val ≠ 0 := (R.speedDensity_pos hk x.prop).ne'
  have hmy : mhat y.val ≠ 0 := (scalarScaleDensity_pos a b c hk y.val).ne'
  have hs : p t x.val =ᶠ[𝓝 y.val] fun z => m z * p t z x.val / m x.val := by
    filter_upwards [R.isOpen.mem_nhds y.prop] with z hz
    exact (eq_div_iff hmx).mpr (by rw [mul_comm]; exact hP.2.2.2 x ⟨z,hz⟩)
  have hM := (R.hasDerivAt_speedDensity hc y.prop hk).differentiableAt.hasDerivAt
  have hd := ((hM.mul
    (actualLifetimeRegularDensity_differentiableAt_start F R hNull hc hk ht
      y.prop x).hasDerivAt).div_const (m x.val)).deriv
  change deriv (fun z => m z * p t z x.val / m x.val) y.val =
    (deriv m y.val * p t y.val x.val +
      m y.val * deriv (fun z => p t z x.val) y.val) / m x.val at hd
  rw [hs.deriv_eq,hd]
  simp only [scalarBlockCEntry,Real.toNNReal_coe]
  field_simp [hmx,hmy]
  ring

/-- The first terminal derivative is uniformly bounded by an inverse
power of time on an interior compact chart, and by every positive
power when the source and terminal coordinates are separated. -/
theorem actualLifetimeRegularDensity_terminalDeriv_local_separated_small_time_bounds
    {l v w r ε : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r)
    (hJ : Icc l r ⊆ I) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (x y : I), x.val ∈ Icc v w → y.val ∈ Icc v w →
        |deriv (p t x.val) y.val| ≤ M/(t:ℝ)^2 ∧
        (ε ≤ |y.val-x.val| → ∀ n, |deriv (p t x.val) y.val| ≤ C n*(t:ℝ)^n) := by
  obtain ⟨M,hM,C,hC,hBound⟩ := actualLifetimeRegularDensity_local_separated_small_time_bounds
    F R hNull hc hk hlv hvw hwr hJ hε
  have hK : Icc v w ⊆ I := (Icc_subset_Icc hlv.le hwr.le).trans hJ
  have hDer : ContinuousOn (deriv m) I := by
    have ha := R.diffusion.continuousOn_deriv_of_isOpen R.isOpen le_rfl
    have he := (((ha.sub R.drift).div R.diffusion.continuousOn
      (fun z hz => (R.positive z hz).ne')).neg).mul (R.speedDensity_continuousOn hc hk)
    exact he.congr fun z hz => (R.hasDerivAt_speedDensity hc hz hk).deriv
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hDer.mono hK)
  obtain ⟨B₀,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((R.speedDensity_continuousOn hc hk).mul (R.scaleDensity_continuousOn hc k)).mono hK)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((R.speedDensity_continuousOn hc hk).inv₀
      (fun z hz => (R.speedDensity_pos hk hz).ne')).mono hK)
  let A₀ := max A 0
  let B₁ := max B₀ 0
  let D₀ := max D 0
  have hA₀ : 0 ≤ A₀ := le_max_right _ _
  have hB₁ : 0 ≤ B₁ := le_max_right _ _
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  let K := (A₀+B₁)*D₀
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K*M,mul_nonneg hK₀ hM,fun n => K*C n,fun n => mul_nonneg hK₀ (hC n),?_⟩
  intro t ht ht₁ x y hx hy
  have hEstimate (L : ℝ) (hp : |p t y.val x.val| ≤ L)
      (hq : |CEntry t y.val x.val| ≤ L) :
      |deriv (p t x.val) y.val| ≤ K*L := by
    rw [actualLifetimeRegularDensity_terminalDeriv_eq_startDeriv F R hNull hc hk ht x y]
    refine (abs_sub _ _).trans ?_
    have hDx := hD x.val hx
    change ‖(m x.val)⁻¹‖ ≤ D at hDx
    have hBy := hB y.val hy
    change ‖m y.val * mhat y.val‖ ≤ B₀ at hBy
    have h₁ : |deriv m y.val / m x.val| ≤ A₀*D₀ := by
      rw [div_eq_mul_inv,abs_mul]
      simpa only [Real.norm_eq_abs,A₀,B₁,D₀] using
        mul_le_mul ((hA _ hy).trans (le_max_left A 0))
          (hDx.trans (le_max_left D 0)) (norm_nonneg _) hA₀
    have h₂ : |m y.val * mhat y.val / m x.val| ≤ B₁*D₀ := by
      rw [div_eq_mul_inv,abs_mul]
      simpa only [Real.norm_eq_abs,A₀,B₁,D₀] using
        mul_le_mul (hBy.trans (le_max_left B₀ 0))
          (hDx.trans (le_max_left D 0)) (norm_nonneg _) hB₁
    have h₃ := mul_le_mul h₁ hp (abs_nonneg _) (mul_nonneg hA₀ hD₀)
    have h₄ := mul_le_mul h₂ hq (abs_nonneg _) (mul_nonneg hB₁ hD₀)
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (A₀*D₀)*L + (B₁*D₀)*L := add_le_add h₃ h₄
      _ = K*L := by dsimp [K]; ring
  obtain ⟨hp,hq,hSep⟩ := hBound t ht ht₁ y x hy hx
  refine ⟨(hEstimate _ hp hq).trans_eq (by ring),?_⟩
  intro h n
  have hh := hSep (by simpa only [abs_sub_comm] using h) n
  exact (hEstimate _ hh.1 hh.2).trans_eq (by ring)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
