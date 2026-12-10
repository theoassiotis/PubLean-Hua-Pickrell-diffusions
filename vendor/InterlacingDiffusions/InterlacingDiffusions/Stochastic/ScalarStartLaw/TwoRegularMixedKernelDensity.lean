module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactMixedSurvivalEstimate
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDominatedKernelDensity

/-! Actual scalar mixed reflecting and absorbing densities and their
positive-time time jets. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "c" => (l+u)/2
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) c 1

include G hWall hlu in
theorem exists_mixedKernelSpeedEnvelope :
    ∃ M : ℝ≥0 → ℝ≥0, ∀ t, 0 < t → ∀ x : ℝ, κ t x ≤ (M t : ℝ≥0∞) • ν := by
  classical
  have hM (t : ℝ≥0) (ht : 0 < t) :=
    F.exists_mixed_realTimeKernel_le_smul_speed_on_timeSlab G hWall hlu hNull R D L hb hρ hNoise t t ht
  refine ⟨fun t => if ht : 0 < t then (hM t ht).choose.toNNReal else 0,?_⟩
  intro t ht x
  have hh := (hM t ht).choose_spec
  simpa only [dite_eq_left ht,ENNReal.coe_toNNReal hh.1.ne] using hh.2 t ⟨le_rfl,le_rfl⟩ x

local notation "bound" =>
  (exists_mixedKernelSpeedEnvelope F G hWall hlu hNull R D L hb hρ hNoise).choose
local notation "bound_spec" =>
  (exists_mixedKernelSpeedEnvelope F G hWall hlu hNull R D L hb hρ hNoise).choose_spec

include G hWall hlu in
/-- The literal speed density of the original killed mixed scalar law
on a finite interval. Its value is obtained from two half-time Riesz
evaluations of the same process. -/
def actualFiniteMixedRelativeDensity (t : ℝ≥0) (x y : ℝ) : ℝ :=
  letI := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  F.dominatedRelativeDensity R D hNull L hb hρ hNoise bound bound_spec t x y

local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise

include G hWall hlu in
theorem realTimeKernel_eq_withDensity_actualFiniteMixedRelativeDensity {t : ℝ≥0} (ht : 0 < t)
    (x : ℝ) :
    κ t x = Measure.withDensity ν (fun y => ENNReal.ofReal (d t x y)) := by
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  have hc : c ∈ Ioo l u := ⟨by linarith,by linarith⟩
  exact F.realTimeKernel_eq_withDensity_dominatedRelativeDensity R D hNull L hb hρ hNoise
    hc one_pos bound bound_spec ht x

include G hWall hlu in
theorem actualFiniteMixedRelativeDensity_differentiableAt_time {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => d s.toNNReal x y) t := by
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  have hc : c ∈ Ioo l u := ⟨by linarith,by linarith⟩
  let r := (t/4).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrt : (r : ℝ)+(r : ℝ) < t := by
    rw [Real.coe_toNNReal (t/4) (by positivity)]
    linarith
  exact (F.dominatedRelativeDensity_hasDerivAt_time R D hNull L hb hρ hNoise
    hc one_pos bound bound_spec hr hrt x y).differentiableAt

include G hWall hlu in
theorem actualFiniteMixedRelativeDensity_time_tendsto_zero_of_mass {t : ℝ} (ht : 0 < t)
    (g : Filter ℝ) (hMass : ∀ r : ℝ≥0, 0 < r → Tendsto (fun x => (κ r x).real univ) g (𝓝 0))
    (y : ℝ) :
    Tendsto (fun x => deriv (fun s : ℝ => d s.toNNReal x y) t) g (𝓝 0) := by
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A
  have hc : c ∈ Ioo l u := ⟨by linarith,by linarith⟩
  let r := (t/4).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrt : (r : ℝ)+(r : ℝ) < t := by
    rw [Real.coe_toNNReal (t/4) (by positivity)]
    linarith
  exact F.dominatedRelativeDensity_time_tendsto_zero_of_mass R D hNull L hb hρ hNoise
    hc one_pos bound bound_spec hr hrt g (hMass r hr) y

include G hWall hlu in
/-- For the actual mixed coefficients the time jet vanishes at the
physical absorbing wall, for either orientation. -/
theorem actualFiniteMixedRelativeDensity_time_tendsto_zero_at_absorbing {t : ℝ} (ht : 0 < t)
    (y : ℝ) :
    Tendsto (fun x => deriv (fun s : ℝ => d s.toNNReal x y) t)
      (𝓝[Ioo l u] (if isLower then u else l)) (𝓝 0) :=
  F.actualFiniteMixedRelativeDensity_time_tendsto_zero_of_mass G hWall hlu hNull R D L hb hρ hNoise
    ht _ (fun _ hr => F.mixed_realTimeKernel_mass_tendsto_zero_at_absorbing
      G hWall hlu hNull R D L hb hρ hNoise hr) y


end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
