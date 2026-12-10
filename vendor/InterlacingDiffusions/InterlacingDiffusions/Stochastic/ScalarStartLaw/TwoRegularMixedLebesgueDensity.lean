module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelNeumann

/-! The actual mixed Lebesgue density and its physical traces. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology InnerProductSpace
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
local notation "mid" => (l+u)/2
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) mid 1


local notation "finiteSpeed" => (ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A)

local notation "bound" =>
  (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose
local notation "bound_spec" =>
  (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose_spec
local notation "q" => (letI : IsFiniteMeasure ν := finiteSpeed; F.dominatedRieszRow R D hNull L hb hρ hNoise bound bound_spec)
local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "hc" => (show mid ∈ Ioo l u from ⟨by linarith,by linarith⟩)

include G hWall hlu in
/-- The Lebesgue density uses the literal original terminal speed. -/
def actualFiniteMixedDensity (t : ℝ≥0) (x y : ℝ) : ℝ :=
  scalarSpeedDensity a b mid 1 y * d t x y

local notation "p" => F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise

include G hWall hlu in
theorem realTimeKernel_eq_withDensity_actualFiniteMixedDensity {t : ℝ≥0} (ht : 0 < t)
    (x : ℝ) :
    κ t x = (volume.restrict (Ioo l u)).withDensity (fun y => ENNReal.ofReal (p t x y)) := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  let w := scalarSpeedDensity A.diffusion A.drift mid 1
  have hw : Continuous w :=
    continuousOn_univ.mp (A.regular.speedDensity_continuousOn (mem_univ mid) one_pos)
  obtain ⟨v,hv,hV,_,_,_⟩ := F.actualFiniteMixedRelativeDensity_exists_neumann
    G hWall hlu hNull R D L hb hρ hNoise (NNReal.coe_pos.mpr ht) x
  have hd : ContinuousOn (d t x) (Ioo l u) := by
    have hSym (y : ℝ) : d t x y = d t y x := halfTimeRieszDensity_symm ν (q (t/2)) x y
    apply (hv.continuousOn.mono (show Ioo l u ⊆ Ioo (l-1) (u+1) by
      intro y hy
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩)).congr
    intro y hy
    rw [hSym]
    simpa only [Real.toNNReal_coe] using hV (Ioo_subset_Icc_self hy)
  rw [F.realTimeKernel_eq_withDensity_actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise ht x,
    ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_eq_restrict_withDensity hlu A,
    ← withDensity_mul₀ hw.measurable.ennreal_ofReal.aemeasurable
      (hd.aemeasurable measurableSet_Ioo).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
  have hci : mid ∈ Icc l u := Ioo_subset_Icc_self (hc : mid ∈ Ioo l u)
  have hwEq : w y = scalarSpeedDensity a b mid 1 y := by
    rw [show w y = scalarSpeedDensity A.diffusion A.drift mid 1 y from rfl,
      scalarSpeedDensity,scalarSpeedDensity,A.diffusion_eq (Ioo_subset_Icc_self hy),
      A.scaleDensity_eq hci (Ioo_subset_Icc_self hy) 1]
  change ENNReal.ofReal (w y) * ENNReal.ofReal (d t x y) =
    ENNReal.ofReal (scalarSpeedDensity a b mid 1 y * d t x y)
  rw [hwEq,ENNReal.ofReal_mul (R.speedDensity_pos (show (0:ℝ) < 1 by norm_num) hy).le]

include G hWall hlu in
theorem actualFiniteMixedDensity_time_tendsto_zero_at_absorbing {t : ℝ} (ht : 0 < t)
    (y : ℝ) :
    Tendsto (fun x => deriv (fun s : ℝ => p s.toNNReal x y) t)
      (𝓝[Ioo l u] (if isLower then u else l)) (𝓝 0) := by
  have h := (F.actualFiniteMixedRelativeDensity_time_tendsto_zero_at_absorbing
    G hWall hlu hNull R D L hb hρ hNoise ht y).const_mul (scalarSpeedDensity a b mid 1 y)
  rw [mul_zero] at h
  apply h.congr
  intro x
  exact ((F.actualFiniteMixedRelativeDensity_differentiableAt_time G hWall hlu hNull R D L hb hρ hNoise
    ht x y).hasDerivAt.const_mul (scalarSpeedDensity a b mid 1 y)).deriv.symm

include G hWall hlu in
/-- Multiplication by the terminal speed preserves the reflecting derivative
in the starting coordinate of the actual Lebesgue density. -/
theorem actualFiniteMixedDensity_hasDerivWithinAt_reflecting {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivWithinAt (fun x => p t.toNNReal x y) 0 (Icc l u) wall := by
  have hd := (F.actualFiniteMixedRelativeDensity_hasDerivWithinAt_reflecting
    G hWall hlu hNull R D L hb hρ hNoise ht y).const_mul (scalarSpeedDensity a b mid 1 y)
  simpa only [actualFiniteMixedDensity,mul_zero] using hd

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
