module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund
public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits
public import InterlacingDiffusions.Analysis.ScalarOneWallExhaustion

/-! Spatial reflection transports the source intervals, (R), (BC+),
natural/exit tests and the exact compatible scale and speed weights. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 700000

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology Interval

namespace InterlacingDiffusions

variable {I : Set ℝ} {c e : ℝ} {a b : ℝ → ℝ}

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)

/-- Reflect an actual compact exhaustion at the origin. -/
def ScalarInteriorExhaustion.reflectSpace (E : ScalarInteriorExhaustion I c) :
    ScalarInteriorExhaustion Iᵣ (-c) where
  lower n := -E.upper n
  upper n := -E.lower n
  lower_antitone := fun _ _ h => neg_le_neg (E.upper_monotone h)
  upper_monotone := fun _ _ h => neg_le_neg (E.lower_antitone h)
  lower_initial n := neg_lt_neg (E.upper_initial n)
  upper_initial n := neg_lt_neg (E.lower_initial n)
  inside n y hy := E.inside n ⟨le_neg.mp hy.2,neg_le.mp hy.1⟩
  covers y hy := by
    obtain ⟨n,hn⟩ := E.covers (-y) hy
    exact ⟨n,neg_lt.mp hn.2,lt_neg.mp hn.1⟩

/-- Reflect an actual half-closed exhaustion and swap which end is physical. -/
def ScalarOneWallExhaustion.reflectSpace {isLower : Bool}
    (E : ScalarOneWallExhaustion I isLower e) :
    ScalarOneWallExhaustion Iᵣ (!isLower) (-e) where
  cutoff n := -E.cutoff n
  cutoff_mem n := by simpa only [mem_preimage,neg_neg] using E.cutoff_mem n
  wall_gap n := by cases isLower <;> exact neg_lt_neg (E.wall_gap n)
  ordered n m h := by cases isLower <;> exact neg_le_neg (E.ordered n m h)
  inside n y hy := by
    cases isLower
    · exact E.inside n ⟨le_neg.mp hy.2,neg_lt.mp hy.1⟩
    · exact E.inside n ⟨lt_neg.mp hy.2,neg_le.mp hy.1⟩
  covers y hy := by
    obtain ⟨n,hn⟩ := E.covers (-y) hy
    cases isLower
    · exact ⟨n,lt_neg.mp hn⟩
    · exact ⟨n,neg_lt.mp hn⟩

/-- The reflected scalar coefficients satisfy the same source regularity. -/
theorem ScalarDiffusionRegularOn.reflectSpace (R : ScalarDiffusionRegularOn a b I) :
    ScalarDiffusionRegularOn aᵣ bᵣ Iᵣ := by
  refine ⟨R.isOpen.preimage continuous_neg,⟨?_⟩,?_,fun _ hx => R.positive _ hx,?_⟩
  · intro x hx y hy z hz
    exact R.ordConnected.out hy hx ⟨neg_le_neg hz.2,neg_le_neg hz.1⟩
  · exact R.diffusion.comp contDiff_neg.contDiffOn (fun _ h => h)
  · exact (R.drift.comp continuous_neg.continuousOn (fun _ h => h)).neg

/-- The literal Siegmund drift transforms as the original drift does. -/
theorem scalarDualDrift_reflectSpace (R : ScalarDiffusionRegularOn a b I)
    {x : ℝ} (hx : x ∈ Iᵣ) :
    deriv aᵣ x - bᵣ x = -(deriv a (-x) - b (-x)) := by
  have h0 : -x ∈ I := hx
  have ha := (R.diffusion.differentiableOn (by norm_num) (-x) h0).differentiableAt
    (R.isOpen.mem_nhds h0)
  have hDeriv := (ha.hasDerivAt.comp x (hasDerivAt_id x).neg).deriv
  change deriv aᵣ x = deriv a (-x) * -1 at hDeriv
  rw [hDeriv]
  simp only [mul_neg,mul_one]
  ring

/-- The actual finite coefficient limits at the reflected endpoint are
exactly the reflected original limits. -/
theorem ScalarRegularEndpointLimits.reflectSpace (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I e) :
    ScalarRegularEndpointLimits aᵣ bᵣ Iᵣ (-e) := by
  have hNeg : Tendsto (fun z : ℝ => -z) (𝓝[Iᵣ] (-e)) (𝓝[I] e) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,self_mem_nhdsWithin⟩
    simpa only [neg_neg] using
      ((continuous_neg.continuousAt (x := -e)).tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨?_,by simpa only [neg_neg] using D.positive,?_,?_,?_⟩
  · simpa only [mem_preimage,neg_neg] using D.endpoint_outside
  · simpa only [Function.comp_def,neg_neg] using D.diffusion_limit.comp hNeg
  · simpa only [Function.comp_def,neg_neg] using (D.drift_limit.comp hNeg).neg
  · obtain ⟨d,hd⟩ := D.dual_drift_limit
    refine ⟨-d,((hd.comp hNeg).neg).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Iᵣ)] with x hx
    exact (scalarDualDrift_reflectSpace R hx).symm

theorem lipschitzOnWith_reflectSpace {L : ℝ≥0} (hb : LipschitzOnWith L b I) :
    LipschitzOnWith L bᵣ Iᵣ := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  simpa only [dist_neg_neg] using hb.dist_le_mul (-x) hx (-y) hy

theorem scalarNoiseBound_reflectSpace {ρ : ℝ → ℝ}
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|) :
    ∀ x ∈ Iᵣ, ∀ y ∈ Iᵣ, x ≠ y → (Real.sqrt (aᵣ x)-Real.sqrt (aᵣ y))^2 ≤ ρ |x-y| := by
  intro x hx y hy hxy
  have h := hNoise (-x) hx (-y) hy (neg_injective.ne hxy)
  simpa only [neg_sub_neg,abs_sub_comm y x] using h

/-- The source normalization constant is unchanged under spatial reflection. -/
theorem scalarScaleDensity_reflectSpace (c k z : ℝ) :
    scalarScaleDensity aᵣ bᵣ (-c) k z = scalarScaleDensity a b c k (-z) := by
  unfold scalarScaleDensity
  simp only [neg_div,intervalIntegral.integral_neg,neg_neg]
  rw [intervalIntegral.integral_comp_neg (fun y => b y / a y),neg_neg,
    intervalIntegral.integral_symm c (-z)]

theorem scalarSpeedDensity_reflectSpace (c k z : ℝ) :
    scalarSpeedDensity aᵣ bᵣ (-c) k z = scalarSpeedDensity a b c k (-z) := by
  unfold scalarSpeedDensity
  rw [scalarScaleDensity_reflectSpace]

theorem scalarScalePrimitive_reflectSpace (c k z : ℝ) :
    scalarScalePrimitive aᵣ bᵣ (-c) k z = -scalarScalePrimitive a b c k (-z) := by
  unfold scalarScalePrimitive
  simp_rw [scalarScaleDensity_reflectSpace]
  rw [intervalIntegral.integral_comp_neg (scalarScaleDensity a b c k),neg_neg,
    intervalIntegral.integral_symm c (-z)]

theorem scalarSpeedPrimitive_reflectSpace (c k z : ℝ) :
    scalarSpeedPrimitive aᵣ bᵣ (-c) k z = -scalarSpeedPrimitive a b c k (-z) := by
  unfold scalarSpeedPrimitive
  simp_rw [scalarSpeedDensity_reflectSpace]
  rw [intervalIntegral.integral_comp_neg (scalarSpeedDensity a b c k),neg_neg,
    intervalIntegral.integral_symm c (-z)]

private theorem setLIntegral_reflectSpace (s : Set ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in (fun w : ℝ => -w) ⁻¹' s, f (-y)) = ∫⁻ y in s, f y := by
  rw [← measurableEmbedding_neg.lintegral_map,
    ← measurableEmbedding_neg.restrict_map,Measure.map_neg_eq_self]

private theorem preimage_reflectSpace_upper (I : Set ℝ) (x : ℝ) :
    (fun z : ℝ => -z) ⁻¹' (I ∩ Ici x) = ((fun z : ℝ => -z) ⁻¹' I) ∩ Iic (-x) := by
  ext z
  simp only [mem_preimage,mem_inter_iff,mem_Ici,mem_Iic]
  exact and_congr_right (fun _ => le_neg.symm)

/-- The original right nonentrance test becomes the actual left
nonentrance test for the reflected source coefficients. -/
theorem scalarFellerLowerN_reflectSpace (I₀ : Set ℝ) (c k x : ℝ) :
    scalarFellerLowerN aᵣ bᵣ ((fun z : ℝ => -z) ⁻¹' I₀) (-c) k (-x) =
      scalarFellerUpperN a b I₀ c k x := by
  unfold scalarFellerLowerN scalarFellerN scalarFellerUpperN
  simp_rw [scalarScalePrimitive_reflectSpace,scalarSpeedDensity_reflectSpace,neg_neg]
  simp only [neg_sub_neg,mul_comm (scalarScalePrimitive a b c k _ - _)]
  rw [← preimage_reflectSpace_upper]
  exact setLIntegral_reflectSpace (I₀ ∩ Ici x) (fun y => ENNReal.ofReal
    (scalarSpeedDensity a b c k y * (scalarScalePrimitive a b c k y - scalarScalePrimitive a b c k x)))

/-- The right nonarrival test is also preserved, including infinite test values. -/
theorem scalarFellerLowerSigma_reflectSpace (I₀ : Set ℝ) (c k x : ℝ) :
    scalarFellerLowerSigma aᵣ bᵣ ((fun z : ℝ => -z) ⁻¹' I₀) (-c) k (-x) =
      scalarFellerUpperSigma a b I₀ c k x := by
  unfold scalarFellerLowerSigma scalarFellerSigma scalarFellerUpperSigma scalarFellerIntegrand
  simp_rw [scalarSpeedPrimitive_reflectSpace,scalarScaleDensity_reflectSpace,neg_neg]
  simp only [neg_sub_neg,mul_comm (scalarSpeedPrimitive a b c k _ - _)]
  rw [← preimage_reflectSpace_upper]
  exact setLIntegral_reflectSpace (I₀ ∩ Ici x) (fun y => ENNReal.ofReal
    (scalarScaleDensity a b c k y * (scalarSpeedPrimitive a b c k y - scalarSpeedPrimitive a b c k x)))

end InterlacingDiffusions
