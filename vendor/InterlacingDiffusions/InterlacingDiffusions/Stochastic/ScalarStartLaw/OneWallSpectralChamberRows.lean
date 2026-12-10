module

public import InterlacingDiffusions.Analysis.SpectralGroundState
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpectralExpansion
import Mathlib.Tactic

/-! The actual one-wall collision-killed chamber row in the speed
reference of the spectral expansion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory BoundedContinuousFunction
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤
      else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "State" => (insert wall I : Set ℝ)
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "q" => F.actualOneWallRelativeDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
local notation "p" => F.upperScalarDensity G R D hNull hc hk L hb hρ hNoise u v
local notation "K" => F.actualOneWallUpperAmbientKernel G R D hNull hc hk L hb hρ hNoise u v
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise

/-- The original one-wall scalar action has the initial trace of its
speed density at every physical start. -/
theorem actualOneWallRelativeDensity_initial_trace
    (x : ℝ) (hx : x ∈ State) (g : ℝ → ℝ) (hg : Continuous g) (hBnd : ∀ y, ‖g y‖ ≤ 1) :
    Tendsto (fun t : ℝ => ∫ y, q t.toNNReal x y * g y ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ 2
    (fun x y => by
      change dist (g x) (g y) ≤ 2
      exact (dist_le_norm_add_norm _ _).trans (by linarith only [hBnd x,hBnd y]))
  have hC := F.continuousAt_realTimeKernel_integral_zero hNull R D L hb hρ hNoise x f
  have h0 : (∫ y, f y ∂κ 0 x) = g x := by
    rw [F.realTimeKernel_zero_of_mem hNull R D L hb hρ hNoise hx,integral_dirac]
    rfl
  have hT : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
    simpa only [Real.toNNReal_zero,id_eq] using tendsto_real_toNNReal
      (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
  rw [ContinuousAt,h0] at hC
  apply (hC.comp hT).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hqM := (F.actualOneWallRelativeDensity_measurable_uncurry G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht').of_uncurry_left (x := x)
  change (∫ y, f y ∂κ t.toNNReal x) = _
  rw [(F.realTimeKernel_eq_actualOneWallRelativeDensity G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht' x hx).2,
    integral_withDensity_eq_integral_toReal_smul hqM.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (F.actualOneWallRelativeDensity_nonneg G R D hNull hc hk L hb
    hρ hNoise q₀ u v huv hEnd ht' x _),smul_eq_mul]
  rfl

include R hc hk in
/-- The chamber speed reference is terminal interior volume times the
product of the original scalar speed weights. -/
theorem orderedSpectralMeasure_speed_eq_upperInteriorVolume (n : ℕ) :
    orderedSpectralMeasure ν n =
      ((volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (∏ i, scalarSpeedWeight a b I c k (y i))) := by
  let w := scalarSpeedWeight a b I c k
  have hw := scalarSpeedWeight_measurable R hc hk
  have hν : ν = (volume.restrict I).withDensity (fun z => ENNReal.ofReal (w z)) := by
    rw [scalarSpeedMeasure,← withDensity_indicator R.isOpen.measurableSet]
    congr 1
    funext z
    by_cases hz : z ∈ I
    · rw [indicator_of_mem hz]
    · simp [w,scalarSpeedWeight,indicator_of_notMem hz]
  rw [orderedSpectralMeasure,hν,pi_withDensity_scalar _ _ (fun _ => hw.ennreal_ofReal),
    restrict_withDensity (measurableSet_strictChamber n),← upperInteriorVolume_eq]
  congr 1
  funext y
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => scalarSpeedWeight_nonneg R hk (y i))).symm

set_option maxHeartbeats 1000000 in
/-- The actual one-wall chamber kernel has the signed determinant in
the speed reference. The physical start may include the reflecting wall. -/
theorem oneWallUpperAmbientKernel_spectral_row {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber State (n+1)) :
    (0 ≤ᵐ[orderedSpectralMeasure ν (n+1)] determinantKernel (q t) x.val) ∧
      K t x.val = spectralKMKernel ν (q t) x.val := by
  let w := scalarSpeedWeight a b I c k
  let M := (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1))
  let Wt (y : Fin (n+1) → ℝ) := ∏ i, w (y i)
  let V := orderedSpectralMeasure ν (n+1)
  have hw := scalarSpeedWeight_measurable R hc hk
  have hWm : Measurable Wt := Finset.measurable_fun_prod _ (fun i _ => hw.comp (measurable_pi_apply i))
  have hSpeed : V = M.withDensity (fun y => ENNReal.ofReal (Wt y)) :=
    orderedSpectralMeasure_speed_eq_upperInteriorVolume R hc hk (n+1)
  have hScalar (i : Fin (n+1)) (y : ℝ) : p t (x.val i) y = w y*q t (x.val i) y := by
    by_cases hy : y ∈ I
    · rw [F.upperScalarDensity_apply_of_mem G R D hNull hc hk L hb hρ hNoise u v t (x.property.2 i) hy,
        F.averagedDensity_eq_speed_mul_actualOneWallRelativeDensity G R D hNull hc hk L hb hρ hNoise
          q₀ u v huv hEnd ht (x.property.2 i) hy]
      simp only [w,scalarSpeedWeight,indicator_of_mem hy]
    · have hxy : ((x.val i),y) ∉ State ×ˢ I := fun h => hy h.2
      simp only [upperScalarDensity,indicator_of_notMem hxy,w,scalarSpeedWeight,indicator_of_notMem hy,zero_mul]
  have hDet (y : Fin (n+1) → ℝ) :
      determinantKernel (p t) x.val y = Wt y*determinantKernel (q t) x.val y := by
    simp_rw [determinantKernel,hScalar]
    exact Matrix.det_mul_row (fun i => w (y i)) (Matrix.of (fun i j => q t (x.val i) (y j)))
  have hAC : V ≪ M := by rw [hSpeed]; exact withDensity_absolutelyContinuous _ _
  have hSignP := (F.actualOneWallUpperKernel_properties G R D hNull hc hk L hb hρ hNoise
    u v q₀ huv hEnd ht x).1
  have hqM := F.actualOneWallRelativeDensity_measurable_uncurry G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht
  refine ⟨?_,?_⟩
  · have hY : ∀ᵐ y ∂M, y ∈ interiorStrictChamber I (n+1) :=
      ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
    filter_upwards [hAC.ae_le hSignP,hAC.ae_le hY] with y hy hY
    have hPos : 0 < Wt y := Finset.prod_pos (fun i _ => by
      change 0 < I.indicator (scalarSpeedDensity a b c k) (y i)
      rw [indicator_of_mem (hY.2 i)]
      exact R.speedDensity_pos hk (hY.2 i))
    change 0 ≤ determinantKernel (p t) x.val y at hy
    rw [hDet] at hy
    exact nonneg_of_mul_nonneg_right hy hPos
  · have hKm : Measurable (fun y => ENNReal.ofReal (determinantKernel (q t) x.val y)) :=
      ((measurable_uncurry_spectralKM_determinant hqM).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [F.actualOneWallUpperAmbientKernel_apply G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht,
      spectralKMKernel_apply ν hqM,show orderedSpectralMeasure ν (n+1) = V from rfl,
      hSpeed,← withDensity_mul _ hWm.ennreal_ofReal hKm]
    apply withDensity_congr_ae
    exact ae_of_all _ fun y => by
      change ENNReal.ofReal (determinantKernel (p t) x.val y) =
        ENNReal.ofReal (Wt y) * ENNReal.ofReal (determinantKernel (q t) x.val y)
      rw [hDet,ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => scalarSpeedWeight_nonneg R hk (y i))]

/-- The actual survival mass integrates the signed speed determinant
over the ordered chamber. -/
theorem oneWallUpperAmbientKernel_real_univ_eq_spectralIntegral {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber State (n+1)) :
    (K t x.val).real univ =
      ∫ y, determinantKernel (q t) x.val y ∂orderedSpectralMeasure ν (n+1) := by
  obtain ⟨hSign,hRow⟩ := F.oneWallUpperAmbientKernel_spectral_row G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht x
  have hqM := F.actualOneWallRelativeDensity_measurable_uncurry G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht
  have hD : Measurable (fun y => ENNReal.ofReal (determinantKernel (q t) x.val y)) :=
    ((measurable_uncurry_spectralKM_determinant hqM).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  calc
    (K t x.val).real univ = ∫ _y, (1 : ℝ) ∂K t x.val := by simp [integral_const]
    _ = _ := by
      rw [hRow,spectralKMKernel_apply ν hqM,integral_withDensity_eq_integral_toReal_smul hD
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hSign] with y hy
      change (ENNReal.ofReal (determinantKernel (q t) x.val y)).toReal * 1 = _
      rw [ENNReal.toReal_ofReal hy,mul_one]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
