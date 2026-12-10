module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYWeightedProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularProjectionTraces

/-! Initial-fibre integration at a right regular absorbing primal wall. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z - b z) I)
  (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, z < wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "mhat" => scalarScaleDensity a b c k
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

include hd q₀ huv hN in
private theorem regularAbsorbingRight_projectionLocalData {nx ny : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (xp : Fin nx → ℝ) (yp lo hi : Fin ny → ℝ)
    (hxp : ∀ j, xp j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : ∀ i, lo i ≤ hi i) (hInside : ∀ i, Icc (lo i) (hi i) ⊆ I) :
    DiffusionProjectionLocalData (p t) (X.absorbedRealCDF t) (phat t u v) mhat xp yp lo hi where
  ordered := hOrder
  speed_ne_zero _ z _ := (scalarScaleDensity_pos a b c hk z).ne'
  p_cont i j := ((actualLifetimeRegularDensity_continuousOn_pair X R hNull hc hk ht).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,hxp j⟩)).mono (hInside i)
  p_diff i j z hz := actualLifetimeRegularDensity_differentiableAt_start X R hNull hc hk ht
    (hInside i (Ioo_subset_Icc_self hz)) ⟨xp j,hxp j⟩
  p_deriv_integrable i j := by
    have h := (actualLifetimeRegularDensity_start_deriv_continuousOn_pair X R hNull hc hk ht).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun z (hz : z ∈ Icc (lo i) (hi i)) => ⟨hInside i hz,hxp j⟩)
    exact h.integrableOn_compact isCompact_Icc
  F_cont i j z hz := (regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt
    X Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN ht
    ⟨z,hInside i hz⟩ ⟨yp j,hyp j⟩).continuousAt.continuousWithinAt
  F_deriv i j z hz := regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt
    X Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN ht
    ⟨z,hInside i (Ioo_subset_Icc_self hz)⟩ ⟨yp j,hyp j⟩
  reverse_integrable i j := by
    have hEnd := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
    exact ((Y.averagedDensity_continuousOn_terminal_insertWall G R' D' hNull hc hkd
      L hbd hρ hNoise q₀ u v huv hEnd ht (mem_insert_of_mem wall (hyp j))).mono
      (hInside i)).integrableOn_compact isCompact_Icc
  speed_symm i j z hz := by
    have hEnd := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
    have hSpeed := regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk
    have h := averagedDensity_speed_symmetry Y G R' D' hNull hc hkd L hbd hρ hNoise
      q₀ u v huv hEnd ht ⟨z,hInside i hz⟩ ⟨yp j,hyp j⟩
    rw [hSpeed (hInside i hz),hSpeed (hyp j)] at h
    simpa only [mul_comm] using h

include D hWall hSide q₀ hN in
private theorem regularAbsorbingRight_density_cutoff_traces {t : ℝ≥0} (ht : 0 < t) (z : I) :
    Tendsto (fun i => p t (E.lower i) z.val) atTop (𝓝 0) ∧
    Tendsto (fun i => p t (E.upper i) z.val) atTop (𝓝 0) := by
  refine ⟨X.actualDensity_lowerExhaustion_tendsto_zero_of_primalN R hNull hc hk q₀ z hN ht E,?_⟩
  obtain ⟨hZero,hCont⟩ := actualLifetimeRegularDensityReal_dirichlet_continuousWithinAt_regularAbsorbingRight
    X R D hWall hSide hNull hc hk (NNReal.coe_pos.mpr ht) q₀ z
  have h := scalarInteriorExhaustion_tendsto_upperStartFilter E
  rw [scalarAbsorbingUpper_eq_physical_wall hWall hSide] at h
  have hPos : Tendsto (fun i => E.upper i) atTop (𝓝[I] wall) := by
    rw [← map_val_scalarEndpointStartFilter_coe (I := I) wall]
    exact tendsto_map.comp h
  have hLimit := hCont.tendsto.comp hPos
  rw [hZero] at hLimit
  simpa only [Function.comp_def,actualLifetimeRegularDensityReal,Real.toNNReal_coe] using hLimit

include Y R R' D' hd hNull hc hk q₀ hN in
private theorem regularAbsorbingRight_CDF_cutoff_traces {t : ℝ≥0} (ht : 0 < t) (z : I) :
    Tendsto (fun i => X.absorbedRealCDF t (E.lower i) z.val) atTop (𝓝 1) ∧
    Tendsto (fun i => X.absorbedRealCDF t (E.upper i) z.val) atTop (𝓝 0) := by
  have hSigma := regularAbsorbing_oneWall_dual_oppositeSigma (isLower := false) R R' hd hc hk q₀ hN
  let z' : ↑(insert wall I : Set ℝ) := ⟨z.val,mem_insert_of_mem wall z.property⟩
  obtain ⟨hLo,hHi⟩ := Y.absorbedRealCDF_both_cutoffs_tendsto_of_oppositeSigma R' D' hc hkd q₀ hSigma z' ht E
  have hEq (x : I) := regularAbsorbing_oneWall_absorbedRealCDF_complement
    X Y R R' D' hd hNull hc hk q₀ hN ht x z
  have hLt : Tendsto (fun i => 1 - Y.absorbedRealCDF t z.val (E.lower i)) atTop (𝓝 1) :=
    by simpa only [z',sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hLo
  have hUt : Tendsto (fun i => 1 - Y.absorbedRealCDF t z.val (E.upper i)) atTop (𝓝 0) :=
    by simpa only [z',sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hHi
  constructor
  · apply hLt.congr
    intro i
    exact (hEq ⟨E.lower i,E.inside i (left_mem_Icc.mpr ((E.lower_initial i).trans (E.upper_initial i)).le)⟩).symm
  · apply hUt.congr
    intro i
    exact (hEq ⟨E.upper i,E.inside i (right_mem_Icc.mpr ((E.lower_initial i).trans (E.upper_initial i)).le)⟩).symm

include D hd hWall hSide q₀ huv hN in
/-- Equation (25) on the full initial lower fibre, with the literal
dual-speed factor in every initial and terminal coordinate. -/
theorem integral_regularAbsorbingRight_weighted_greaterYDensity {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x xp : Fin (n+1) → ℝ) (yp : Fin (n+2) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I) (hOrder : Monotone x)
    (hTerminal : StrictMono (Sum.elim xp yp ∘ greaterYFlowRankEquiv (n+1))) :
    let q := fun y : Fin (n+2) → ℝ => (∏ i, mhat (y i)) *
      diffusionBlockDensity (greaterYRankStep (n+1)) (p t) (X.absorbedRealCDF t) (phat t u v) mhat x xp y yp
    IntegrableOn q (greaterYInitialFibre I x) ∧
      (∫ y in greaterYInitialFibre I x, q y) = (∏ j, mhat (yp j)) * determinantKernel (p t) x xp := by
  refine integral_weighted_greaterYDensity_of_exhaustion E R.isOpen R.ordConnected
    (p t) (X.absorbedRealCDF t) (phat t u v) mhat x xp yp hx hOrder
    (fun lo hi hOrd hInside => regularAbsorbingRight_projectionLocalData X Y G R R' D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hN ht xp yp lo hi hxp hyp hOrd hInside)
    (fun j => regularAbsorbingRight_density_cutoff_traces X R D hWall hSide hNull hc hk q₀ hN ht ⟨xp j,hxp j⟩)
    (fun j => regularAbsorbingRight_CDF_cutoff_traces X Y R R' D' hd hNull hc hk q₀ hN ht ⟨yp j,hyp j⟩)
    ?_
  filter_upwards [ae_restrict_mem (measurableSet_greaterYInitialFibre R.isOpen.measurableSet x)] with y hy
  have h := regularAbsorbingRight_diffusionBlockDensity_nonneg_weak
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN ht x xp y yp
    hx hxp hy.2 hyp (monotone_greaterYFlowRankEquiv hy.1) hTerminal
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk _).le)) h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
