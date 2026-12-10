module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDFJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerFiniteScaleDensityTraces
public import InterlacingDiffusions.Analysis.OneWallRegularC12Closure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFNeumann

/-! The two regular reflecting starts give the actual Neumann slopes of
the primal cumulative, via the killed dual density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw
open ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u)

include hlu in
private theorem absorbingEndpoints_eq :
    scalarAbsorbingLower (Ioo l u) = (l : EReal) ∧
      scalarAbsorbingUpper (Ioo l u) = (u : EReal) := by
  have hCl (e : ℝ) (he : e ∈ Icc l u) :
      (e : EReal) ∈ closure (Real.toEReal '' Ioo l u) :=
    mem_closure_image continuous_coe_real_ereal.continuousAt (by rwa [closure_Ioo hlu.ne])
  have hBnd : closure (Real.toEReal '' Ioo l u) ⊆
      Icc (scalarAbsorbingLower (Ioo l u)) (scalarAbsorbingUpper (Ioo l u)) :=
    closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact coe_mem_scalarAbsorbingBounds hz) isClosed_Icc
  refine ⟨le_antisymm (hBnd (hCl l ⟨le_rfl,hlu.le⟩)).1 (le_sInf ?_),
    le_antisymm (sSup_le ?_) (hBnd (hCl u ⟨hlu.le,le_rfl⟩)).2⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr hz.1.le
  · rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr hz.2.le

private theorem lintegral_ofReal_lt_top_on_subinterval (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc l u)) {A : Set ℝ} (hA : A ⊆ Icc l u) :
    (∫⁻ z in A, ENNReal.ofReal (f z)) < ⊤ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply (lintegral_mono_set hA).trans_lt
  have hB : ∀ᵐ z ∂volume.restrict (Icc l u), ENNReal.ofReal (f z) ≤ ENNReal.ofReal M :=
    (ae_restrict_mem measurableSet_Icc).mono fun z hz =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz))
  apply (lintegral_mono_ae hB).trans_lt
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

private theorem dual_fellerSigma_finite {c k : ℝ} (hk : 0 < k) (q : Ioo l u) :
    scalarFellerLowerSigma E.diffusion E.dualDrift (Ioo l u) c k q.val < ⊤ ∧
      scalarFellerUpperSigma E.diffusion E.dualDrift (Ioo l u) c k q.val < ⊤ := by
  let R₀ : ScalarDiffusionRegularOn E.diffusion E.dualDrift univ := E.regular.dual
  have hS : ContinuousOn (scalarSpeedPrimitive E.diffusion E.dualDrift c k) (Icc l u) :=
    fun z _ => (R₀.hasDerivAt_speedPrimitive (mem_univ c) (mem_univ z) hk).continuousAt.continuousWithinAt
  have hD := (R₀.scaleDensity_continuousOn (mem_univ c) k).mono (subset_univ (Icc l u))
  have hl : Ioo l u ∩ Iic q.val ⊆ Icc l u := inter_subset_left.trans Ioo_subset_Icc_self
  have hu : Ioo l u ∩ Ici q.val ⊆ Icc l u := inter_subset_left.trans Ioo_subset_Icc_self
  constructor
  · unfold scalarFellerLowerSigma scalarFellerSigma
    exact lintegral_ofReal_lt_top_on_subinterval _ (continuousOn_const.sub hS |>.mul hD) hl
  · unfold scalarFellerUpperSigma
    exact lintegral_ofReal_lt_top_on_subinterval _
      ((R₀.fellerIntegrand_contDiffOn (mem_univ c) hk).continuousOn.mono (subset_univ _)) hu

variable {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "R" => (dualInteriorRegular (E := E))
local notation "p" => actualLifetimeRegularDensity G R hNull hc hk
local notation "m" => scalarSpeedDensity E.diffusion E.dualDrift c k

include hlu G hNull hc hk in
private theorem tendsto_deriv_reflectedClosedRealCDF_endpoint
    (lower : Bool) {t : ℝ≥0} (ht : 0 < t) (y : Ioo l u) :
    let e := if lower then l else u
    Tendsto (deriv (fun x => F.reflectedClosedRealCDF hlu t x y.val))
      (𝓝[Ioo l u] e) (𝓝 0) := by
  let e := if lower then l else u
  let f := fun x => F.reflectedClosedRealCDF hlu t x y.val
  let U := scalarEndpointStartFilter (Ioo l u) (e : EReal)
  have hP : Tendsto (fun x : Ioo l u => p t x.val y.val) U (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨hl,hu⟩ := absorbingEndpoints_eq hlu
    have hK : ({y.val} : Set ℝ) ⊆ Ioo l u := singleton_subset_iff.mpr y.property
    obtain ⟨hL,hH⟩ := dual_fellerSigma_finite (E := E) hk y
    have hh : ∀ᶠ x : Ioo l u in U, ∀ t' : ℝ≥0, 0 < t' → t' ≤ t →
        ∀ z ∈ ({y.val} : Set ℝ), |p t' x.val z| < ε := by
      cases lower
      · simpa only [U,e,Bool.false_eq_true,ite_false,hu] using
          G.eventually_actualDensity_abs_lt_compact_of_upperSigma_lt_top R hNull hc hk
            isCompact_singleton hK y hH t hε
      · simpa only [U,e,ite_true,hl] using
          G.eventually_actualDensity_abs_lt_compact_of_lowerSigma_lt_top R hNull hc hk
            isCompact_singleton hK y hL t hε
    filter_upwards [hh] with x hx
    simpa only [Real.dist_eq,sub_zero] using hx t ht le_rfl y.val (mem_singleton _)
  have hm : ContinuousAt m e :=
    (E.regular.dual.speedDensity_continuousOn (mem_univ c) hk).continuousAt univ_mem
  have hV : Tendsto (fun x : Ioo l u => x.val) U (𝓝 e) :=
    ((map_val_scalarEndpointStartFilter_coe (I := Ioo l u) e).le).trans nhdsWithin_le_nhds
  have hL := ((hP.mul (hm.tendsto.comp hV)).div_const (m y.val)).neg
  simp only [zero_mul,zero_div,neg_zero] at hL
  have hDer : Tendsto (fun x : Ioo l u => deriv f x.val) U (𝓝 0) := by
    apply hL.congr
    intro x
    have hs := (actualLifetimeRegularDensity_properties G R hNull hc hk ht).2.2.2 x y
    have he : p t x.val y.val * m x.val / m y.val = p t y.val x.val := by
      rw [mul_comm (p t x.val y.val),hs,mul_div_cancel_left₀ _ ((dualInteriorRegular (E := E)).speedDensity_pos (c := c) hk y.property).ne']
    change -(p t x.val y.val * m x.val / m y.val) = deriv f x.val
    rw [he,(F.reflectedClosedRealCDF_start_hasDerivAt hlu G hNull hc hk ht x y).deriv]
  change Tendsto (deriv f ∘ fun x : Ioo l u => x.val) U (𝓝 0) at hDer
  rw [Tendsto,← map_map,map_val_scalarEndpointStartFilter_coe] at hDer
  exact hDer

variable (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))

include G hNull hc hk hb in
/-- The actual B primitive has zero one-sided start derivative at both
physical reflecting walls. -/
theorem reflectedClosedRealCDF_neumann {t : ℝ≥0} (ht : 0 < t) (y : Ioo l u) :
    HasDerivWithinAt (fun x => F.reflectedClosedRealCDF hlu t x y.val) 0 (Icc l u) l ∧
      HasDerivWithinAt (fun x => F.reflectedClosedRealCDF hlu t x y.val) 0 (Icc l u) u := by
  let f := fun x => F.reflectedClosedRealCDF hlu t x y.val
  have hC : Continuous f := (F.continuous_reflectedRealCDF hlu hNull Lb hb ht y.val).comp
    (continuous_projIcc : Continuous (projIcc l u hlu.le))
  have hD : DifferentiableOn ℝ f (Ioo l u) := fun x hx =>
    (F.reflectedClosedRealCDF_start_hasDerivAt hlu G hNull hc hk ht ⟨x,hx⟩ y).differentiableAt.differentiableWithinAt
  have hL : Tendsto (deriv f) (𝓝[>] l) (𝓝 0) := by
    have h := F.tendsto_deriv_reflectedClosedRealCDF_endpoint hlu G hNull hc hk true ht y
    exact h.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsGT hlu)))
  have hU : Tendsto (deriv f) (𝓝[<] u) (𝓝 0) := by
    have h := F.tendsto_deriv_reflectedClosedRealCDF_endpoint hlu G hNull hc hk false ht y
    exact h.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT hlu)))
  exact ⟨(hasDerivWithinAt_Ici_of_tendsto_deriv hD hC.continuousWithinAt
    (Ioo_mem_nhdsGT hlu) hL).mono Icc_subset_Ici_self,
    (hasDerivWithinAt_Iic_of_tendsto_deriv hD hC.continuousWithinAt
      (Ioo_mem_nhdsLT hlu) hU).mono Icc_subset_Iic_self⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
