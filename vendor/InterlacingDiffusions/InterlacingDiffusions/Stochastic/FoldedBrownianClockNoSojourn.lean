module

public import InterlacingDiffusions.Stochastic.FoldedBrownianClockDynkin

/-! Null spatial sets have zero time occupation for the folded Brownian path
and for its positive-density time change. In particular the reflecting wall
has zero physical sojourn, even when the speed weight is singular there. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

theorem foldedBrownian_avoids_spatial_null_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : Measurable (uncurry B))
    (x : ℝ) {D : Set ℝ} (hD : MeasurableSet D) (hD0 : volume D = 0) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |x + B r.toNNReal ω| ∉ D := by
  let f : ℝ → ℝ≥0∞ := D.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hD
  have hf0 : ∫⁻ z, f z = 0 := by
    simp only [f,lintegral_indicator hD,lintegral_const,Measure.restrict_apply_univ,one_mul,hD0]
  let Y (ω : Ω) (r : ℝ) := f |x + B r.toNNReal ω|
  have hBM : Measurable (fun p : Ω × ℝ => B p.2.toNNReal p.1) :=
    hBm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hY : Measurable (uncurry Y) := hf.comp (continuous_abs.measurable.comp (measurable_const.add hBM))
  have hCap (n : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (n : ℝ)), |x + B r.toNNReal ω| ∉ D := by
    let ν := volume.restrict (Ioc (0 : ℝ) (n : ℝ))
    have hZero : (∫⁻ ω, ∫⁻ r, Y ω r ∂ν ∂P) = 0 := by
      rw [lintegral_lintegral_swap (μ := P) (ν := ν) hY.aemeasurable]
      have hBound : ∀ᵐ r ∂ν, (∫⁻ ω, Y ω r ∂P) = 0 := by
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) (n : ℝ)) measurableSet_Ioc] with r hr
        have hv : r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hr.1).ne'
        have hLaw := gaussianReal_const_add (hB.hasLaw_eval r.toNNReal) x
        have hF : Measurable (fun z : ℝ => f |z|) := hf.comp continuous_abs.measurable
        have hEq : (∫⁻ ω, Y ω r ∂P) = ∫⁻ z : ℝ, f |z| ∂gaussianReal x r.toNNReal := by
          simpa only [Y,zero_add] using hLaw.lintegral_comp hF.aemeasurable
        rw [hEq]
        have hh := lintegral_foldedGaussian_le_peak_mul x hv hf
        rw [hf0,mul_zero,mul_zero] at hh
        exact le_antisymm hh bot_le
      rw [lintegral_congr_ae hBound,lintegral_zero]
    have he := (lintegral_eq_zero_iff (μ := P) hY.lintegral_prod_right).mp hZero
    filter_upwards [he] with ω hω
    have hYr : Measurable (Y ω) := hY.comp measurable_prodMk_left
    have hh := (lintegral_eq_zero_iff hYr).mp hω
    filter_upwards [hh] with r hr
    intro h
    exact one_ne_zero (by simpa only [Pi.zero_apply,Y,f,indicator_of_mem h] using hr)
  filter_upwards [ae_all_iff.mpr hCap] with ω hω T
  obtain ⟨n,hn⟩ := exists_nat_ge T
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hn) (hω n)

/-- The same non-sojourn statement in the physical clock up to the stopped
Brownian horizon. The speed weight can take an arbitrary positive value at
any null spatial set. -/
theorem foldedBrownianTimeChanged_avoids_spatial_null_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : Measurable (uncurry B))
    (hBc : ∀ ω, Continuous (B · ω)) (x : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfint : Integrable f volume)
    (A : Ω → C(ℝ≥0,ℝ))
    (hA : ∀ᵐ ω ∂P, (∀ t, A ω t = foldedBrownianClock B x f t ω) ∧ StrictMono (A ω))
    {D : Set ℝ} (hD : MeasurableSet D) (hD0 : volume D = 0) :
    ∀ᵐ ω ∂P, ∀ T S : ℝ≥0, S ≤ T →
      ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) (A ω S)), foldedBrownianTimeChangedPath B x A T u ω ∉ D := by
  filter_upwards [hA,foldedBrownian_integrableOn_ae hB hBm x hf (fun z => (hfpos z).le) hfint,
    foldedBrownian_avoids_spatial_null_ae hB hBm x hD hD0] with ω hω hInt hOld T S hST
  let A' (r : ℝ) := A ω r.toNNReal
  let w (r : ℝ) := f |x + B r.toNNReal ω|
  let μ := volume.restrict (Ioc (0 : ℝ) (S : ℝ))
  let ν := μ.withDensity (fun r => ENNReal.ofReal (w r))
  let C (u : ℝ) := boundedClosedExitTime (fun t ω => u - A ω t) T ω
  let Z (u : ℝ) := foldedBrownianTimeChangedPath B x A T u ω
  have hMeasC : Measurable C := (capped_clock_inverse_monotone A ω T).measurable
  have hMeasZ : Measurable Z := continuous_abs.measurable.comp
    (measurable_const.add ((hBc ω).measurable.comp hMeasC))
  have hCont : Continuous A' := (A ω).continuous.comp continuous_real_toNNReal
  have hMono : StrictMonoOn A' (Icc 0 (S : ℝ)) := by
    intro r hr s _ hrs
    exact hω.2 ((Real.toNNReal_lt_toNNReal_iff (hr.1.trans_lt hrs)).mpr hrs)
  have hA0 : A' 0 = 0 := by simpa only [A',Real.toNNReal_zero,hω.1] using foldedBrownianClock_zero B x f ω
  have hClock : ∀ t ∈ Icc 0 (S : ℝ), A' t = ∫ r in Ioc 0 t, w r := by
    intro t ht
    dsimp only [A']
    rw [hω.1,foldedBrownianClock,Real.coe_toNNReal _ ht.1]
  have hMap : Measure.map A' ν = volume.restrict (Ioc (0 : ℝ) (A ω S)) := by
    simpa only [ν,μ,A',Real.toNNReal_coe] using map_clock_withDensity_eq_restrict S.coe_nonneg
      hCont hMono hA0 (fun _ => (hfpos _).le) (hInt S S.coe_nonneg) hClock
  rw [← hMap]
  apply (ae_map_iff hCont.measurable.aemeasurable ((hD.preimage hMeasZ).compl)).mpr
  apply (withDensity_absolutelyContinuous μ (fun r => ENNReal.ofReal (w r))).ae_le
  filter_upwards [hOld S,ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) (S : ℝ)) measurableSet_Ioc]
    with r hr hMem
  have hEq : C (A' r) = r.toNNReal :=
    capped_clock_inverse_eq_of_level A ω hω.2 (Real.toNNReal_le_iff_le_coe.mpr (hMem.2.trans hST)) rfl
  change Z (A' r) ∉ D
  change |x + B (C (A' r)) ω| ∉ D
  rw [hEq]
  exact hr

end InterlacingDiffusions.Stochastic
