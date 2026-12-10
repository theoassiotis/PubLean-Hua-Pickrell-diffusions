module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualInitialBoundaryTraces

/-! Both exterior primitive traces for the opposite unequal source
orientation with two nonregular primal nonentrance endpoints. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem tailMeasureReal_upper_cutoff_tendsto
    {I : Set ℝ} {d : ℝ} (J : ScalarInteriorExhaustion I d) (hI : IsOpen I)
    (μ : Measure EReal) [IsFiniteMeasure μ] :
    Tendsto (fun j => μ.real (Ici (J.upper j : EReal))) atTop
      (𝓝 (μ.real (Ici (scalarAbsorbingUpper I)))) := by
  have hUpper (j : ℕ) : J.upper j ∈ I :=
    J.inside j (right_mem_Icc.mpr ((J.lower_initial j).trans (J.upper_initial j)).le)
  have hUnion : (⋃ j, Iio (J.upper j : EReal)) = Iio (scalarAbsorbingUpper I) := by
    ext v
    rw [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact hj.trans (coe_lt_scalarAbsorbingUpper hI (hUpper j))
    · intro hv
      change v < sSup (Real.toEReal '' I) at hv
      obtain ⟨_,⟨w,hw,rfl⟩,hVW⟩ := lt_sSup_iff.mp hv
      obtain ⟨j,hj⟩ := J.covers w hw
      exact ⟨j,hVW.trans_le (EReal.coe_le_coe hj.2.le)⟩
  have hMono : Monotone (fun j => Iio (J.upper j : EReal)) :=
    fun _ _ h => Iio_subset_Iio (EReal.coe_le_coe (J.upper_monotone h))
  have h := tendsto_measure_iUnion_atTop (μ := μ) hMono
  rw [hUnion] at h
  have hReal := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h
  have hCompl (v : EReal) : μ.real (Ici v) = μ.real univ - μ.real (Iio v) := by
    rw [← compl_Iio,measureReal_compl measurableSet_Iio]
  simpa only [hCompl,Function.comp_def,measureReal_def] using tendsto_const_nhds.sub hReal

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

/-- The actual primal density tends to zero at both exterior fibre ends. -/
theorem greaterY_density_outer_cutoff_traces (v z : I)
    (hNl : scalarFellerLowerN a b I c k v.val = ⊤)
    (hNu : scalarFellerUpperN a b I c k v.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun j => actualLifetimeRegularDensity F R hNull hc hk t (J.lower j) z.val)
      atTop (𝓝 0) ∧
    Tendsto (fun j => actualLifetimeRegularDensity F R hNull hc hk t (J.upper j) z.val)
      atTop (𝓝 0) := by
  refine ⟨F.actualDensity_lowerExhaustion_tendsto_zero_of_primalN R hNull hc hk v z hNl ht J,?_⟩
  have h := F.actualDensity_tendsto_zero_physUpper R hNull hc hk v z hNu ht
  simpa only [Function.comp_def] using h.comp (scalarInteriorExhaustion_tendsto_upperStartFilter J)

include G R hNull hc hk in
/-- The full primal CDF has traces one at the left exterior end and
zero at the right exterior end. Both follow from the actual dual
absorbed law and its two nonarrival tests. -/
theorem greaterY_absorbedCDF_outer_cutoff_traces (v z : I)
    (hNl : scalarFellerLowerN a b I c k v.val = ⊤)
    (hNu : scalarFellerUpperN a b I c k v.val = ⊤)
    (t : ℝ≥0) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun j => F.absorbedRealCDF t (J.lower j) z.val) atTop (𝓝 1) ∧
    Tendsto (fun j => F.absorbedRealCDF t (J.upper j) z.val) atTop (𝓝 0) := by
  let μ : Measure EReal := (G.interior z).absorbedLaw t
  let : IsProbabilityMeasure μ := (G.interior z).absorbedLaw_probability t
  let hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N :=
    fun N _ hN => hNull N hN
  let kd := 1 / (a c * k)
  have hkd : 0 < kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hSl : scalarFellerLowerSigma a (fun z => deriv a z - b z) I c kd v.val = ⊤ :=
    (R.dual_fellerLowerSigma_eq_lowerN hc hk v.property).trans hNl
  have hSu : scalarFellerUpperSigma a (fun z => deriv a z - b z) I c kd v.val = ⊤ :=
    (R.dual_fellerUpperSigma_eq_upperN hc hk v.property).trans hNu
  have hLower : μ (Iic (scalarAbsorbingLower I)) = 0 :=
    ((G.interior z).absorbedLaw_Iic_lower_eq_singleton R.dual hnull t).trans
      ((G.interior z).absorbedLaw_lower_atom_eq_zero_of_fellerSigma_eq_top
        R.dual hnull hc hkd v.property hSl t)
  have hUpper : μ (Ici (scalarAbsorbingUpper I)) = 0 :=
    ((G.interior z).absorbedLaw_Ici_upper_eq_singleton R.dual hnull t).trans
      ((G.interior z).absorbedLaw_upper_atom_eq_zero_of_fellerSigma_eq_top
        R.dual hnull hc hkd v.property hSu t)
  have hFull : μ.real (Ioi (scalarAbsorbingLower I)) = 1 := by
    rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,
      measureReal_def,hLower,ENNReal.toReal_zero,sub_zero]
  have hEmpty : μ.real (Ici (scalarAbsorbingUpper I)) = 0 := by
    rw [measureReal_def,hUpper,ENNReal.toReal_zero]
  have hSieg (x : I) : F.absorbedRealCDF t x.val z.val = μ.real (Ici (x.val : EReal)) :=
    (F.absorbedRealCDF_apply x.property t z.val).trans
      (lifetime_absorbed_siegmund_of_nonregular_feller_ends F G R hc hnull hk
        v.property (Or.inr hNl) (Or.inr hNu) x z t)
  have hL := tailMeasureReal_lower_cutoff_tendsto J R.isOpen μ
  have hU := tailMeasureReal_upper_cutoff_tendsto J R.isOpen μ
  rw [hFull] at hL
  rw [hEmpty] at hU
  refine ⟨hL.congr (fun j => ?_),hU.congr (fun j => ?_)⟩
  · have hx : J.lower j ∈ I :=
      J.inside j (left_mem_Icc.mpr ((J.lower_initial j).trans (J.upper_initial j)).le)
    exact (hSieg ⟨J.lower j,hx⟩).symm
  · have hx : J.upper j ∈ I :=
      J.inside j (right_mem_Icc.mpr ((J.lower_initial j).trans (J.upper_initial j)).le)
    exact (hSieg ⟨J.upper j,hx⟩).symm

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
