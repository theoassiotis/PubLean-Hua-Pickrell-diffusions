module

public import InterlacingDiffusions.Stochastic.SingularRegularFoldedClock

/-! Mirror the singular regular chart at its finite upper scale edge. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem ScalarDiffusionRegularOn.upper_scale_slice_eq_Ico
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q < ⊤) :
    let s := scalarScalePrimitive a b c k
    let e := sSup (s '' I)
    s q < e ∧ s '' (I ∩ Ici q) = Ico (s q) e := by
  let s := scalarScalePrimitive a b c k
  let e := sSup (s '' I)
  obtain ⟨B,hB⟩ := R.exists_scalePrimitive_upperBound_of_upperSigma_lt_top hc hk hq hSigma
  have hBdd : BddAbove (s '' I) := by
    refine ⟨B,?_⟩
    rintro _ ⟨z,hz,he'⟩
    rw [← he']
    exact hB z hz
  have hne : (s '' I).Nonempty := ⟨s q,q,hq,rfl⟩
  have hLt (v : ℝ) (hv : v ∈ I) : s v < e := by
    obtain ⟨l,r,hlv,hvr,hSeg⟩ := scalar_open_interval_margin R.isOpen hv
    have hr : r ∈ I := hSeg ⟨(hlv.trans hvr).le,le_rfl⟩
    exact (R.scalePrimitive_strictMonoOn hc hk hv hr hvr).trans_le
      (le_csSup hBdd (mem_image_of_mem s hr))
  refine ⟨hLt q hq,?_⟩
  ext z
  constructor
  · rintro ⟨v,⟨hv,hqv⟩,rfl⟩
    exact ⟨(R.scalePrimitive_strictMonoOn hc hk).monotoneOn hq hv hqv,hLt v hv⟩
  · intro hz
    obtain ⟨_,⟨r,hr,rfl⟩,hzr⟩ := exists_lt_of_lt_csSup hne hz.2
    have hqr : q < r := (R.scalePrimitive_strictMonoOn hc hk).lt_iff_lt hq hr |>.mp (hz.1.trans_lt hzr)
    have hMem : z ∈ s '' Icc q r := by
      rw [R.scalePrimitive_image_segment hc hk hqr.le (R.ordConnected.out hq hr)]
      exact ⟨hz.1,hzr.le⟩
    obtain ⟨v,hv,hVz⟩ := hMem
    exact ⟨v,⟨R.ordConnected.out hq hr hv,hv.1⟩,hVz⟩

/-- The physical upper regular endpoint uses the same unit-Brownian clock
with the reflected scale coordinate `e - s x`. -/
theorem ScalarDiffusionRegularOn.exists_upper_regular_clock_weight
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q < ⊤)
    (hN : scalarFellerUpperN a b I c k q < ⊤) :
    let s := scalarScalePrimitive a b c k
    let e := sSup (s '' I)
    s q < e ∧ ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f volume ∧ (∀ z, 0 < f z) ∧
      ∀ z ∈ Ioc 0 (e - s q), f z = (1 / 2 : ℝ) * scalarNaturalScaleSpeedDensity a b I c k (e - z) := by
  let s := scalarScalePrimitive a b c k
  let e := sSup (s '' I)
  let D := Ioc (0 : ℝ) (e - s q)
  let ρ := scalarNaturalScaleSpeedDensity a b I c k
  obtain ⟨he,hSlice⟩ := R.upper_scale_slice_eq_Ico hc hk hq hSigma
  have hNext : ∀ z ∈ D, e - z ∈ s '' I := by
    intro z hz
    have h : e - z ∈ Ico (s q) e := ⟨by linarith [hz.2],sub_lt_self _ hz.1⟩
    rw [← hSlice] at h
    exact image_mono inter_subset_left h
  have hTarget : ContinuousOn (fun z => (1 / 2 : ℝ) * ρ (e - z)) D :=
    continuousOn_const.mul ((R.naturalScaleSpeedDensity_continuousOn hc hk).comp
      (continuous_const.sub continuous_id).continuousOn hNext)
  have hInt := R.integrableOn_naturalScaleSpeedDensity_upper_of_fellerN_lt_top hc hk hq hN
  change IntegrableOn ρ (s '' (I ∩ Ici q)) at hInt
  rw [hSlice] at hInt
  let F := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft e)
  have hPres : MeasurePreserving F (volume : Measure ℝ) volume :=
    (measurePreserving_add_left (volume : Measure ℝ) e).comp (Measure.measurePreserving_neg volume)
  have hTranslated := (hPres.integrableOn_comp_preimage F.measurableEmbedding).mpr hInt
  have hPre : (fun z : ℝ => e - z) ⁻¹' Ico (s q) e = D := by
    ext z
    change (s q ≤ e - z ∧ e - z < e) ↔ (0 < z ∧ z ≤ e - s q)
    constructor <;> intro hz <;> constructor <;> linarith only [hz.1,hz.2]
  have hF : (F : ℝ → ℝ) = fun z => e - z := by
    funext z
    change e + -z = e - z
    exact (sub_eq_add_neg _ _).symm
  change IntegrableOn (ρ ∘ (F : ℝ → ℝ)) ((F : ℝ → ℝ) ⁻¹' Ico (s q) e) at hTranslated
  rw [hF,hPre] at hTranslated
  have hp (z : ℝ) (hz : z ∈ D) : 0 < (1 / 2 : ℝ) * ρ (e - z) := by
    have ho := hNext z hz
    let v := scalarScaleInverse a b I c k (e - z)
    have hv : v ∈ I := scaleInverse_mem ho
    change 0 < (1 / 2 : ℝ) * (1 / (a v * (scalarScaleDensity a b c k v)^2))
    exact mul_pos (by norm_num) (one_div_pos.mpr
      (mul_pos (R.positive v hv) (sq_pos_of_pos (scalarScaleDensity_pos a b c hk v))))
  exact ⟨he,exists_positive_integrable_extension measurableSet_Ioc _ hTarget hp (hTranslated.const_mul _)⟩

end InterlacingDiffusions
