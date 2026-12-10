module

public import InterlacingDiffusions.Stochastic.FellerNaturalScaleClock
public import InterlacingDiffusions.Stochastic.FoldedBrownianClock
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! At a possibly singular regular lower endpoint, the source scale
coordinate has a real left edge and the exact reciprocal unit-Brownian
clock coefficient extends to a positive globally integrable weight.
The artificial upper bound can be any interior reference point. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions

theorem ScalarDiffusionRegularOn.lower_scale_slice_eq_Ioc
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤) :
    let s := scalarScalePrimitive a b c k
    let e := sInf (s '' I)
    e < s q ∧ s '' (I ∩ Iic q) = Ioc e (s q) := by
  let s := scalarScalePrimitive a b c k
  let e := sInf (s '' I)
  obtain ⟨B,hB⟩ := R.exists_scalePrimitive_lowerBound_of_lowerSigma_lt_top hc hk hq hSigma
  have hBdd : BddBelow (s '' I) := by
    refine ⟨B,?_⟩
    rintro _ ⟨z,hz,he'⟩
    rw [← he']
    exact hB z hz
  have hne : (s '' I).Nonempty := ⟨s q,q,hq,rfl⟩
  have hLt (v : ℝ) (hv : v ∈ I) : e < s v := by
    obtain ⟨l,r,hlv,hvr,hSeg⟩ := scalar_open_interval_margin R.isOpen hv
    have hl : l ∈ I := hSeg ⟨le_rfl,(hlv.trans hvr).le⟩
    exact (csInf_le hBdd (mem_image_of_mem s hl)).trans_lt
      (R.scalePrimitive_strictMonoOn hc hk hl hv hlv)
  refine ⟨hLt q hq,?_⟩
  ext z
  constructor
  · rintro ⟨v,⟨hv,hvq⟩,rfl⟩
    exact ⟨hLt v hv,(R.scalePrimitive_strictMonoOn hc hk).monotoneOn hv hq hvq⟩
  · intro hz
    obtain ⟨_,⟨l,hl,rfl⟩,hlz⟩ := exists_lt_of_csInf_lt hne hz.1
    have hlq : l < q := (R.scalePrimitive_strictMonoOn hc hk).lt_iff_lt hl hq |>.mp (hlz.trans_le hz.2)
    have hMem : z ∈ s '' Icc l q := by
      rw [R.scalePrimitive_image_segment hc hk hlq.le (R.ordConnected.out hl hq)]
      exact ⟨hlz.le,hz.2⟩
    obtain ⟨v,hv,hVz⟩ := hMem
    exact ⟨v,⟨R.ordConnected.out hl hq hv,hv.2⟩,hVz⟩

theorem exists_positive_integrable_extension {D : Set ℝ} (hD : MeasurableSet D)
    (g : ℝ → ℝ) (hg : ContinuousOn g D) (hgpos : ∀ z ∈ D, 0 < g z)
    (hInt : IntegrableOn g D) :
    ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f volume ∧ (∀ z, 0 < f z) ∧ EqOn f g D := by
  classical
  let b : ℝ → ℝ := fun z => Real.exp (-z^2)
  let f := D.piecewise g b
  have hb : Continuous b := by fun_prop
  have hbI : Integrable b volume := by
    simpa only [b,neg_mul,one_mul] using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 from zero_lt_one)
  have hEq : f = D.indicator g + Dᶜ.indicator b := by
    funext z
    by_cases hz : z ∈ D <;> simp [f,hz]
  refine ⟨f,hg.measurable_piecewise hb.continuousOn hD,?_,?_,fun z hz => piecewise_eq_of_mem D g b hz⟩
  · rw [hEq]
    exact (hInt.integrable_indicator hD).add ((hbI.integrableOn).integrable_indicator hD.compl)
  · intro z
    by_cases hz : z ∈ D
    · rw [show f z = g z from piecewise_eq_of_mem D g b hz]
      exact hgpos z hz
    · rw [show f z = b z from piecewise_eq_of_notMem D g b hz]
      exact Real.exp_pos _

/-- The physical lower regular endpoint admits an integrable positive
unit-Brownian clock weight with the exact source coefficient throughout
the shifted scale chart. -/
theorem ScalarDiffusionRegularOn.exists_lower_regular_clock_weight
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤)
    (hN : scalarFellerLowerN a b I c k q < ⊤) :
    let s := scalarScalePrimitive a b c k
    let e := sInf (s '' I)
    e < s q ∧ ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f volume ∧ (∀ z, 0 < f z) ∧
      ∀ z ∈ Ioc 0 (s q - e), f z = (1 / 2 : ℝ) * scalarNaturalScaleSpeedDensity a b I c k (e + z) := by
  let s := scalarScalePrimitive a b c k
  let e := sInf (s '' I)
  let D := Ioc (0 : ℝ) (s q - e)
  let ρ := scalarNaturalScaleSpeedDensity a b I c k
  obtain ⟨he,hSlice⟩ := R.lower_scale_slice_eq_Ioc hc hk hq hSigma
  have hNext : ∀ z ∈ D, e + z ∈ s '' I := by
    intro z hz
    have h : e + z ∈ Ioc e (s q) := ⟨lt_add_of_pos_right _ hz.1,by linarith [hz.2]⟩
    rw [← hSlice] at h
    exact image_mono inter_subset_left h
  have hTarget : ContinuousOn (fun z => (1 / 2 : ℝ) * ρ (e + z)) D :=
    continuousOn_const.mul ((R.naturalScaleSpeedDensity_continuousOn hc hk).comp
      (continuous_const.add continuous_id).continuousOn hNext)
  have hInt := R.integrableOn_naturalScaleSpeedDensity_lower_of_fellerN_lt_top hc hk hq hN
  change IntegrableOn ρ (s '' (I ∩ Iic q)) at hInt
  rw [hSlice] at hInt
  have hTranslated := ((measurePreserving_add_left (volume : Measure ℝ) e).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft e).measurableEmbedding).mpr hInt
  have hPre : (fun z : ℝ => e + z) ⁻¹' Ioc e (s q) = D := by
    ext z
    change (e < e + z ∧ e + z ≤ s q) ↔ (0 < z ∧ z ≤ s q - e)
    constructor <;> intro hz <;> constructor <;> linarith only [hz.1,hz.2]
  change IntegrableOn (fun z => ρ (e + z)) ((fun z => e + z) ⁻¹' Ioc e (s q)) at hTranslated
  rw [hPre] at hTranslated
  have hp (z : ℝ) (hz : z ∈ D) : 0 < (1 / 2 : ℝ) * ρ (e + z) := by
    have ho := hNext z hz
    let v := scalarScaleInverse a b I c k (e + z)
    have hv : v ∈ I := scaleInverse_mem ho
    change 0 < (1 / 2 : ℝ) * (1 / (a v * (scalarScaleDensity a b c k v)^2))
    exact mul_pos (by norm_num) (one_div_pos.mpr
      (mul_pos (R.positive v hv) (sq_pos_of_pos (scalarScaleDensity_pos a b c hk v))))
  exact ⟨he,exists_positive_integrable_extension measurableSet_Ioc _ hTarget hp (hTranslated.const_mul _)⟩

namespace Stochastic

/-- A fixed compact portion of a singular regular natural-scale interval
has the actual finite folded Brownian clock and a unique inverse at every
point in its finite time image. -/
theorem exists_foldedBrownian_clock_at_lower_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : Measurable (uncurry B))
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤)
    (hN : scalarFellerLowerN a b I c k q < ⊤) (x : ℝ) :
    let s := scalarScalePrimitive a b c k
    let e := sInf (s '' I)
    e < s q ∧ ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f volume ∧ (∀ z, 0 < f z) ∧
      (∀ z ∈ Ioc 0 (s q - e), f z = (1 / 2 : ℝ) * scalarNaturalScaleSpeedDensity a b I c k (e + z)) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => foldedBrownianClock B x f t ω) ∧
        StrictMono (fun t => foldedBrownianClock B x f t ω) ∧
        ∀ (T : ℝ≥0) (u : ℝ), u ∈ Icc 0 (foldedBrownianClock B x f T ω) →
          ∃! t : ℝ≥0, t ≤ T ∧ foldedBrownianClock B x f t ω = u := by
  obtain ⟨he,f,hM,hI,hP,hEq⟩ := R.exists_lower_regular_clock_weight hc hk hq hSigma hN
  have hC := (foldedBrownianClock_continuous_strictMono_ae hB hBm x hM hP hI).and
    (foldedBrownianClock_existsUnique_inverse_ae hB hBm x hM hP hI)
  exact ⟨he,f,hM,hI,hP,hEq,hC.mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩⟩

end Stochastic
end InterlacingDiffusions
