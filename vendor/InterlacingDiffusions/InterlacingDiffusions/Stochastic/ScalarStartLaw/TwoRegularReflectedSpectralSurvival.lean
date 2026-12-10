module

public import InterlacingDiffusions.Analysis.SpectralSurvivalAsymptotic
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralGroundLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedSpectralExpansion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperKernel

/-! The finite-speed survival series of §3.9.1 for the actual
collision-killed two-wall reflected diffusion. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 450000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory InnerProductSpace
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "ν" => scalarSpeedMeasure a b I ((l+u)/2) 1
local notation "q" => F.reflectedRelativeDensity hlu hNull Lb hb R
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "p" => F.twoRegularUpperScalarDensity hlu hNull Lb hb R
local notation "K[" n "]" => F.actualTwoRegularUpperAmbientKernel (m := n) hlu hNull Lb hb R

/-- Changing the reference measure from Lebesgue to speed gives the
survival mass of the actual reflected Karlin–McGregor row. -/
theorem actualTwoRegularUpperAmbientKernel_real_univ_eq_spectralIntegral {n : ℕ}
    (t : ℝ≥0) (ht : 0 < t) (x : interiorStrictChamber J (n+1)) :
    Measure.real (K[n+1] t x.val) univ =
      ∫ y, determinantKernel (q t) x.val y ∂orderedSpectralMeasure ν (n+1) := by
  let w := scalarSpeedWeight a b I ((l+u)/2) 1
  let W (y : Fin (n+1) → ℝ) := ∏ i, w (y i)
  let M := (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1))
  have hOne : (0 : ℝ) < 1 := zero_lt_one
  have hc : (l+u)/2 ∈ I := ⟨by linarith,by linarith⟩
  have hwm : Measurable w := scalarSpeedWeight_measurable R hc hOne
  have hw₀ (y : ℝ) : 0 ≤ w y := scalarSpeedWeight_nonneg R hOne y
  have hWm : Measurable W := Finset.measurable_fun_prod _ (fun i _ => hwm.comp (measurable_pi_apply i))
  have hW₀ (y : Fin (n+1) → ℝ) : 0 ≤ W y := Finset.prod_nonneg (fun i _ => hw₀ (y i))
  have hν : ν = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (w y)) := by
    rw [scalarSpeedMeasure,← withDensity_indicator measurableSet_Ioo]
    congr 1
    funext y
    by_cases hy : y ∈ I
    · rw [indicator_of_mem hy]
    · simp [w,scalarSpeedWeight,indicator_of_notMem hy]
  have hRef : (Measure.pi (fun _ : Fin (n+1) => volume.restrict I)).restrict (strictChamber (n+1)) = M := by
    rw [← Measure.restrict_pi_pi,← scalarInteriorProduct_eq_pi,← volume_pi,
      Measure.restrict_restrict (measurableSet_strictChamber (n+1))]
    rfl
  have hSpeed : orderedSpectralMeasure ν (n+1) =
      M.withDensity (fun y => ENNReal.ofReal (W y)) := by
    rw [orderedSpectralMeasure,hν, pi_withDensity_scalar _ _ (fun _ => hwm.ennreal_ofReal),
      restrict_withDensity (measurableSet_strictChamber (n+1)),hRef]
    congr 1
    funext y
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => hw₀ (y i))).symm
  have hScalar (z y : ℝ) : p t z y = w y * q t z y := by
    change p t z y = scalarSpeedWeight a b I ((l+u)/2) 1 y * q t z y
    by_cases hy : y ∈ I
    · rw [twoRegularUpperScalarDensity,indicator_of_mem hy,scalarSpeedWeight,indicator_of_mem hy]
      rfl
    · rw [twoRegularUpperScalarDensity,indicator_of_notMem hy,scalarSpeedWeight,
        indicator_of_notMem hy,zero_mul]
  have hDet (y : Fin (n+1) → ℝ) :
      determinantKernel (p t) x.val y = W y * determinantKernel (q t) x.val y := by
    simp_rw [determinantKernel,hScalar]
    exact Matrix.det_mul_row (fun i => w (y i)) (Matrix.of (fun i j => q t (x.val i) (y j)))
  have hSign : 0 ≤ᵐ[M] determinantKernel (p t) x.val :=
    (F.actualTwoRegularUpperKernel_properties hlu hNull Lb hb R ht x).1
  have hm : Measurable fun y => ENNReal.ofReal (determinantKernel (p t) x.val y) :=
    ((F.measurable_determinant_twoRegularUpperScalarDensity hlu hNull Lb hb R ht).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  calc
    Measure.real (K[n+1] t x.val) univ = ∫ _y, (1 : ℝ) ∂K[n+1] t x.val := by simp [integral_const]
    _ = ∫ y, determinantKernel (p t) x.val y ∂M := by
      rw [F.actualTwoRegularUpperAmbientKernel_apply hlu hNull Lb hb R ht x.val,
        integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hSign] with y hy
      change (ENNReal.ofReal (determinantKernel (p t) x.val y)).toReal * 1 = _
      rw [ENNReal.toReal_ofReal hy,mul_one]
    _ = _ := by
      rw [hSpeed,integral_withDensity_eq_integral_toReal_smul hWm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hW₀ _),smul_eq_mul,hDet]

include R in
private theorem ae_mem_reflectedPhysicalInterval : ∀ᵐ y ∂ν, y ∈ J := by
  have h := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R)
  filter_upwards [h] with y hy
  exact Ioo_subset_Icc_self hy

include R in
private theorem reflectedSpectralRepresentatives
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) J)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ)) :
    (∀ j, Measurable ((J).indicator (φ j))) ∧
    (∀ j, ContinuousOn ((J).indicator (φ j)) J) ∧
    ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (((J).indicator (φ j) y : ℝ) : ℂ) := by
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
  · rw [← Set.piecewise_eq_indicator]
    exact (hφ j).measurable_piecewise continuousOn_const measurableSet_Icc
  · exact (hφ j).congr fun _ hy => indicator_of_mem hy _
  · filter_upwards [hRep j,ae_mem_reflectedPhysicalInterval R] with y he hy
    rw [indicator_of_mem hy]
    exact he

private theorem spectralDeterminant_closedIndicator_eq {n : ℕ}
    (φ : Fin n → ℝ → ℝ) (y : Fin n → ℝ) (hy : ∀ j, y j ∈ J) :
    spectralDeterminant (fun i => (J).indicator (φ i)) y = spectralDeterminant φ y := by
  unfold spectralDeterminant
  congr 1
  ext i j
  exact indicator_of_mem (hy j) _

private theorem reflectedRelativeDensity_spectral_hasSum_real
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) J)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ} (ht : 0 < t)
    (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) :
    HasSum (fun j => Real.exp (-lam j*t)*(J).indicator (φ j) x*(J).indicator (φ j) y)
      (q t.toNNReal x y) := by
  let ψ (j : ℕ) := (J).indicator (φ j)
  obtain ⟨_,hCont,hRep'⟩ := reflectedSpectralRepresentatives R e φ hφ hRep
  have h := reflectedRelativeDensity_spectral_hasSum F hlu hNull Lb hb R e ψ lam hCont hRep' hEigen
    (t := t.toNNReal) (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ ⟨y,hy⟩
  simpa only [Real.coe_toNNReal t ht.le] using h

/-- The survival mass of the actual reflected upper law has the
finite-speed spectral series (40). -/
theorem actualTwoRegularUpperAmbientKernel_spectral_survival_hasSum {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) J)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t) (x : interiorStrictChamber J (n+1)) :
    HasSum (fun j : powersetCard ℕ (n+1) => spectralChamberExpansionCoefficient lam φ (t : ℝ) x.val j *
      ∫ y, spectralFeatureMinor φ j y ∂orderedSpectralMeasure ν (n+1))
      (Measure.real (K[n+1] t x.val) univ) := by
  let ψ (j : ℕ) := (J).indicator (φ j)
  let : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlu E
  let : NullSingletonClass ν := by unfold scalarSpeedMeasure; infer_instance
  let d (t : ℝ) := q t.toNNReal
  have hSupport := ae_mem_reflectedPhysicalInterval R
  obtain ⟨hMeas,_,hψRep⟩ := reflectedSpectralRepresentatives R e φ hφ hRep
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives ν e ψ hψRep
  have hSeries (r : ℝ) (hr : 0 < r) (z : ℝ) (hz : z ∈ J) (w : ℝ) (hw : w ∈ J) :
      HasSum (fun j => Real.exp (-lam j*r)*ψ j z*ψ j w) (d r z w) :=
    reflectedRelativeDensity_spectral_hasSum_real F hlu hNull Lb hb R e φ lam
      hφ hRep hEigen hr z hz w hw
  have hSum := (determinantKernel_spectral_survival_hasSum ν J hSupport lam ψ d hSeries
    hMeas hLp hOrth (t := (t : ℝ)) (NNReal.coe_pos.mpr ht) x.val x.property.2).2
  have hMinor (j : powersetCard ℕ (n+1)) (y : Fin (n+1) → ℝ) (hy : ∀ i, y i ∈ J) :
      spectralFeatureMinor ψ j y = spectralFeatureMinor φ j y :=
    spectralDeterminant_closedIndicator_eq (fun i => φ (powersetCard.ofFinEmbEquiv.symm j i)) y hy
  have hInt (j : powersetCard ℕ (n+1)) :
      (∫ y, spectralFeatureMinor ψ j y ∂orderedSpectralMeasure ν (n+1)) =
        ∫ y, spectralFeatureMinor φ j y ∂orderedSpectralMeasure ν (n+1) := by
    apply integral_congr_ae
    filter_upwards [ae_orderedSpectralMeasure_interior (n := n+1) ν hSupport] with y hy
    exact hMinor j y hy.2
  have hX (j : powersetCard ℕ (n+1)) := hMinor j x.val x.property.2
  rw [F.actualTwoRegularUpperAmbientKernel_real_univ_eq_spectralIntegral hlu hNull Lb hb R t ht x]
  simpa only [d,Real.toNNReal_coe,spectralChamberExpansionCoefficient,hInt,hX] using hSum

/-- The normalized survival mass of the original reflected and
collision-killed law converges to the first determinant times its
integral, uniformly on compact strict starts in the closed interval. -/
theorem tendstoUniformlyOn_actualTwoRegularUpperAmbientKernel_survival {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) J)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    (hLam : StrictMono lam)
    {C : Set (Fin (n+1) → ℝ)} (hC : IsCompact C)
    (hStrict : C ⊆ interiorStrictChamber J (n+1)) :
    TendstoUniformlyOn
      (fun (t : ℝ) (x : Fin (n+1) → ℝ) => Real.exp ((∑ i : Fin (n+1), lam i.val)*t) *
        Measure.real (K[n+1] t.toNNReal x) univ)
      (fun x => spectralDeterminant (fun i : Fin (n+1) => φ i.val) x *
        ∫ y, spectralDeterminant (fun i : Fin (n+1) => φ i.val) y ∂orderedSpectralMeasure ν (n+1))
      atTop C := by
  let ψ (j : ℕ) := (J).indicator (φ j)
  let : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlu E
  let : NullSingletonClass ν := by unfold scalarSpeedMeasure; infer_instance
  let d (t : ℝ) := q t.toNNReal
  have hSupport := ae_mem_reflectedPhysicalInterval R
  obtain ⟨hMeas,_,hψRep⟩ := reflectedSpectralRepresentatives R e φ hφ hRep
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives ν e ψ hψRep
  have hCont : ContinuousOn (uncurry (d (2*1))) (J ×ˢ J) :=
    (reflectedRelativeDensity_continuous_space F hlu hNull Lb hb R
      (Real.toNNReal_pos.mpr (by norm_num : 0 < (2:ℝ)*1))).continuousOn
  have hSeries (r : ℝ) (hr : 0 < r) (z : ℝ) (hz : z ∈ J) (w : ℝ) (hw : w ∈ J) :
      HasSum (fun j => Real.exp (-lam j*r)*ψ j z*ψ j w) (d r z w) :=
    reflectedRelativeDensity_spectral_hasSum_real F hlu hNull Lb hb R e φ lam
      hφ hRep hEigen hr z hz w hw
  have hLim := tendstoUniformlyOn_spectral_survival_ground ν J hSupport lam hLam ψ d hSeries
    hMeas hLp hOrth (s := 1) zero_lt_one hCont hC (fun _ hx => (hStrict hx).2)
  have hInt :
      (∫ y, spectralDeterminant (fun i : Fin (n+1) => ψ i.val) y ∂orderedSpectralMeasure ν (n+1)) =
        ∫ y, spectralDeterminant (fun i : Fin (n+1) => φ i.val) y ∂orderedSpectralMeasure ν (n+1) := by
    apply integral_congr_ae
    filter_upwards [ae_orderedSpectralMeasure_interior (n := n+1) ν hSupport] with y hy
    exact spectralDeterminant_closedIndicator_eq (fun i => φ i.val) y hy.2
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),Metric.tendstoUniformlyOn_iff.mp hLim ε hε]
    with t ht hNear x hx
  have hLaw := F.actualTwoRegularUpperAmbientKernel_real_univ_eq_spectralIntegral hlu hNull Lb hb R
    t.toNNReal (Real.toNNReal_pos.mpr ht) ⟨x,hStrict hx⟩
  change Measure.real (K[n+1] t.toNNReal x) univ =
    ∫ y, determinantKernel (d t) x y ∂orderedSpectralMeasure ν (n+1) at hLaw
  have hDet : spectralDeterminant (fun i : Fin (n+1) => ψ i.val) x =
      spectralDeterminant (fun i : Fin (n+1) => φ i.val) x :=
    spectralDeterminant_closedIndicator_eq (fun i => φ i.val) x (hStrict hx).2
  simpa only [hDet,hInt,← hLaw] using hNear x hx

/-- The spectral survival series converges uniformly at each positive
time on compact sets of strict starts in the closed physical interval. -/
theorem tendstoUniformlyOn_actualTwoRegularUpperAmbientKernel_spectral_survival {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) J)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t) {C : Set (Fin (n+1) → ℝ)} (hC : IsCompact C)
    (hStrict : C ⊆ interiorStrictChamber J (n+1)) :
    TendstoUniformlyOn (fun N x => ∑ s ∈ spectralSelectionsBelow (n+1) N,
      spectralChamberExpansionCoefficient lam φ (t : ℝ) x s *
        ∫ y, spectralFeatureMinor φ s y ∂orderedSpectralMeasure ν (n+1))
      (fun x => Measure.real (K[n+1] t x) univ) atTop C := by
  let ψ (j : ℕ) := (J).indicator (φ j)
  let : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlu E
  let : NullSingletonClass ν := by unfold scalarSpeedMeasure; infer_instance
  let d (r : ℝ) := q r.toNNReal
  have hSupport := ae_mem_reflectedPhysicalInterval R
  obtain ⟨hMeas,hψ,hψRep⟩ := reflectedSpectralRepresentatives R e φ hφ hRep
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives ν e ψ hψRep
  have h₂ : 0 < (2*(t : ℝ)).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  have hCont : ContinuousOn (uncurry (d (2*(t : ℝ)))) (J ×ˢ J) :=
    (F.reflectedRelativeDensity_continuous_space hlu hNull Lb hb R h₂).continuousOn
  have hSeries (r : ℝ) (hr : 0 < r) (z : ℝ) (hz : z ∈ J) (w : ℝ) (hw : w ∈ J) :
      HasSum (fun j => Real.exp (-lam j*r)*ψ j z*ψ j w) (d r z w) :=
    reflectedRelativeDensity_spectral_hasSum_real F hlu hNull Lb hb R e φ lam
      hφ hRep hEigen hr z hz w hw
  have h := tendstoUniformlyOn_determinantKernel_spectral_survival ν J hSupport
    lam ψ d hSeries hMeas hLp hOrth hψ (t := (t : ℝ)) (NNReal.coe_pos.mpr ht) hCont
    C hC (fun _ hx => (hStrict hx).2)
  have hInt (s : powersetCard ℕ (n+1)) :
      (∫ y, spectralFeatureMinor ψ s y ∂orderedSpectralMeasure ν (n+1)) =
        ∫ y, spectralFeatureMinor φ s y ∂orderedSpectralMeasure ν (n+1) := by
    apply integral_congr_ae
    filter_upwards [ae_orderedSpectralMeasure_interior (n := n+1) ν hSupport] with y hy
    exact spectralDeterminant_closedIndicator_eq (fun i => φ (powersetCard.ofFinEmbEquiv.symm s i)) y hy.2
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with N hNear x hx
  have hX (s : powersetCard ℕ (n+1)) : spectralFeatureMinor ψ s x = spectralFeatureMinor φ s x :=
    spectralDeterminant_closedIndicator_eq (fun i => φ (powersetCard.ofFinEmbEquiv.symm s i))
      x (hStrict hx).2
  have hLaw := F.actualTwoRegularUpperAmbientKernel_real_univ_eq_spectralIntegral hlu hNull Lb hb R
    t ht ⟨x,hStrict hx⟩
  simpa only [d,Real.toNNReal_coe,spectralChamberExpansionCoefficient,hX,hInt,← hLaw] using hNear x hx

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
