module

public import InterlacingDiffusions.Analysis.SpectralGroundStateOperator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralSurvivalLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedSpectralExpansion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperKernel
import Mathlib.Tactic

/-! The actual ground eigenfunction for the collision-killed upper law
with both scalar endpoints reflecting. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory BoundedContinuousFunction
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
local notation "p" => F.twoRegularUpperScalarDensity hlu hNull Lb hb R
local notation "K" => F.actualTwoRegularUpperAmbientKernel hlu hNull Lb hb R
local notation "L" => F.actualTwoRegularUpperKernel hlu hNull Lb hb R
local notation "κ" => F.ambientReflectedTimeKernel hlu hNull Lb hb

/-- The reflected speed density has the original scalar initial trace
for bounded continuous tests, including at the reflecting walls. -/
theorem reflectedRelativeDensity_initial_trace
    (x : ℝ) (hx : x ∈ J) (g : ℝ → ℝ) (hg : Continuous g) (hBnd : ∀ y, ‖g y‖ ≤ 1) :
    Tendsto (fun t : ℝ => ∫ y, q t.toNNReal x y*g y ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ 2
    (fun x y => by
      change dist (g x) (g y) ≤ 2
      exact (dist_le_norm_add_norm _ _).trans (by linarith only [hBnd x,hBnd y]))
  have hC : Continuous (fun t : ℝ≥0 => F.reflectedAction hlu G t x) :=
    (F.reflectedAction_continuous_ambient hlu hNull Lb hb G).comp (continuous_id.prodMk continuous_const)
  have h0 : F.reflectedAction hlu G ((0 : ℝ≥0) : ℝ) x = g x := by
    rw [← F.integral_ambientReflectedTimeKernel hlu hNull Lb hb G 0 x,
      F.ambientReflectedTimeKernel_zero_of_mem hlu hNull Lb hb hx,integral_dirac]
    rfl
  have ht : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
    simpa only [Real.toNNReal_zero,id_eq] using tendsto_real_toNNReal
      (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
  have hL := hC.continuousAt (x := (0 : ℝ≥0))
  rw [ContinuousAt,h0] at hL
  apply (hL.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  change F.reflectedAction hlu G t.toNNReal x = _
  have hMeas : Measurable (q t.toNNReal x) :=
    ((F.reflectedRelativeDensity_continuous_space hlu hNull Lb hb R ht').comp
      (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x,y)))).measurable
  rw [← F.integral_ambientReflectedTimeKernel hlu hNull Lb hb G t.toNNReal x,
    F.ambientReflectedTimeKernel_eq_reflectedRelativeDensity hlu hNull Lb hb R ht' x,
    integral_withDensity_eq_integral_toReal_smul hMeas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (F.reflectedRelativeDensity_nonneg hlu hNull Lb hb R ht' x _),smul_eq_mul]
  rfl

set_option maxHeartbeats 900000 in
/-- The actual reflected chamber row has the signed speed determinant
and agrees with the canonical speed kernel at every strict start. -/
theorem twoRegularUpperAmbientKernel_spectral_row {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber J (n+1)) :
    (0 ≤ᵐ[orderedSpectralMeasure ν (n+1)] determinantKernel (q t) x.val) ∧
      K t x.val = spectralKMKernel ν (q t) x.val := by
  let w := scalarSpeedWeight a b I ((l+u)/2) 1
  let M := (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1))
  let W (y : Fin (n+1) → ℝ) := ∏ i, w (y i)
  let V := orderedSpectralMeasure ν (n+1)
  have hOne : (0 : ℝ) < 1 := zero_lt_one
  have hc : (l+u)/2 ∈ I := ⟨by linarith,by linarith⟩
  have hm := scalarSpeedWeight_measurable R hc hOne
  have hw₀ (z : ℝ) : 0 ≤ w z := scalarSpeedWeight_nonneg R hOne z
  have hWm : Measurable W := Finset.measurable_fun_prod _ (fun i _ => hm.comp (measurable_pi_apply i))
  have hν : ν = (volume.restrict I).withDensity (fun z => ENNReal.ofReal (w z)) := by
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
  have hSpeed : V = M.withDensity (fun y => ENNReal.ofReal (W y)) := by
    rw [show V = orderedSpectralMeasure ν (n+1) from rfl,orderedSpectralMeasure,hν,
      pi_withDensity_scalar _ _ (fun _ => hm.ennreal_ofReal),
      restrict_withDensity (measurableSet_strictChamber (n+1)),hRef]
    congr 1
    funext y
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => hw₀ (y i))).symm
  have hScalar (z y : ℝ) : p t z y = w y*q t z y := by
    change p t z y = scalarSpeedWeight a b I ((l+u)/2) 1 y * q t z y
    by_cases hy : y ∈ I
    · rw [twoRegularUpperScalarDensity,indicator_of_mem hy,scalarSpeedWeight,indicator_of_mem hy]
      rfl
    · rw [twoRegularUpperScalarDensity,indicator_of_notMem hy,scalarSpeedWeight,
        indicator_of_notMem hy,zero_mul]
  have hDet (y : Fin (n+1) → ℝ) :
      determinantKernel (p t) x.val y = W y*determinantKernel (q t) x.val y := by
    simp_rw [determinantKernel,hScalar]
    exact Matrix.det_mul_row (fun i => w (y i)) (Matrix.of (fun i j => q t (x.val i) (y j)))
  have hAC : V ≪ M := by rw [hSpeed]; exact withDensity_absolutelyContinuous _ _
  have hSignP := (F.actualTwoRegularUpperKernel_properties hlu hNull Lb hb R ht x).1
  have hqM := (F.reflectedRelativeDensity_continuous_space hlu hNull Lb hb R ht).measurable
  refine ⟨?_,?_⟩
  · filter_upwards [hAC.ae_le hSignP,
      (ae_restrict_mem (isOpen_interiorStrictChamber isOpen_Ioo (n+1)).measurableSet).filter_mono
        hAC.ae_le] with y hy hY
    have hPos : 0 < W y := Finset.prod_pos (fun i _ => by
      change 0 < (I).indicator (scalarSpeedDensity a b ((l+u)/2) 1) (y i)
      rw [indicator_of_mem (hY.2 i)]
      exact R.speedDensity_pos hOne (hY.2 i))
    change 0 ≤ determinantKernel (p t) x.val y at hy
    rw [hDet] at hy
    exact nonneg_of_mul_nonneg_right hy hPos
  · have hKm : Measurable (fun y => ENNReal.ofReal (determinantKernel (q t) x.val y)) :=
      ((measurable_uncurry_spectralKM_determinant hqM).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [F.actualTwoRegularUpperAmbientKernel_apply hlu hNull Lb hb R ht x.val,
      spectralKMKernel_apply ν hqM,show orderedSpectralMeasure ν (n+1) = V from rfl,
      hSpeed,← withDensity_mul _ hWm.ennreal_ofReal hKm]
    apply withDensity_congr_ae
    exact ae_of_all _ fun y => by
      change ENNReal.ofReal (determinantKernel (p t) x.val y) =
        ENNReal.ofReal (W y) * ENNReal.ofReal (determinantKernel (q t) x.val y)
      rw [hDet,ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hw₀ (y i))]

set_option maxHeartbeats 1300000 in
/-- Corollary 3.37 for the actual two-regular reflected diffusion:
the oriented first determinant is strictly positive on the open
chamber and attains the norm of the speed L² operator. The typed
eigenrelation includes starts at either reflecting endpoint. -/
theorem actualTwoRegularUpperSpectralDeterminant_is_ground_state {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hlam : StrictMono lam) (hφ : ∀ j, ContinuousOn (φ j) J)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      F.reflectedL2Operator hlu hNull Lb hb t (e j) =
        (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      let H (x : Fin (n+1) → ℝ) := s*spectralDeterminant (fun i : Fin (n+1) => φ i.val) x
      let M := orderedSpectralMeasure ν (n+1)
      let ρ (t : ℝ≥0) := Real.exp (-(∑ i : Fin (n+1), lam i.val)*(t : ℝ))
      ∃ hL2 : MemLp H 2 M,
        (∀ x ∈ interiorStrictChamber I (n+1), 0 < H x) ∧
        (∫ y, (H y)^2 ∂M) = 1 ∧
        (∀ (t : ℝ≥0) (x : interiorStrictChamber J (n+1)),
          Integrable (fun y : interiorStrictChamber J (n+1) => H y.val) (L t x) ∧
          (∫ y : interiorStrictChamber J (n+1), H y.val ∂L t x) = ρ t*H x.val) ∧
        ∀ (t : ℝ≥0), 0 < t →
          ∃ A : Lp ℝ 2 M →L[ℝ] Lp ℝ 2 M,
            (∀ f : Lp ℝ 2 M, A f =ᵐ[M] fun x => ∫ y, f y ∂K t x) ∧
            A (hL2.toLp H) = ρ t • hL2.toLp H ∧ ‖A‖ = ρ t := by
  let DT := interiorStrictChamber J (n+1)
  let DO := interiorStrictChamber I (n+1)
  let M := orderedSpectralMeasure ν (n+1)
  let ρ (t : ℝ≥0) := Real.exp (-(∑ i : Fin (n+1), lam i.val)*(t : ℝ))
  let Q (t : ℝ) := q t.toNNReal
  let : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlu E
  let : NullSingletonClass ν := by unfold scalarSpeedMeasure; infer_instance
  have hc : (l+u)/2 ∈ I := ⟨by linarith,by linarith⟩
  have hOne : (0 : ℝ) < 1 := zero_lt_one
  have hI : ∀ᵐ y ∂ν, y ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  have hJ : ∀ᵐ y ∂ν, y ∈ J := hI.mono fun _ hy => Ioo_subset_Icc_self hy
  have hDO : ∀ᵐ y ∂M, y ∈ DO := ae_orderedSpectralMeasure_interior ν hI
  have hDT : ∀ᵐ y ∂M, y ∈ DT := ae_orderedSpectralMeasure_interior ν hJ
  have hSeries (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) :
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, Real.exp (-lam j*t)*φ j x*φ j y)
        atTop (𝓝 (Q t x y)) := by
    simpa only [Q,Real.coe_toNNReal t ht.le] using
      (F.reflectedRelativeDensity_spectral_hasSum hlu hNull Lb hb R e φ lam hφ hRep hEigen
        (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ ⟨y,hy⟩).tendsto_sum_nat
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives ν e φ hRep
  have hRow (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ J) :=
    memLp_scalar_spectralRow_and_eigen_of_expansion ν J hJ lam φ Q hSeries hLp hOrth ht hx
  have hSignOpen (t : ℝ) (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : x ∈ DO) :
      0 ≤ᵐ[M] determinantKernel (Q t) x :=
    (F.twoRegularUpperAmbientKernel_spectral_row hlu hNull Lb hb R (Real.toNNReal_pos.mpr ht)
      ⟨x,hx.1,fun i => Ioo_subset_Icc_self (hx.2 i)⟩).1
  have hQC (x : ℝ) (_ : x ∈ I) : ContinuousOn (Q 1 x) I :=
    ((F.reflectedRelativeDensity_continuous_space hlu hNull Lb hb R
      (Real.toNNReal_pos.mpr zero_lt_one)).comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨s,hs,hPos⟩ :=
    exists_sign_spectralDeterminant_pos_of_scalar_initial_trace ν I isOpen_Ioo (convex_Ioo l u)
      hI (fun x hx U hU hxU => scalarSpeedMeasure_pos_of_interior_open R hc hOne hx hU hxU)
      lam hlam φ Q
      (fun t ht x hx y hy => hSeries t ht x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy))
      hLp hOrth (fun i => (hφ i.val).mono Ioo_subset_Icc_self)
      (fun t ht x hx => (hRow t ht x (Ioo_subset_Icc_self hx)).1.integrable (by norm_num))
      (fun x hx => F.reflectedRelativeDensity_initial_trace hlu hNull Lb hb R x (Ioo_subset_Icc_self hx))
      hSignOpen (t₀ := 1) zero_lt_one hQC
  let H₀ := spectralDeterminant (fun i : Fin (n+1) => φ i.val)
  let H (x : Fin (n+1) → ℝ) := s*H₀ x
  let ψ (j : ℕ) := (I).indicator (φ j)
  obtain ⟨hψM,_,hψR⟩ := scalarSpectralRepresentatives_indicator_contract R e φ
    (fun j => (hφ j).mono Ioo_subset_Icc_self) hRep
  obtain ⟨hψLp,_⟩ := memLp_orthonormal_real_spectral_representatives ν e ψ hψR
  have hL2 : MemLp H 2 M := by
    apply ((memLp_spectralDeterminant ν (fun i : Fin (n+1) => ψ i.val)
      (fun i => hψM i.val) (fun i => hψLp i.val)).const_mul s).ae_eq
    filter_upwards [hDO] with y hy
    change s*spectralDeterminant (fun i : Fin (n+1) => ψ i.val) y = s*H₀ y
    congr 1
    unfold H₀ spectralDeterminant
    congr 1
    ext i j
    exact indicator_of_mem (hy.2 j) _
  have hNorm₀ : (∫ y, (H₀ y)^2 ∂M) = 1 :=
    integral_selected_spectralDeterminant_sq_eq_one ν φ Fin.val Fin.val_injective
      (fun i j => (hLp i).integrable_mul (hLp j)) hOrth
  have hNorm : (∫ y, (H y)^2 ∂M) = 1 := by
    simp_rw [H,mul_pow,integral_const_mul,hNorm₀]
    rcases hs with rfl | rfl <;> norm_num
  have hNe : ¬ H =ᵐ[M] 0 := by
    intro hz
    have hZero : (∫ y, (H y)^2 ∂M) = 0 := by
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      change H y = 0 at hy
      rw [hy,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact one_ne_zero (hNorm.symm.trans hZero)
  have hAmbient (t : ℝ≥0) (ht : 0 < t) (x : DT) :
      Integrable H (spectralKMKernel ν (q t) x.val) ∧
      (∫ y, H y ∂spectralKMKernel ν (q t) x.val) = ρ t*H x.val := by
    have hRel (i j : Fin (n+1)) := (hRow (t : ℝ) (NNReal.coe_pos.mpr ht) _ (x.property.2 i)).2 j.val
    have hInt (i j : Fin (n+1)) :
        Integrable (fun y => q t (x.val i) y*φ j.val y) ν := by
      simpa only [Q,Real.toNNReal_coe] using (hRel i j).1
    have hE (i j : Fin (n+1)) :
        (∫ y, q t (x.val i) y*φ j.val y ∂ν) = Real.exp (-lam j.val*(t : ℝ))*φ j.val (x.val i) := by
      simpa only [Q,Real.toNNReal_coe] using (hRel i j).2
    have hM := (F.reflectedRelativeDensity_continuous_space hlu hNull Lb hb R ht).measurable
    have hSign := (F.twoRegularUpperAmbientKernel_spectral_row hlu hNull Lb hb R ht x).1
    refine ⟨(integrable_spectralDeterminant_kernel ν hM _ x.val hInt hSign).const_mul s,?_⟩
    simp only [H,integral_const_mul,H₀]
    rw [integral_spectralDeterminant_kernel_eigen ν hM _ _ x.val hInt hE hSign,
      ← Real.exp_sum,← Finset.sum_mul,Finset.sum_neg_distrib]
    exact mul_left_comm s (ρ t) (H₀ x.val)
  have hTyped (t : ℝ≥0) (x : DT) :
      Integrable (fun y : DT => H y.val) (L t x) ∧
      (∫ y : DT, H y.val ∂L t x) = ρ t*H x.val := by
    by_cases ht : 0 < t
    · have he := F.map_actualTwoRegularUpperKernel_eq_ambient hlu hNull Lb hb R ht x
      rw [(F.twoRegularUpperAmbientKernel_spectral_row hlu hNull Lb hb R ht x).2] at he
      have h := hAmbient t ht x
      rw [← he] at h
      exact ⟨(integrable_map_measure h.1.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp h.1,
        (integral_map measurable_subtype_coe.aemeasurable h.1.aestronglyMeasurable).symm.trans h.2⟩
    · have h0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      simp only [actualTwoRegularUpperKernel_zero,Kernel.id_apply,ρ,NNReal.coe_zero,mul_zero,
        Real.exp_zero,one_mul]
      exact ⟨integrable_dirac (by simp),integral_dirac _ _⟩
  refine ⟨s,hs,hL2,hPos,hNorm,hTyped,?_⟩
  intro t ht
  have hSym := ae_determinantKernel_symm_of_speed_symm (n := n+1) ν hJ
    (fun x _ y _ => F.reflectedRelativeDensity_symm hlu hNull Lb hb R t x y)
  have hM := (F.reflectedRelativeDensity_continuous_space hlu hNull Lb hb R ht).measurable
  have hEigAE : ∀ᵐ x ∂M, Integrable H (spectralKMKernel ν (q t) x) ∧
      (∫ y, H y ∂spectralKMKernel ν (q t) x) = ρ t*H x := hDT.mono fun x hx => hAmbient t ht ⟨x,hx⟩
  obtain ⟨A,hA,_,hNormA⟩ := exists_spectralKMKernelL2Operator ν hM hSym hL2.aestronglyMeasurable
    (hDO.mono hPos) (Real.exp_pos _).le hEigAE
  have hAE (f : Lp ℝ 2 M) : A f =ᵐ[M] fun x => ∫ y, f y ∂K t x := by
    filter_upwards [hDT,hA f] with x hx he
    rwa [← (F.twoRegularUpperAmbientKernel_spectral_row hlu hNull Lb hb R ht ⟨x,hx⟩).2] at he
  obtain ⟨hA₁,hA₂⟩ := hNormA hL2 hNe
  exact ⟨A,hAE,hA₁,hA₂⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
