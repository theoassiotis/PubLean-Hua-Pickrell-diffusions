module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedSourceSDER
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedLifetimeLaw

/-! A compact mixed diffusion loses all fixed positive-time survival mass
as its starting point approaches the absorbing endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private def scaleAbsorbingBarrier (p q : ℝ) (reflectLower : Bool) (z : ℝ) : ℝ :=
  (q-p)^2 - (z - (if reflectLower then p else q))^2

private theorem scaleAbsorbingBarrier_contDiff (p q : ℝ) (reflectLower : Bool) :
    ContDiff ℝ 2 (scaleAbsorbingBarrier p q reflectLower) := by
  unfold scaleAbsorbingBarrier
  fun_prop

private theorem scaleAbsorbingBarrier_deriv (p q : ℝ) (reflectLower : Bool) (z : ℝ) :
    deriv (scaleAbsorbingBarrier p q reflectLower) z =
      -2 * (z - (if reflectLower then p else q)) := by
  let k := if reflectLower then p else q
  change deriv (fun y => (q-p)^2 - (y-k)^2) z = -2 * (z-k)
  calc
    _ = (0 : ℝ) - ((2 : ℕ) : ℝ) * (id z-k)^(2-1) * 1 :=
      ((hasDerivAt_const z ((q-p)^2)).sub (((hasDerivAt_id z).sub_const k).pow 2)).deriv
    _ = _ := by norm_num [id]

private theorem scaleAbsorbingBarrier_deriv_deriv (p q : ℝ) (reflectLower : Bool) (z : ℝ) :
    deriv (deriv (scaleAbsorbingBarrier p q reflectLower)) z = -2 := by
  rw [funext (scaleAbsorbingBarrier_deriv p q reflectLower)]
  simpa only [id_eq,mul_one] using
    (((hasDerivAt_id z).sub_const (if reflectLower then p else q)).const_mul (-2)).deriv

private theorem scaleAbsorbingBarrier_reflecting (p q : ℝ) (reflectLower : Bool) :
    deriv (scaleAbsorbingBarrier p q reflectLower) (if reflectLower then p else q) = 0 := by
  rw [scaleAbsorbingBarrier_deriv,sub_self,mul_zero]

private theorem scaleAbsorbingBarrier_absorbing (p q : ℝ) (reflectLower : Bool) :
    scaleAbsorbingBarrier p q reflectLower (if reflectLower then q else p) = 0 := by
  cases reflectLower
  · simp only [scaleAbsorbingBarrier,Bool.false_eq_true,ite_false]
    ring
  · simp [scaleAbsorbingBarrier]

private theorem scaleAbsorbingBarrier_nonneg (p q : ℝ) (reflectLower : Bool) {z : ℝ}
    (hz : z ∈ Icc p q) : 0 ≤ scaleAbsorbingBarrier p q reflectLower z := by
  unfold scaleAbsorbingBarrier
  apply sub_nonneg.mpr
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (sub_nonneg.mpr (hz.1.trans hz.2))]
  apply abs_le.mpr
  cases reflectLower <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;>
    exact ⟨by linarith [hz.1,hz.2],by linarith [hz.1,hz.2]⟩

namespace ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}

local notation "s" => scalarScalePrimitive a b c 1

/-- The diffusion coefficient in scale coordinates has one positive
squared lower bound on the physical compact interval, independent of the
initial point and of the chosen compact scale family. -/
private theorem exists_uniform_mixedScaleNoiseSq_lowerBound
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hAl : A < l) (hlu : l < u)
    (huC : u < C) (hseg : Icc A C ⊆ I) :
    ∃ m : ℝ, 0 < m ∧ ∀ (x : ℝ)
      (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c),
      ∀ z ∈ Icc (s l) (s u), m ≤ F.model.noise z ^ 2 := by
  let d (y : ℝ) := (scalarScaleDensity a b c 1 y * Real.sqrt (2*a y))^2
  have h₁ : (0 : ℝ) < 1 := by norm_num
  have hIn : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  have hI := hIn.trans hseg
  have hD : ContinuousOn d (Icc l u) :=
    (((R.scaleDensity_continuousOn hc 1).mono hI).mul
      ((continuousOn_const.mul (R.diffusion.continuousOn.mono hI)).sqrt)).pow 2
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hlu.le) hD
  have hPos (z : ℝ) (hz : z ∈ Icc l u) : 0 < d z :=
    pow_pos (mul_pos (scalarScaleDensity_pos a b c h₁ z)
      (Real.sqrt_pos.2 (mul_pos (by norm_num) (R.positive z (hI hz))))) _
  refine ⟨d z,hPos z hz,?_⟩
  intro x F w hw
  rw [← R.scalePrimitive_image_segment hc h₁ hlu.le hI] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  have hAC := hAl.trans (hlu.trans huC)
  have hm := (R.scalePrimitive_strictMonoOn hc h₁).monotoneOn.mono hseg
  have hvAC := hIn hv
  have hScale : s v ∈ Icc (s A) (s C) :=
    ⟨hm ⟨le_rfl,hAC.le⟩ hvAC hvAC.1,hm hvAC ⟨hAC.le,le_rfl⟩ hvAC.2⟩
  have hN : F.model.noise (s v) = scalarScaleDensity a b c 1 v * Real.sqrt (2*a v) := by
    simpa only [R.scaleInverse_scale hc h₁ (hI hv)] using F.model.noise_eq _ hScale
  rw [hN]
  exact hmin hv

variable (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

/-- Any measurable event on which the capped mixed clock reaches its cap
has probability at most the value of the starting quadratic barrier
divided by the deterministic positive discounted time and noise factor. -/
private theorem mixedCap_event_probability_le_barrier
    (hs : s l < s u) {m : ℝ} (hm : 0 < m)
    (hNoise : ∀ z ∈ Icc (s l) (s u), m ≤ F.model.noise z ^ 2)
    (reflectLower : Bool) {T : ℝ≥0} (hT : 0 < T)
    (S : Set Ω) (hS : MeasurableSet S)
    (hSurv : ∀ᵐ ω ∂P, ω ∈ S → F.mixedClock reflectLower T ω = T) :
    P.real S ≤ scaleAbsorbingBarrier (s l) (s u) reflectLower (s x) /
      (Real.exp (-(T : ℝ)) * m * (T : ℝ)) := by
  let φ := scaleAbsorbingBarrier (s l) (s u) reflectLower
  obtain ⟨ψ,hψ,_,⟨D₁,D₂,hD₁,hD₂⟩,hEq⟩ := exists_scalar_C2_segment_extension
    (f := φ) isOpen_univ (scaleAbsorbingBarrier_contDiff _ _ _).contDiffOn hs.le (subset_univ _)
  have hD₂' : ∀ z, ‖deriv (deriv ψ) z‖ ≤ (D₂ : ℝ) := by
    simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using hD₂
  have hWall : deriv ψ (if reflectLower then s l else s u) = 0 := by
    have he : (if reflectLower then s l else s u) ∈ Icc (s l) (s u) := by
      cases reflectLower
      · exact ⟨hs.le,le_rfl⟩
      · exact ⟨le_rfl,hs.le⟩
    rw [(hEq _ he).deriv_eq]
    exact scaleAbsorbingBarrier_reflecting _ _ _
  let τ := F.mixedClock reflectLower T
  let X := F.reflected.path
  let J (ω : Ω) := F.scaleDiscountGeneratorIntegral 1 ψ (τ ω) ω
  let Q (ω : Ω) := Real.exp (-(τ ω : ℝ)) * ψ (X (τ ω) ω)
  let K : ℝ := Real.exp (-(T : ℝ)) * m
  have hK : 0 < K := mul_pos (Real.exp_pos _) hm
  obtain ⟨_,hJi,hDyn⟩ :
      Integrable Q P ∧ Integrable J P ∧ (∫ ω, Q ω ∂P) - ψ (s x) = ∫ ω, J ω ∂P := by
    simpa only [Q,τ,X,J,mixedClock,neg_mul,one_mul] using
      F.scale_discounted_dynkin_mixed_cap hs (zero_lt_one : (0 : ℝ) < 1)
        reflectLower ψ hψ D₁ D₂ hD₁ hD₂' hWall T
  have hReg := F.scale_path_regular hs
  have hInit : s x ∈ Icc (s l) (s u) := by
    obtain ⟨ω,hω⟩ := hReg.exists
    have ho := hω.2 0
    rw [F.reflected.initial] at ho
    exact ho
  have hψnonneg (z : ℝ) (hz : z ∈ Icc (s l) (s u)) : 0 ≤ ψ z := by
    rw [(hEq z hz).self_of_nhds]
    exact scaleAbsorbingBarrier_nonneg _ _ _ hz
  have hQ₀ : 0 ≤ ∫ ω, Q ω ∂P := by
    apply integral_nonneg_of_ae
    exact hReg.mono fun ω hω => mul_nonneg (Real.exp_pos _).le (hψnonneg _ (hω.2 (τ ω)))
  have hb (ω : Ω) (hωC : Continuous (X · ω)) (hω : ∀ t, X t ω ∈ Icc (s l) (s u)) :
      K * (τ ω : ℝ) ≤ -J ω := by
    let g (r : ℝ) := Real.exp (-1 * r) *
      ((1 / 2 : ℝ) * deriv (deriv ψ) (X r.toNNReal ω) *
        F.model.noise (X r.toNNReal ω)^2 - 1 * ψ (X r.toNNReal ω))
    have hPath : Continuous (fun r : ℝ => X r.toNNReal ω) :=
      hωC.comp continuous_real_toNNReal
    have hd : Continuous (deriv (deriv ψ)) := by
      simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using
        hψ.continuous_iteratedDeriv' 2
    have hG : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (((continuous_const.mul (hd.comp hPath)).mul
          ((F.model.lip.continuous.comp hPath).pow 2)).sub (continuous_const.mul (hψ.continuous.comp hPath)))
    have hi (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Ioc (0 : ℝ) (τ ω : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (τ ω).coe_nonneg).mp (hf.intervalIntegrable _ _)
    have hInt : (∫ r in Ioc (0 : ℝ) (τ ω : ℝ), g r) ≤
        ∫ _ in Ioc (0 : ℝ) (τ ω : ℝ), -K := by
      apply setIntegral_mono_on (hi g hG) (hi _ continuous_const) measurableSet_Ioc
      intro r hr
      let z := X r.toNNReal ω
      have hz := hω r.toNNReal
      have hDess : deriv (deriv ψ) z = -2 := by
        rw [(hEq z hz).deriv.deriv_eq]
        exact scaleAbsorbingBarrier_deriv_deriv _ _ _ z
      have hGen : (1 / 2 : ℝ) * deriv (deriv ψ) z * F.model.noise z^2 - 1*ψ z ≤ -m := by
        rw [hDess]
        linarith only [hNoise z hz,hψnonneg z hz]
      have hrT : r ≤ (T : ℝ) := hr.2.trans (NNReal.coe_le_coe.mpr (F.mixedClock_le reflectLower T ω))
      change Real.exp (-1*r) * ((1 / 2 : ℝ) * deriv (deriv ψ) z *
        F.model.noise z^2 - 1*ψ z) ≤ -K
      calc
        _ ≤ Real.exp (-1*r) * (-m) := mul_le_mul_of_nonneg_left hGen (Real.exp_pos _).le
        _ ≤ Real.exp (-(T : ℝ)) * (-m) := by
          apply mul_le_mul_of_nonpos_right _ (neg_nonpos.mpr hm.le)
          exact Real.exp_le_exp.mpr (by linarith)
        _ = -K := by simp [K]
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (τ ω).coe_nonneg,sub_zero,smul_eq_mul] at hInt
    change J ω ≤ (τ ω : ℝ) * (-K) at hInt
    linarith only [hInt]
  have hSbound : S.indicator (fun _ => K * (T : ℝ)) ≤ᵐ[P] fun ω => -J ω := by
    filter_upwards [hReg,hSurv] with ω hω hSurv
    by_cases hωS : ω ∈ S
    · rw [indicator_of_mem hωS]
      exact (hSurv hωS) ▸ hb ω hω.1 hω.2
    · rw [indicator_of_notMem hωS]
      exact (mul_nonneg hK.le (τ ω).coe_nonneg).trans (hb ω hω.1 hω.2)
  have hB := integral_mono_ae ((integrable_const (K * (T : ℝ))).indicator hS) hJi.neg hSbound
  rw [integral_indicator hS,setIntegral_const,smul_eq_mul] at hB
  change P.real S * (K * (T : ℝ)) ≤ ∫ ω, -J ω ∂P at hB
  rw [integral_neg] at hB
  apply (le_div_iff₀ (mul_pos hK (NNReal.coe_pos.mpr hT))).mpr
  change P.real S * (K * (T : ℝ)) ≤ φ (s x)
  rw [← (hEq _ hInit).self_of_nhds]
  linarith only [hB,hQ₀,hDyn]

end ScalarCompactReflectedScaleFamily
end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {E : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hnoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "N" => F.realTimeKernel hNull R D L hb hρ hnoise

private theorem realTimeKernel_mass_eq_survival
    (x : ↥(insert wall (Ioo l u))) (T : ℝ≥0) :
    (N T x.val).real univ = P.real {ω | (T : WithTop ℝ≥0) < (F.actual x).lifetime ω} := by
  have hK : N T x.val = F.law x T :=
    F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x.val,T) x.property
  rw [hK,measureReal_def,F.law_apply x T MeasurableSet.univ,← measureReal_def]
  congr 1
  ext ω
  simp

private theorem realTimeKernel_mass_antitone (x : ℝ) :
    Antitone (fun T => (N T x).real univ) := by
  intro s t hst
  change (N t x).real univ ≤ (N s x).real univ
  by_cases hx : x ∈ insert wall (Ioo l u)
  · rw [F.realTimeKernel_mass_eq_survival hNull R D L hb hρ hnoise ⟨x,hx⟩ t,
      F.realTimeKernel_mass_eq_survival hNull R D L hb hρ hnoise ⟨x,hx⟩ s]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    exact fun ω hω => (WithTop.coe_le_coe.mpr hst).trans_lt hω
  · change (F.realStartKernel hNull R D L hb hρ hnoise (x,t)).real univ ≤
        (F.realStartKernel hNull R D L hb hρ hnoise (x,s)).real univ
    rw [F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (x,t) hx,
      F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (x,s) hx]

include G hWall hlu in
/-- For each fixed positive time, the actual mixed row loses all its
survival mass as the starting point approaches its absorbing endpoint
from the original interior. Either side may be absorbing. -/
theorem mixed_realTimeKernel_mass_tendsto_zero_at_absorbing {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun x => (N T x).real univ) (𝓝[Ioo l u] (if isLower then u else l)) (𝓝 0) := by
  let s := scalarScalePrimitive A.diffusion A.drift ((l+u)/2) 1
  let e := if isLower then u else l
  let φ := scaleAbsorbingBarrier (s l) (s u) isLower
  have hAl : l - 1 < l := by linarith
  have huC : u < u + 1 := by linarith
  have hs : s l < s u := A.regular.scalePrimitive_strictMonoOn (mem_univ ((l+u)/2))
    (show (0 : ℝ) < 1 by norm_num) (mem_univ l) (mem_univ u) hlu
  obtain ⟨m,hm,hNoise⟩ :=
    ScalarCompactReflectedScaleFamily.exists_uniform_mixedScaleNoiseSq_lowerBound
      (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa) (hind := hind)
      A.regular (mem_univ ((l+u)/2)) hAl hlu huC (subset_univ _)
  let d := Real.exp (-(T : ℝ)) * m * (T : ℝ)
  have hc : Continuous s := continuousOn_univ.mp
    (A.regular.scalePrimitive_contDiffOn (mem_univ ((l+u)/2)) 1).continuousOn
  have hφ : Continuous (fun x => φ (s x) / d) :=
    ((scaleAbsorbingBarrier_contDiff _ _ _).continuous.comp hc).div_const d
  have he : s e = if isLower then s u else s l := by cases isLower <;> rfl
  have hZero : φ (s e) / d = 0 := by
    rw [he,show φ (if isLower then s u else s l) = 0 from
      scaleAbsorbingBarrier_absorbing _ _ _,zero_div]
  have hLim : Tendsto (fun x => φ (s x) / d) (𝓝[Ioo l u] e) (𝓝 0) := by
    have h := (hφ.continuousWithinAt (s := Ioo l u) (x := e)).tendsto
    rw [hZero] at h
    exact h
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hLim
  filter_upwards [self_mem_nhdsWithin] with x hx
  let x₁ : Icc l u := ⟨x,Ioo_subset_Icc_self hx⟩
  let U := G.reflected x₁
  let x₂ : ↥(insert wall (Ioo l u)) := ⟨x,mem_insert_of_mem _ hx⟩
  let X := F.actual x₂
  let S := {ω | (T : WithTop ℝ≥0) < X.lifetime ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const X.lifetime_isStoppingTime.measurable'
  have hCap : ∀ᵐ ω ∂P, ω ∈ S → U.mixedClock isLower T ω = T := by
    filter_upwards [X.ae_lifetime_and_absorbedPath_eq_finiteMixed A U hWall hlu (fun Z _ hZ => hNull Z hZ),
      U.mixedClock_eq_source_exit A.regular (mem_univ _) hAl hlu huC (subset_univ _) isLower]
      with ω he hCap hω
    have hs : (T : WithTop ℝ≥0) < compactScalarOneWallLifetime isLower l u U.path ω := hω.trans_eq he.1
    apply WithTop.coe_injective
    rw [hCap T,compactScalarOneWallExit_eq_min_lifetime,min_eq_left hs.le]
  have hB := U.mixedCap_event_probability_le_barrier hs hm (hNoise x U) isLower hT S hS hCap
  have hMass : (N T x).real univ = P.real S :=
    F.realTimeKernel_mass_eq_survival hNull R D L hb hρ hnoise x₂ T
  change (N T x).real univ ≤ φ (s x) / d
  rw [hMass]
  exact hB

include G hWall hlu in
/-- Survival also tends to zero when the positive observation time
varies in a neighborhood of a fixed positive time. -/
theorem mixed_realTimeKernel_mass_tendsto_zero_at_absorbing_and_time
    {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun z : ℝ≥0 × ℝ => (N z.1 z.2).real univ)
      (𝓝 T ×ˢ 𝓝[Ioo l u] (if isLower then u else l)) (𝓝 0) := by
  let e := if isLower then u else l
  have hδ : 0 < T/2 := div_pos hT (by norm_num)
  have hLim := F.mixed_realTimeKernel_mass_tendsto_zero_at_absorbing
    G hWall hlu hNull R D L hb hρ hnoise hδ
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _
    (hLim.comp (tendsto_snd (f := 𝓝 T) (g := 𝓝[Ioo l u] e)))
  have hlt : T/2 < T := by
    exact_mod_cast half_lt_self (NNReal.coe_pos.mpr hT)
  filter_upwards [(eventually_gt_nhds hlt).prod_inl (𝓝[Ioo l u] e)] with z hz
  exact F.realTimeKernel_mass_antitone hNull R D L hb hρ hnoise z.2 hz.le

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
