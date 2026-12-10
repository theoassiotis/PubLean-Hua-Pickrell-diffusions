module

public import InterlacingDiffusions.Analysis.ConservativeTailFluxTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCDFBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReverseAbsorbedCDF

/-! The terminal density derivative for the actual finite reflected family,
read from its speed symmetry and the checked starting derivative. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

local notation "I" => Ioo l u
local notation "m" => scalarSpeedDensity a b ((l+u)/2) 1
local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "d" => F.reflectedRelativeDensity hlu hNull L hb R
local notation "phat" => actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull hc hk
local notation "md" => fun z : ℝ => -((deriv a z - b z) / a z) * m z

include G hc hk in
/-- Detailed balance gives a genuine terminal derivative from the checked
starting derivative of the actual reflected kernel. -/
theorem reflectedLebesgueDensity_terminal_hasDerivAt
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasDerivAt (p t x.val)
      (md y.val * d t x.val y.val + m y.val * (-deriv (fun z => phat t z y.val) x.val / m x.val))
      y.val := by
  have hMid : (l+u)/2 ∈ I := ⟨by linarith [hlu],by linarith [hlu]⟩
  have hm := R.hasDerivAt_speedDensity hMid y.property (by norm_num : (0 : ℝ) < 1)
  have hmx : m x.val ≠ 0 := (R.speedDensity_pos (by norm_num : (0 : ℝ) < 1) x.property).ne'
  have hRatio (z : ℝ) : p t z x.val / m x.val = d t x.val z := by
    rw [reflectedLebesgueDensity, F.reflectedRelativeDensity_symm hlu hNull L hb R t z x.val]
    field_simp
  have hRel := (F.reflectedLebesgueDensity_start_hasDerivAt hlu hNull L hb R G hc hk ht y x).div_const (m x.val)
  simp_rw [hRatio] at hRel
  exact hm.mul hRel

include G hc hk in
/-- The terminal derivative is jointly continuous at positive times for
interior reflected starts and terminal states. -/
theorem reflectedLebesgueDensity_terminal_deriv_continuousOn :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv (p w.1.toNNReal w.2.1) w.2.2)
      (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := by
  let Q := Ioi (0 : ℝ) ×ˢ (I ×ˢ I)
  have hMid : (l+u)/2 ∈ I := ⟨by linarith [hlu],by linarith [hlu]⟩
  have hMd : ContinuousOn md I := by
    have hd : ContDiffOn ℝ 0 (derivWithin a I) I :=
      R.diffusion.derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)
    have ha : ContinuousOn (deriv a) I :=
      hd.continuousOn.congr (fun z hz => (derivWithin_of_isOpen isOpen_Ioo hz).symm)
    exact (((ha.sub R.drift).div R.diffusion.continuousOn
      (fun z hz => (R.positive z hz).ne')).neg).mul
      (R.speedDensity_continuousOn hMid (by norm_num))
  have hm := R.speedDensity_continuousOn hMid (by norm_num : (0 : ℝ) < 1)
  have hM₁ := hm.comp (continuous_snd.fst.continuousOn (s := Q)) (fun _ hw => hw.2.1)
  have hM₂ := hm.comp (continuous_snd.snd.continuousOn (s := Q)) (fun _ hw => hw.2.2)
  have hM₂' := hMd.comp (continuous_snd.snd.continuousOn (s := Q)) (fun _ hw => hw.2.2)
  have hD := (F.reflectedRelativeDensity_continuousOn_positive hlu hNull L hb R).mono
    (fun _ (hw : _ ∈ Q) => ⟨hw.1,mem_univ _⟩)
  let e (w : ℝ × ℝ × ℝ) := ((w.1,w.2.2),w.2.1)
  have he : Continuous e := (continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst
  have hMap : MapsTo e Q ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := fun _ hw => ⟨⟨hw.1,hw.2.2⟩,hw.2.1⟩
  have hPhat := ((actualLifetimeRegularDensityReal_joint_start_derivs G
    (dualInteriorRegular (E := E)) hNull hc hk).1.neg).comp he.continuousOn hMap
  refine ((hM₂'.mul hD).add (hM₂.mul (hPhat.div hM₁ (fun w hw =>
    (R.speedDensity_pos (by norm_num : (0 : ℝ) < 1) hw.2.1).ne')))).congr ?_
  intro w hw
  exact (F.reflectedLebesgueDensity_terminal_hasDerivAt hlu hNull L hb R G hc hk
    (Real.toNNReal_pos.mpr hw.1) ⟨w.2.1,hw.2.1⟩ ⟨w.2.2,hw.2.2⟩).deriv

include G hc hk in
/-- At each positive time, the reflected generator test equals the
interior forward flux paired with the original compact test. -/
theorem reflected_integral_generator_eq_flux_test
    {t : ℝ≥0} (ht : 0 < t) (x : I) {r s : ℝ} (hrs : r ≤ s)
    (hI : Icc r s ⊆ I) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hSup : tsupport ψ ⊆ Ioo r s) :
    let ν := P.map ((F.reflected ⟨x.val,Ioo_subset_Icc_self x.property⟩).path t)
    let p₀ := p t x.val
    (∫ z, (a z * deriv ψ z + b z * ψ z) ∂ν) =
      ∫ z in r..s, ψ z * ((b z - deriv a z) * p₀ z - a z * deriv p₀ z) := by
  intro ν p₀
  let J := Icc r s
  let B := volume.restrict I
  let g (z : ℝ) := a z * deriv ψ z + b z * ψ z
  have hDensity : ν = B.withDensity (fun z => ENNReal.ofReal (p₀ z)) := by
    rw [←F.ambientReflectedTimeKernel_eq_reflectedLebesgueDensity hlu hNull L hb R ht x.val]
    rw [show F.ambientReflectedTimeKernel hlu hNull L hb t x.val =
      (F.reflectedTimeLaw hlu t (projIcc l u hlu.le x.val)).map Subtype.val from rfl]
    rw [projIcc_of_mem hlu.le (Ioo_subset_Icc_self x.property),F.map_reflectedTimeLaw_coe]
  have hCut : (∫ z, g z ∂ν) = ∫ z in J, g z ∂ν := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ J
      · rw [indicator_of_mem hz]
      · have hout : z ∉ tsupport ψ := fun h => hz (Ioo_subset_Icc_self (hSup h))
        rw [indicator_of_notMem hz]
        simp [g,image_eq_zero_of_notMem_tsupport hout,deriv_of_notMem_tsupport hout]
  have hP : ContinuousOn p₀ I := F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull L hb R ht x.val
  have hDP : ContinuousOn (deriv p₀) I := by
    have he : Continuous (fun z : ℝ => ((t : ℝ),x.val,z)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have h := (F.reflectedLebesgueDensity_terminal_deriv_continuousOn hlu hNull L hb R G hc hk).comp
      he.continuousOn (fun z hz => ⟨NNReal.coe_pos.mpr ht,x.property,hz⟩)
    simpa only [Function.comp_def,Real.toNNReal_coe] using h
  have hD (z : ℝ) (hz : z ∈ I) : HasDerivAt p₀ (deriv p₀ z) z :=
    (F.reflectedLebesgueDensity_terminal_hasDerivAt hlu hNull L hb R G hc hk ht x ⟨z,hz⟩).differentiableAt.hasDerivAt
  have hMeas : AEMeasurable (fun z => ENNReal.ofReal (p₀ z)) (volume.restrict J) :=
    ((hP.mono hI).aemeasurable measurableSet_Icc).ennreal_ofReal
  change (∫ z, g z ∂ν) = _
  rw [hCut,hDensity,restrict_withDensity measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hI,integral_withDensity_eq_integral_toReal_smul₀ hMeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hEq : (∫ z in J, (ENNReal.ofReal (p₀ z)).toReal • g z) = ∫ z in J, p₀ z * g z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with z hz
    rw [ENNReal.toReal_ofReal (F.reflectedLebesgueDensity_nonneg hlu hNull L hb R ht x.val (hI hz)),smul_eq_mul]
  rw [hEq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hrs]
  exact integral_generator_primitive_eq_flux_test R p₀ (deriv p₀) hP hDP hD hrs hI ψ hψ hSup

include hNull hb R in
/-- The reversed full absorbed CDF has the actual Riesz time jet,
including at its two absorbing starting endpoints. -/
theorem exists_reverseAbsorbedRealCDF_joint_timeDerivative :
    ∃ dt : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × ℝ => dt w.1 w.2.1 w.2.2)
        (Ioi (0 : ℝ) ×ˢ ((univ : Set ℝ) ×ˢ univ)) ∧
      ∀ t > 0, ∀ (x : ℝ) (y : I),
        HasDerivAt (fun r => F.reverseAbsorbedRealCDF r.toNNReal (projIcc l u hlu.le x) y)
          (dt t x y.val) t := by
  obtain ⟨dt,hC,hd⟩ := F.exists_reflectedClosedRealCDF_joint_timeDerivative hlu hNull L hb R
  let e (w : ℝ × ℝ × ℝ) := (w.1,w.2.2,(projIcc l u hlu.le w.2.1).val)
  have he : Continuous e := continuous_fst.prodMk (continuous_snd.snd.prodMk
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd.fst)))
  refine ⟨fun t x y => -dt t y (projIcc l u hlu.le x).val,?_,?_⟩
  · exact hC.neg.comp he.continuousOn (fun _ h => ⟨h.1,mem_univ _,mem_univ _⟩)
  · intro t ht x y
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hd t ht y.val (projIcc l u hlu.le x).val)
    simp only [zero_sub] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with r hr
    change F.reverseAbsorbedRealCDF r.toNNReal (projIcc l u hlu.le x) y =
      1 - F.reflectedClosedRealCDF hlu r.toNNReal y.val (projIcc l u hlu.le x).val
    rw [F.reverseAbsorbedRealCDF_eq_one_sub_reflectedRealCDF hlu (Real.toNNReal_pos.mpr hr),
      F.reflectedClosedRealCDF_eq_of_mem hlu r.toNNReal (Ioo_subset_Icc_self y.property)]

include hNull hb R G hc hk in
/-- The reflected terminal flux is exactly the backward generator of
the reversed absorbed CDF in its interior starting coordinate. -/
theorem reverseAbsorbedRealCDF_generator_eq_reflected_flux
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    let f := fun z => F.reverseAbsorbedRealCDF t (projIcc l u hlu.le z) y
    let p₀ := p t y.val
    scalarDiffusionGenerator a (fun z => deriv a z - b z) f x.val =
      (b x.val - deriv a x.val) * p₀ x.val - a x.val * deriv p₀ x.val := by
  intro f p₀
  have hFirst (z : ℝ) (hz : z ∈ I) : deriv f z = -p₀ z :=
    (F.reverseAbsorbedRealCDF_start_hasDerivAt hlu hNull L hb R ht ⟨z,hz⟩ y).deriv
  have hP₀ := F.reflectedLebesgueDensity_terminal_hasDerivAt hlu hNull L hb R G hc hk ht y x
  have hP := hP₀.differentiableAt.hasDerivAt
  have hSecond : HasDerivAt (deriv f) (-deriv p₀ x.val) x.val := by
    apply hP.neg.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds x.property] with z hz using hFirst z hz
  rw [scalarDiffusionGenerator,hFirst x.val x.property,hSecond.deriv]
  ring

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
