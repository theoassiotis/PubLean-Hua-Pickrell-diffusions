module

public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelWeakElliptic
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompact

/-! A local weak tensor equation for a rank-two determinant yields classical
regularity of its literal columns by two separated speed-measure tests. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal Topology
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Analysis

/-- The weak generator identity tested against compact tensors supported
in the local chart `O` with disjoint ordered coordinate supports. The
reference measure is the original speed measure on the physical interval `I`. -/
def HasOrderedPairWeakGeneratorOn (a b : ℝ → ℝ) (I O : Set ℝ) (c k rate : ℝ)
    (H : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ ψ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
    (∀ x ∈ tsupport φ, ∀ y ∈ tsupport ψ, x < y) →
    let μ := scalarSpeedMeasure a b I c k
    let U (x : ℝ) := ∫ y, H x y * ψ y ∂μ
    let V (x : ℝ) := ∫ y, H x y * scalarDiffusionGenerator a b ψ y ∂μ
    (∫ x, U x * scalarDiffusionGenerator a b φ x ∂μ) + (∫ x, V x * φ x ∂μ) =
      rate * (∫ x, U x * φ x ∂μ)

/-- A weak ordered tensor equation restricts to any smaller test chart
with the original speed measure. -/
theorem HasOrderedPairWeakGeneratorOn.mono {a b : ℝ → ℝ} {I O O' : Set ℝ}
    {c k rate : ℝ} {H : ℝ → ℝ → ℝ}
    (h : HasOrderedPairWeakGeneratorOn a b I O c k rate H) (hO : O' ⊆ O) :
    HasOrderedPairWeakGeneratorOn a b I O' c k rate H := by
  intro φ ψ hφ hφK hφO hψ hψK hψO hSep
  exact h φ ψ hφ hφK (hφO.trans hO) hψ hψK (hψO.trans hO) hSep

/-- The ordered tensor equation with the entire physical interval as
test domain. -/
abbrev HasOrderedPairWeakGenerator (a b : ℝ → ℝ) (I : Set ℝ) (c k rate : ℝ)
    (H : ℝ → ℝ → ℝ) : Prop :=
  HasOrderedPairWeakGeneratorOn a b I I c k rate H

/-- An evaluation determinant with two literal scalar columns. -/
def rankTwoAlternant (f g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f x * g y - g x * f y

theorem evaluationDeterminant_fin_two (g : Fin 2 → ℝ → ℝ) (z : Fin 2 → ℝ) :
    evaluationDeterminant g z = rankTwoAlternant (g 0) (g 1) (z 0) (z 1) := by
  rw [evaluationDeterminant, Matrix.det_fin_two]
  unfold rankTwoAlternant
  simp only [Matrix.of_apply]

private theorem support_compact_mul_subset (f g : ℝ → ℝ) :
    Function.support (fun x => f x * g x) ⊆ Function.support g := by
  intro x hx
  apply Function.mem_support.mpr
  intro h
  exact hx (by simp [h])

private theorem integral_eq_of_support_subset {μ : Measure ℝ} {J : Set ℝ}
    (hJ : MeasurableSet J) {f : ℝ → ℝ} (hS : Function.support f ⊆ J) :
    (∫ x, f x ∂μ) = ∫ x in J, f x ∂μ := by
  rw [← integral_indicator hJ]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ J
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact notMem_support.mp fun hf => hx (hS hf)

private theorem integrable_speed_mul_compact
    {a b f g : ℝ → ℝ} {I O : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hOI : O ⊆ I)
    (hf : ContinuousOn f O) (hg : Continuous g) (hgK : HasCompactSupport g)
    (hgS : tsupport g ⊆ O) :
    Integrable (fun x => f x * g x) (scalarSpeedMeasure a b I c k) := by
  let μ := scalarSpeedMeasure a b I c k
  let D := tsupport g
  have hD : MeasurableSet D := (isClosed_tsupport g).measurableSet
  have hC : ContinuousOn (fun x => f x * g x) D :=
    (hf.mono hgS).mul hg.continuousOn
  obtain ⟨M, hM⟩ := hgK.exists_bound_of_continuousOn hC
  have hDR : μ D < ∞ := scalarSpeedMeasure_lt_top_of_compact R hc hk hgK (hgS.trans hOI)
  let : IsFiniteMeasure (μ.restrict D) :=
    ⟨by simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using hDR⟩
  have hBound : ∀ᵐ x ∂μ.restrict D, ‖f x * g x‖ ≤ M :=
    (ae_restrict_mem hD).mono fun x hx => hM x hx
  have hInt : IntegrableOn (fun x => f x * g x) D μ :=
    Integrable.of_bound (hC.aestronglyMeasurable hD) M hBound
  apply (hInt.integrable_indicator hD).congr
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      change 0 = f x * g x
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

private theorem integral_speed_mul_compact_pos
    {a b f g : ℝ → ℝ} {I O : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hO : IsOpen O) (hOI : O ⊆ I)
    (hf : ContinuousOn f O) (hg : Continuous g) (hgK : HasCompactSupport g)
    (hgS : tsupport g ⊆ O) (hg0 : ∀ x, 0 ≤ g x)
    (hf0 : ∀ x ∈ Function.support g, 0 ≤ f x)
    {q : ℝ} (hq : 0 < f q * g q) :
    0 < ∫ x, f x * g x ∂scalarSpeedMeasure a b I c k := by
  let μ := scalarSpeedMeasure a b I c k
  let h (x : ℝ) := f x * g x
  have hSupport : Function.support h ⊆ O :=
    (support_compact_mul_subset f g).trans ((subset_tsupport _).trans hgS)
  have h0 (x : ℝ) : 0 ≤ h x := by
    by_cases hx : x ∈ Function.support g
    · exact mul_nonneg (hf0 x hx) (hg0 x)
    · simp [h,notMem_support.mp hx]
  have hC : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport g
    · exact (hf.continuousAt (hO.mem_nhds (hgS hx))).mul hg.continuousAt
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
      change f y * g y = 0
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  have hOpen : IsOpen (Function.support h) := by
    exact (isClosed_eq hC continuous_const).isOpen_compl
  have hNonempty : (Function.support h).Nonempty := ⟨q, hq.ne'⟩
  have hMass : 0 < μ (Function.support h) := by
    by_contra! hz
    have hVol := volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk
      (show μ (Function.support h) = 0 from le_antisymm hz zero_le)
    rw [Measure.restrict_apply hOpen.measurableSet, inter_eq_left.mpr (hSupport.trans hOI)] at hVol
    exact (hOpen.measure_pos volume hNonempty).ne' hVol
  exact (integral_pos_iff_support_of_nonneg h0
    (integrable_speed_mul_compact R hc hk hOI hf hg hgK hgS)).mpr hMass

private theorem scalarSpeedMeasure_restrict_reanchor
    {a b : ℝ → ℝ} {I J : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hJ : IsOpen J) (hJI : J ⊆ I) {c d k : ℝ} (hc : c ∈ I) (hd : d ∈ J) (hk : 0 < k) :
    (scalarSpeedMeasure a b I c k).restrict J =
      ENNReal.ofReal ((scalarScaleDensity a b c k d)⁻¹) • scalarSpeedMeasure a b J d 1 := by
  let C := (scalarScaleDensity a b c k d)⁻¹
  have hC : 0 < C := inv_pos.mpr (scalarScaleDensity_pos a b c hk d)
  unfold scalarSpeedMeasure
  rw [restrict_withDensity hJ.measurableSet, ← withDensity_indicator hJ.measurableSet,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  by_cases hx : x ∈ J
  · rw [indicator_of_mem hx]
    simp only [Pi.smul_apply, smul_eq_mul, scalarSpeedWeight, indicator_of_mem hx,
      indicator_of_mem (hJI hx)]
    rw [R.speedDensity_change_anchor hc (hJI hd) (hJI hx), ENNReal.ofReal_mul hC.le]
  · simp [hx, scalarSpeedWeight]

variable {a b f g : ℝ → ℝ} {I O J : Set ℝ} {c k rate : ℝ}
  (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k)

local notation "μ" => scalarSpeedMeasure a b I c k
local notation "L" => scalarDiffusionGenerator a b
local notation "D" => rankTwoAlternant f g

include R hc hk

private theorem rankTwo_pairing_eq (hOI : O ⊆ I)
    (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψK : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O)
    (x : ℝ) :
    (∫ y, D x y * ψ y ∂μ) =
      f x * (∫ y, g y * ψ y ∂μ) - g x * (∫ y, f y * ψ y ∂μ) := by
  have hfI := integrable_speed_mul_compact R hc hk hOI hf hψ hψK hψO
  have hgI := integrable_speed_mul_compact R hc hk hOI hg hψ hψK hψO
  have hFun : (fun y => D x y * ψ y) = fun y => f x * (g y * ψ y) - g x * (f y * ψ y) := by
    funext y
    unfold rankTwoAlternant
    ring
  rw [hFun,integral_sub (hgI.const_mul _) (hfI.const_mul _),
    integral_const_mul, integral_const_mul]

/-- Integrating out one coordinate against a compact test lying strictly
above the first chart gives a classical scalar Poisson equation on the chart. -/
theorem rankTwo_projection_contDiffOn_of_weak
    (hOI : O ⊆ I) (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (hWeak : HasOrderedPairWeakGeneratorOn a b I O c k rate D)
    (hJ : IsOpen J) (hJC : OrdConnected J) (hJO : J ⊆ O) {d : ℝ} (hd : d ∈ J)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψK : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O)
    (hSep : ∀ x ∈ J, ∀ y ∈ tsupport ψ, x < y) :
    ContDiffOn ℝ 2 (fun x => ∫ y, D x y * ψ y ∂μ) J := by
  let U (x : ℝ) := ∫ y, D x y * ψ y ∂μ
  let V (x : ℝ) := ∫ y, D x y * L ψ y ∂μ
  obtain ⟨hLc,hLK,hLS⟩ := scalarGenerator_continuous_compactSupport R hψ hψK (hψO.trans hOI)
  have hProj (w : ℝ → ℝ) (hw : Continuous w) (hwK : HasCompactSupport w) (hwO : tsupport w ⊆ O) :
      ContinuousOn (fun x => ∫ y, D x y * w y ∂μ) O := by
    apply ((hf.mul continuousOn_const).sub (hg.mul continuousOn_const)).congr
    intro x _
    exact rankTwo_pairing_eq R hc hk hOI hf hg hw hwK hwO x
  have hUc : ContinuousOn U O := hProj ψ hψ.continuous hψK hψO
  have hVc : ContinuousOn V O := hProj (L ψ) hLc hLK (hLS.trans hψO)
  let W (x : ℝ) := rate * U x - V x
  have hWc : ContinuousOn W O := (hUc.const_mul rate).sub hVc
  let R₁ : ScalarDiffusionRegularOn a b J :=
    ⟨hJ,hJC,R.diffusion.mono (hJO.trans hOI),fun x hx => R.positive x (hOI (hJO hx)),
      R.drift.mono (hJO.trans hOI)⟩
  let ν := scalarSpeedMeasure a b J d 1
  let C := (scalarScaleDensity a b c k d)⁻¹
  have hC : 0 < C := inv_pos.mpr (scalarScaleDensity_pos a b c hk d)
  have hLoc : (μ).restrict J = ENNReal.ofReal C • ν :=
    scalarSpeedMeasure_restrict_reanchor R hJ (hJO.trans hOI) hc hd hk
  have hToJ (φ : ℝ → ℝ) (hφ : Function.support φ ⊆ J) :
      (∫ x, φ x ∂μ) = C * ∫ x, φ x ∂ν := by
    rw [integral_eq_of_support_subset hJ.measurableSet hφ,hLoc,integral_smul_measure,
      ENNReal.toReal_ofReal hC.le,smul_eq_mul]
  have hLocalWeak (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (hφK : HasCompactSupport φ)
      (hφJ : tsupport φ ⊆ J) : (∫ x, U x * L φ x ∂ν) = ∫ x, W x * φ x ∂ν := by
    have hφO := hφJ.trans hJO
    obtain ⟨_,_,hLφ⟩ := scalarGenerator_continuous_compactSupport R hφ hφK (hφO.trans hOI)
    have hSupportL : Function.support (fun x => U x * L φ x) ⊆ J :=
      (support_compact_mul_subset _ _).trans ((subset_tsupport _).trans (hLφ.trans hφJ))
    have hSupport (u : ℝ → ℝ) : Function.support (fun x => u x * φ x) ⊆ J :=
      (support_compact_mul_subset _ _).trans ((subset_tsupport _).trans hφJ)
    have hw := hWeak φ ψ hφ hφK hφO hψ hψK hψO
      (fun x hx y hy => hSep x (hφJ hx) y hy)
    change (∫ x, U x * L φ x ∂μ) + (∫ x, V x * φ x ∂μ) = rate * (∫ x, U x * φ x ∂μ) at hw
    have hIU := integrable_speed_mul_compact R₁ hd one_pos Subset.rfl (hUc.mono hJO)
      hφ.continuous hφK hφJ
    have hIV := integrable_speed_mul_compact R₁ hd one_pos Subset.rfl (hVc.mono hJO)
      hφ.continuous hφK hφJ
    have hWint : (∫ x, W x * φ x ∂ν) =
        rate * (∫ x, U x * φ x ∂ν) - ∫ x, V x * φ x ∂ν := by
      have he : (fun x => W x * φ x) = fun x => rate * (U x * φ x) - V x * φ x := by
        funext x
        unfold W
        ring
      rw [he,integral_sub (hIU.const_mul _) hIV,integral_const_mul]
    rw [hToJ _ hSupportL,hToJ _ (hSupport V),hToJ _ (hSupport U)] at hw
    rw [hWint]
    apply mul_left_cancel₀ hC.ne'
    linarith only [hw, show C * (rate * (∫ x, U x * φ x ∂ν) - ∫ x, V x * φ x ∂ν) =
      rate * (C * (∫ x, U x * φ x ∂ν)) - C * (∫ x, V x * φ x ∂ν) by ring]
  exact (contDiffOn_of_weak_scalarGenerator R₁ hd one_pos (hUc.mono hJO)
      (hWc.mono hJO) hLocalWeak).1

private theorem rankTwo_separated_moment_det_pos
    (hO : IsOpen O) (hOI : O ⊆ I) (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (hPos : ∀ x ∈ O, ∀ y ∈ O, x < y → 0 < D x y)
    {ψ χ : ℝ → ℝ} (hψ : Continuous ψ) (hψK : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O)
    (hχ : Continuous χ) (hχK : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hχ0 : ∀ x, 0 ≤ χ x)
    {p q : ℝ} (hp : 0 < ψ p) (hq : 0 < χ q)
    (hSep : ∀ x ∈ tsupport ψ, ∀ y ∈ tsupport χ, x < y) :
    0 < (∫ x, f x * ψ x ∂μ) * (∫ y, g y * χ y ∂μ) -
      (∫ x, g x * ψ x ∂μ) * (∫ y, f y * χ y ∂μ) := by
  let U (x : ℝ) := ∫ y, D x y * χ y ∂μ
  let F := ∫ y, f y * χ y ∂μ
  let G := ∫ y, g y * χ y ∂μ
  have hU (x : ℝ) : U x = f x * G - g x * F :=
    rankTwo_pairing_eq R hc hk hOI hf hg hχ hχK hχO x
  have hUC : ContinuousOn U O := ((hf.mul continuousOn_const).sub (hg.mul continuousOn_const)).congr
    (fun x _ => hU x)
  have hpS : p ∈ Function.support ψ := hp.ne'
  have hqS : q ∈ tsupport χ := subset_tsupport _ hq.ne'
  have hUpos (x : ℝ) (hx : x ∈ Function.support ψ) : 0 < U x := by
    have hxS : x ∈ tsupport ψ := subset_tsupport _ hx
    have hDV : ContinuousOn (D x) O := by
      unfold rankTwoAlternant
      exact (hg.const_mul (f x)).sub (hf.const_mul (g x))
    have hL (y : ℝ) (hy : y ∈ tsupport χ) :
        0 < D x y := hPos x (hψO hxS) y (hχO hy) (hSep x hxS y hy)
    exact integral_speed_mul_compact_pos R hc hk hO hOI hDV hχ hχK hχO hχ0
      (fun y hy => (hL y (subset_tsupport _ hy)).le) (mul_pos (hL q hqS) hq)
  have hInt := integral_speed_mul_compact_pos R hc hk hO hOI hUC hψ hψK hψO hψ0
    (fun x hx => (hUpos x hx).le) (mul_pos (hUpos p hpS) hp)
  have hfI := integrable_speed_mul_compact R hc hk hOI hf hψ hψK hψO
  have hgI := integrable_speed_mul_compact R hc hk hOI hg hψ hψK hψO
  have hEq : (fun x => U x * ψ x) = fun x => G * (f x * ψ x) - F * (g x * ψ x) := by
    funext x
    rw [hU]
    ring
  rw [hEq,integral_sub (hfI.const_mul _) (hgI.const_mul _),integral_const_mul,integral_const_mul] at hInt
  simpa only [F,G,mul_comm] using hInt

/-- Positivity on ordered pairs supplies two independent compact test
projections. Their inversion recovers both literal columns near any
point of the continuity domain. -/
theorem rankTwo_columns_contDiffAt_of_orderedPairWeakGenerator
    (hO : IsOpen O) (hOI : O ⊆ I) (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (hPos : ∀ x ∈ O, ∀ y ∈ O, x < y → 0 < D x y)
    (hWeak : HasOrderedPairWeakGeneratorOn a b I O c k rate D)
    {x₀ : ℝ} (hx₀ : x₀ ∈ O) :
    ContDiffAt ℝ 2 f x₀ ∧ ContDiffAt ℝ 2 g x₀ := by
  obtain ⟨l,r,hx,hrange⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hx₀)
  obtain ⟨e,hxe,her⟩ := exists_between hx.2
  obtain ⟨d,hxd,hde⟩ := exists_between hxe
  obtain ⟨p,hdp,hpe⟩ := exists_between hde
  obtain ⟨q,heq,hqr⟩ := exists_between her
  let J := Ioo l d
  have hxJ : x₀ ∈ J := ⟨hx.1,hxd⟩
  have hJO : J ⊆ O := fun x hx => hrange ⟨hx.1,hx.2.trans (hde.trans her)⟩
  have hProbe {v w : ℝ} (hv : l ≤ v) (hw : w ≤ r) : Ioo v w ⊆ O :=
    fun x hx => hrange ⟨hv.trans_lt hx.1,hx.2.trans_le hw⟩
  obtain ⟨ψ,hψS,hψK,hψ,hψB,hψp⟩ :=
    exists_contDiff_tsupport_subset (n := 2) (isOpen_Ioo.mem_nhds ⟨hdp,hpe⟩)
  obtain ⟨χ,hχS,hχK,hχ,hχB,hχq⟩ :=
    exists_contDiff_tsupport_subset (n := 2) (isOpen_Ioo.mem_nhds ⟨heq,hqr⟩)
  have hψO : tsupport ψ ⊆ O := hψS.trans (hProbe (hx.1.trans hxd).le her.le)
  have hχO : tsupport χ ⊆ O := hχS.trans (hProbe (hx.1.trans hxe).le le_rfl)
  have hPairSep (x : ℝ) (hx : x ∈ tsupport ψ) (y : ℝ) (hy : y ∈ tsupport χ) :
      x < y := (hψS hx).2.trans (hχS hy).1
  have hDet := rankTwo_separated_moment_det_pos R hc hk hO hOI hf hg hPos
    hψ.continuous hψK hψO hχ.continuous hχK hχO
    (fun x => (hψB (mem_range_self x)).1) (fun x => (hχB (mem_range_self x)).1)
    (show 0 < ψ p from hψp ▸ zero_lt_one) (show 0 < χ q from hχq ▸ zero_lt_one) hPairSep
  let U (x : ℝ) := ∫ y, D x y * ψ y ∂μ
  let V (x : ℝ) := ∫ y, D x y * χ y ∂μ
  have hU : ContDiffOn ℝ 2 U J := rankTwo_projection_contDiffOn_of_weak R hc hk
    hOI hf hg hWeak isOpen_Ioo ordConnected_Ioo hJO hxJ hψ hψK hψO
    (fun x hx y hy => hx.2.trans (hψS hy).1)
  have hV : ContDiffOn ℝ 2 V J := rankTwo_projection_contDiffOn_of_weak R hc hk
    hOI hf hg hWeak isOpen_Ioo ordConnected_Ioo hJO hxJ hχ hχK hχO
    (fun x hx y hy => hx.2.trans (hde.trans (hχS hy).1))
  let A₁ := ∫ x, f x * ψ x ∂μ
  let B₁ := ∫ x, g x * ψ x ∂μ
  let A₂ := ∫ x, f x * χ x ∂μ
  let B₂ := ∫ x, g x * χ x ∂μ
  let Δ := A₁*B₂ - B₁*A₂
  have hΔ : Δ ≠ 0 := hDet.ne'
  have hUf (x : ℝ) : U x = f x * B₁ - g x * A₁ :=
    rankTwo_pairing_eq R hc hk hOI hf hg hψ.continuous hψK hψO x
  have hVf (x : ℝ) : V x = f x * B₂ - g x * A₂ :=
    rankTwo_pairing_eq R hc hk hOI hf hg hχ.continuous hχK hχO x
  have hF : f = fun x => (A₁*V x - A₂*U x) / Δ := by
    funext x
    apply (eq_div_iff hΔ).mpr
    rw [hUf,hVf]
    unfold Δ
    ring
  have hG : g = fun x => (B₁*V x - B₂*U x) / Δ := by
    funext x
    apply (eq_div_iff hΔ).mpr
    rw [hUf,hVf]
    unfold Δ
    ring
  constructor
  · rw [hF]
    have hNumerator := ((contDiffOn_const (c := A₁)).mul hV).sub ((contDiffOn_const (c := A₂)).mul hU)
    exact (hNumerator.div_const Δ).contDiffAt (isOpen_Ioo.mem_nhds hxJ)
  · rw [hG]
    have hNumerator := ((contDiffOn_const (c := B₁)).mul hV).sub ((contDiffOn_const (c := B₂)).mul hU)
    exact (hNumerator.div_const Δ).contDiffAt (isOpen_Ioo.mem_nhds hxJ)

/-- Rank-two weak regularity with the literal evaluation determinant and
strictly ordered physical configurations. -/
theorem rankTwo_evaluationColumns_contDiffAt_of_weak
    (g₂ : Fin 2 → ℝ → ℝ) (hO : IsOpen O) (hOI : O ⊆ I)
    (hg₂ : ∀ j, ContinuousOn (g₂ j) O)
    (hPos : ∀ z : Fin 2 → ℝ, StrictMono z → (∀ i, z i ∈ O) → 0 < evaluationDeterminant g₂ z)
    (hWeak : HasOrderedPairWeakGeneratorOn a b I O c k rate (fun x y => evaluationDeterminant g₂ ![x,y]))
    {x₀ : ℝ} (hx₀ : x₀ ∈ O) :
    ∀ j, ContDiffAt ℝ 2 (g₂ j) x₀ := by
  have hD : (fun x y => evaluationDeterminant g₂ ![x,y]) = rankTwoAlternant (g₂ 0) (g₂ 1) := by
    funext x y
    rw [evaluationDeterminant_fin_two]
    rfl
  have hPos' (x : ℝ) (hx : x ∈ O) (y : ℝ) (hy : y ∈ O) (hxy : x < y) :
      0 < rankTwoAlternant (g₂ 0) (g₂ 1) x y := by
    rw [← congrFun (congrFun hD x) y]
    apply hPos
    · exact strictMono_vecEmpty.vecCons hxy
    · intro i
      fin_cases i
      · exact hx
      · exact hy
  rw [hD] at hWeak
  obtain ⟨h₀,h₁⟩ := rankTwo_columns_contDiffAt_of_orderedPairWeakGenerator R hc hk
    hO hOI (hg₂ 0) (hg₂ 1) hPos' hWeak hx₀
  intro j
  fin_cases j
  · exact h₀
  · exact h₁

end InterlacingDiffusions.Analysis
