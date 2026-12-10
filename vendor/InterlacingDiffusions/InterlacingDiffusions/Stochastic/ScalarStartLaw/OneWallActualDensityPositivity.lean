module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallInteriorSubmeasure

/-! A genuine unreflected interior-killed transition is dominated by the
continued one-wall path. Its positive density gives strict positivity at
every interior pair for the continued positive-time density. -/

@[expose] public section
noncomputable section
open Classical Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {E' : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E' hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

local notation "m" => scalarSpeedDensity a b c k
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "H" => relativeDensity G hNull R hc hk
local notation "p" => F.averagedDensity G hNull R D L hb hρ hnoise hc hk

include hq hEnd in
theorem actualInteriorDensity_le_averagedDensity (U : LifetimeScalarKernelFamily a b E' hB ℱ hBa hind)
    {t : ℝ≥0} (ht : 0 < t) (u v x y : I) (huv : u.val < v.val) :
    actualLifetimeRegularDensity U R hNull hc hk t x.val y.val ≤ p t u v x.val y.val := by
  let p₀ := actualLifetimeRegularDensity U R hNull hc hk t x.val
  let p₁ := p t u v x.val
  let d := fun z => p₀ z - p₁ z
  let μ := U.kernel R (x,t)
  let νx := κ t x.val
  have hP := actualLifetimeRegularDensity_properties U R hNull hc hk ht
  have hDom : μ ≤ νx := by
    change U.kernel R (x,t) ≤ F.realStartKernel hNull R D L hb hρ hnoise (x.val,t)
    rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x.val,t) (Or.inr x.property)]
    exact F.interior_kernel_le_law U R D t x
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (p₀ z)) := (hP.1 x).2
  have hC₀ : ContinuousOn p₀ I :=
    actualLifetimeRegularDensity_continuousOn_terminal U R hNull hc hk ht x
  have hC₁ : ContinuousOn p₁ I :=
    F.averagedDensity_continuousOn_terminal G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v x huv.le
  change p₀ y.val ≤ p₁ y.val
  by_contra! hy
  have hyPos : d y.val ∈ Ioi 0 := sub_pos.mpr hy
  have hNear : ∀ᶠ z : ℝ in 𝓝 y.val, 0 < d z :=
    ((hC₀.sub hC₁).continuousAt (R.isOpen.mem_nhds y.property)).tendsto (isOpen_Ioi.mem_nhds hyPos)
  have hOpen : {z | 0 < d z ∧ z ∈ I} ∈ 𝓝 y.val := hNear.and (R.isOpen.mem_nhds y.property)
  obtain ⟨l,r,_,hJ,hJI⟩ := exists_Icc_mem_subset_of_mem_nhds hOpen
  have hyJ : y.val ∈ Ioo l r := by
    simpa only [interior_Icc] using (mem_interior_iff_mem_nhds.mpr hJ)
  have hlr := hyJ.1.trans hyJ.2
  let S := Ioc l r
  have hSeg : Icc l r ⊆ I := fun z hz => (hJI hz).2
  have hDPos (z : ℝ) (hz : z ∈ S) : 0 < d z := (hJI (Ioc_subset_Icc_self hz)).1
  have hI₀ : IntegrableOn p₀ S := ((hC₀.mono hSeg).integrableOn_compact (μ := volume)
    isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hI₁ : IntegrableOn p₁ S := ((hC₁.mono hSeg).integrableOn_compact (μ := volume)
    isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hD : IntegrableOn d S := hI₀.sub hI₁
  have hDNonneg : 0 ≤ᵐ[volume.restrict S] d := by
    filter_upwards [ae_restrict_mem (s := S) measurableSet_Ioc] with z hz using (hDPos z hz).le
  have hSi : S ⊆ Function.support d := fun z hz => (hDPos z hz).ne'
  have hDInt : 0 < ∫ z in S, d z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hDNonneg hD,inter_eq_right.mpr hSi,
      Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)
  have hνx : νx.real S = ∫ z in S, p₁ z :=
    F.realTimeKernel_Ioc_eq_integral_averagedDensity G hNull R D L hb hρ hnoise hc hk hq hEnd ht
      u v x ⟨l,hSeg (left_mem_Icc.mpr hlr.le)⟩ ⟨r,hSeg (right_mem_Icc.mpr hlr.le)⟩ huv hlr.le
  have hμx : μ.real S = ∫ z in S, p₀ z := by
    rw [hμ,measureReal_def,withDensity_apply _ measurableSet_Ioc]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hP.2.1 x)) hI₀.aestronglyMeasurable).symm
  have hFin : νx S ≠ ∞ := measure_ne_top _ _
  have hMass : μ.real S ≤ νx.real S :=
    ENNReal.toReal_mono hFin (Measure.le_iff.mp hDom S measurableSet_Ioc)
  rw [hμx,hνx] at hMass
  change 0 < ∫ z in S, p₀ z - p₁ z at hDInt
  rw [integral_sub hI₀ hI₁] at hDInt
  exact (sub_pos.mp hDInt).not_ge hMass

include hq hEnd in
theorem averagedDensity_pos {t : ℝ≥0} (ht : 0 < t) (u v x y : I) (huv : u.val < v.val) :
    0 < p t u v x.val y.val := by
  obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) R hc E'
  exact ((actualLifetimeRegularDensity_properties U R hNull hc hk ht).2.2.1 x y).trans_le
    (F.actualInteriorDensity_le_averagedDensity G hNull R D L hb hρ hnoise hc hk hq hEnd U ht u v x y huv)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
