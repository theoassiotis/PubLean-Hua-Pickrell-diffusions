module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftInteriorReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftOneWallReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftBlockRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalPrimitive

/-! Transfer of the literal scalar entries, including the full CDF
and the positive-time Lebesgue densities, under orientation reflection. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem withDensity_map_neg (ν : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    (ν.withDensity f).map (fun z => -z) =
      (ν.map (fun z => -z)).withDensity (fun z => f (-z)) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs,withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs,
    measurableEmbedding_neg.restrict_map,measurableEmbedding_neg.lintegral_map]
  simp only [neg_neg]

private theorem volume_restrict_map_neg (I : Set ℝ) :
    ((volume : Measure ℝ).restrict I).map (fun z => -z) =
      volume.restrict ((fun z : ℝ => -z) ⁻¹' I) := by
  have h := measurableEmbedding_neg.restrict_map (volume : Measure ℝ) ((fun z : ℝ => -z) ⁻¹' I)
  simpa only [Measure.map_neg_eq_self,preimage_preimage,neg_neg,preimage_id'] using h.symm

private theorem eqOn_density_of_withDensity_eq {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hF : ContinuousOn f U) (hG : ContinuousOn g U) (hf : ∀ z ∈ U, 0 ≤ f z) (hg : ∀ z ∈ U, 0 ≤ g z)
    (h : (volume.restrict U).withDensity (fun z => ENNReal.ofReal (f z)) =
      (volume.restrict U).withDensity (fun z => ENNReal.ofReal (g z))) :
    EqOn f g U := by
  have hE := (withDensity_eq_iff_of_sigmaFinite
    (hF.aemeasurable hU.measurableSet).ennreal_ofReal
    (hG.aemeasurable hU.measurableSet).ennreal_ofReal).mp h
  apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) _ hU hF hG
  filter_upwards [hE,ae_restrict_mem hU.measurableSet] with z hEq hz
  have he := congrArg ENNReal.toReal hEq
  rwa [ENNReal.toReal_ofReal (hf z hz),ENNReal.toReal_ofReal (hg z hz)] at he

/-- Reflection of an interior start, used with the actual scalar
families on the original and negated Brownian bases. -/
def reflectedScalarStart {I : Set ℝ} (x : I) : ↑((fun r : ℝ => -r) ⁻¹' I : Set ℝ) :=
  ⟨-x.val,by simpa only [mem_preimage,neg_neg] using x.property⟩

section Primal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)
local notation "han" => (fun t => (hBa t).neg)
local notation "hn" => indep_brownianIncrement_neg ℱ hind

variable (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  {Eᵣ : ScalarInteriorExhaustion ((fun z : ℝ => -z) ⁻¹' I) (-c)}
  (Xᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => -b (-z)) Eᵣ hB.neg ℱ
    (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "hcᵣ" => (reflectedScalarStart (⟨c,hc⟩ : I)).property
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pᵣ" => actualLifetimeRegularDensity Xᵣ R.reflectSpace hNull hcᵣ hk

/-- The actual primal density in the reflected orientation has the exact
source Lebesgue normalization, even for zero start rows. -/
theorem actualLifetimeRegularDensity_reflectSpace
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) (z : I) :
    pᵣ t (-x) (-z.val) = p t x z.val := by
  by_cases hx : x ∈ I
  · let x₀ : I := ⟨x,hx⟩
    let xᵣ := reflectedScalarStart x₀
    have hR := R.reflectSpace
    have hLaw : Xᵣ.kernel hR (xᵣ,t) = (X.kernel R (x₀,t)).map (fun z => -z) :=
      ScalarInteriorFamily.killedLaw_eq_map_reflectSpace (X.interior x₀) (Xᵣ.interior xᵣ) R t
    have hProp := actualLifetimeRegularDensity_properties X R hNull hc hk ht
    have hPropᵣ := actualLifetimeRegularDensity_properties Xᵣ hR hNull hcᵣ hk ht
    rw [(hPropᵣ.1 xᵣ).2,(hProp.1 x₀).2,withDensity_map_neg,Measure.map_neg_eq_self] at hLaw
    have hLawR := congrArg (fun μ : Measure ℝ => μ.restrict Iᵣ) hLaw
    simp only [restrict_withDensity hR.isOpen.measurableSet] at hLawR
    have hpᵣ := actualLifetimeRegularDensity_continuousOn_terminal Xᵣ hR hNull hcᵣ hk ht xᵣ
    have hp := (actualLifetimeRegularDensity_continuousOn_terminal X R hNull hc hk ht x₀).comp
      continuous_neg.continuousOn (fun _ h => h)
    have he := eqOn_density_of_withDensity_eq hR.isOpen hpᵣ hp
      (fun y _ => hPropᵣ.2.1 xᵣ y) (fun y _ => hProp.2.1 x₀ (-y)) hLawR
      (reflectedScalarStart z).property
    simpa only [xᵣ,x₀,reflectedScalarStart,Function.comp_apply,neg_neg] using he
  · unfold actualLifetimeRegularDensity lifetimeHalfTimeLebesgueDensity halfTimeRieszDensity
    simp [actualLifetimeRieszRow,hx]

include R hNull in
/-- The full absorbed CDF reflects with the actual endpoint masses and
the exact value at the finite absorbing start. -/
theorem absorbingPrimalCDF_reflectSpace
    (D : ScalarRegularEndpointLimits a b I wall)
    {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x ∈ insert wall I) (z : I) :
    Xᵣ.absorbedRealCDF t (-x) (-z.val) = 1 - absorbingLeftBlockCDF (wall := wall) X (t : ℝ) x z.val := by
  rcases mem_insert_iff.mp hx with rfl | hx
  · simp [LifetimeScalarKernelFamily.absorbedRealCDF,absorbingLeftBlockCDF,D.endpoint_outside]
  · have hNe : x ≠ wall := fun he => D.endpoint_outside (he ▸ hx)
    let x₀ : I := ⟨x,hx⟩
    let xᵣ := reflectedScalarStart x₀
    let μ : Measure EReal := (X.interior x₀).absorbedLaw t
    have hMass := (X.interior x₀).absorbedLaw_probability t
    let : IsProbabilityMeasure μ := hMass
    have hAtom : μ {(z.val : EReal)} = 0 :=
      (X.interior x₀).absorbedLaw_singleton_interior R (fun N _ hN => hNull N hN) ht z.property
    have hLaw : (Xᵣ.interior xᵣ).absorbedLaw t = μ.map (fun z => -z) :=
      ScalarInteriorFamily.absorbedLaw_eq_map_reflectSpace (X.interior x₀) (Xᵣ.interior xᵣ) R
        (fun N _ hN => hNull N hN) t
    rw [absorbingLeftBlockCDF,ite_eq_right hNe,Real.toNNReal_coe]
    change Xᵣ.absorbedRealCDF t xᵣ.val (-z.val) = 1 - X.absorbedRealCDF t x₀.val z.val
    rw [Xᵣ.absorbedRealCDF_apply xᵣ.property,X.absorbedRealCDF_apply x₀.property]
    change ((Xᵣ.interior xᵣ).absorbedLaw t).real (Iic ((-z.val : ℝ) : EReal)) = 1 - μ.real (Iic (z.val : EReal))
    rw [hLaw,EReal.coe_neg]
    exact reflectedAbsorbedCDF_eq_one_sub_of_no_atom μ (z.val : EReal) hAtom

end Primal

section Reflected
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {E : ScalarInteriorExhaustion I c} {W : ScalarOneWallExhaustion I true wall}

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "dᵣ" => fun z : ℝ => -d (-z)
local notation "han" => (fun t => (hBa t).neg)
local notation "hn" => indep_brownianIncrement_neg ℱ hind

variable (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  {Eᵣ : ScalarInteriorExhaustion ((fun z : ℝ => -z) ⁻¹' I) (-c)}
  {Wᵣ : ScalarOneWallExhaustion ((fun z : ℝ => -z) ⁻¹' I) false (-wall)}
  (Yᵣ : OneWallLifetimeKernelFamily (fun z => a (-z)) (fun z => -d (-z)) Wᵣ hB.neg ℱ
    (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Gᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => deriv (fun y => a (-y)) z-(-d (-z)))
    Eᵣ hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (R : ScalarDiffusionRegularOn a d I) (D : ScalarRegularEndpointLimits a d I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val) (uᵣ vᵣ : ↑((fun z : ℝ => -z) ⁻¹' I : Set ℝ)) (huvᵣ : uᵣ.val < vᵣ.val)
  (hEnd : scalarFellerUpperSigma a d I c k q₀.val = ⊤ ∨ scalarFellerUpperN a d I c k q₀.val = ⊤)

local notation "hcᵣ" => (reflectedScalarStart (⟨c,hc⟩ : I)).property
local notation "hBndᵣ" => lipschitzOnWith_reflectSpace hb
local notation "hYWᵣ" => scalarNoiseBound_reflectSpace hNoise
local notation "q₀ᵣ" => reflectedScalarStart q₀
local notation "Dᵣ" => ScalarRegularEndpointLimits.reflectSpace R D
local notation "p" => Y.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "pᵣ" => Yᵣ.averagedDensity Gᵣ hNull R.reflectSpace Dᵣ L hBndᵣ hρ hYWᵣ hcᵣ hk

include q₀ huv huvᵣ hEnd in
/-- The actual continued reflected density transports under spatial
reflection, including starts at the genuine reflecting wall. -/
theorem oneWallAveragedDensity_reflectSpace_right_of_left
    {t : ℝ≥0} (ht : 0 < t) (x : ↑(insert wall I : Set ℝ)) (z : I) :
    pᵣ t uᵣ vᵣ (-x.val) (-z.val) = p t u v x.val z.val := by
  let xᵣ := OneWallLifetimeKernelFamily.reflectedOneWallStart x
  have hR := R.reflectSpace
  have hEnds : scalarFellerLowerSigma aᵣ dᵣ Iᵣ (-c) k (reflectedScalarStart q₀).val = ⊤ ∨
      scalarFellerLowerN aᵣ dᵣ Iᵣ (-c) k (reflectedScalarStart q₀).val = ⊤ := by
    change scalarFellerLowerSigma aᵣ dᵣ Iᵣ (-c) k (-q₀.val) = ⊤ ∨
      scalarFellerLowerN aᵣ dᵣ Iᵣ (-c) k (-q₀.val) = ⊤
    rwa [scalarFellerLowerSigma_reflectSpace,scalarFellerLowerN_reflectSpace]
  have hLaw : Yᵣ.realTimeKernel hNull hR Dᵣ L hBndᵣ hρ hYWᵣ t xᵣ.val =
      (Y.realTimeKernel hNull R D L hb hρ hNoise t x.val).map (fun z => -z) := by
    change Yᵣ.realStartKernel hNull hR Dᵣ L hBndᵣ hρ hYWᵣ (xᵣ.val,t) =
      (Y.realStartKernel hNull R D L hb hρ hNoise (x.val,t)).map (fun z => -z)
    rw [Yᵣ.realStartKernel_apply_of_mem hNull hR Dᵣ L hBndᵣ hρ hYWᵣ _ xᵣ.property,
      Y.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise _ x.property]
    exact Y.law_eq_map_reflectSpace Yᵣ R D L hb hρ hNoise x t
  have hDen := Y.realTimeKernel_eq_withDensity_averagedDensity_insertWall G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht x.property
  have hDenᵣ := Yᵣ.realTimeKernel_eq_withDensity_averagedDensity_insertWall Gᵣ hR Dᵣ hNull hcᵣ hk L hBndᵣ hρ hYWᵣ
    q₀ᵣ uᵣ vᵣ huvᵣ hEnds ht xᵣ.property
  rw [hDen,hDenᵣ,withDensity_map_neg,volume_restrict_map_neg] at hLaw
  have hpᵣ := Yᵣ.averagedDensity_continuousOn_terminal_insertWall Gᵣ hR Dᵣ hNull hcᵣ hk L hBndᵣ hρ hYWᵣ
    q₀ᵣ uᵣ vᵣ huvᵣ hEnds ht xᵣ.property
  have hp := (Y.averagedDensity_continuousOn_terminal_insertWall G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht x.property).comp continuous_neg.continuousOn (fun _ h => h)
  have he := eqOn_density_of_withDensity_eq hR.isOpen hpᵣ hp
    (fun _ hy => Yᵣ.averagedDensity_nonneg_insertWall Gᵣ hR Dᵣ hNull hcᵣ hk L hBndᵣ hρ hYWᵣ
      q₀ᵣ uᵣ vᵣ huvᵣ hEnds ht xᵣ.property hy)
    (fun _ hy => Y.averagedDensity_nonneg_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht x.property hy)
    hLaw (reflectedScalarStart z).property
  simpa only [xᵣ,OneWallLifetimeKernelFamily.reflectedOneWallStart,reflectedScalarStart,Function.comp_apply,
    neg_neg] using he

end Reflected

end InterlacingDiffusions.Stochastic.ScalarStartLaw
