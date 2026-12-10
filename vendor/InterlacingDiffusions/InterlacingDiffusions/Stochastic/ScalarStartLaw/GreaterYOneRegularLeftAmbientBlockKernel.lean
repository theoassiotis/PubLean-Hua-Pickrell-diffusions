module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftBlockReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftKernelConjugation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightKernelIdentification

/-! The actual Borel kernel for the literal absorbing-left block, identified
with the oriented transport of the checked absorbing-right kernel. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {E : ScalarInteriorExhaustion I c} {W : ScalarOneWallExhaustion I true wall}
  {Eᵣ : ScalarInteriorExhaustion ((fun z : ℝ => -z) ⁻¹' I) (-c)}
  {Wᵣ : ScalarOneWallExhaustion ((fun z : ℝ => -z) ⁻¹' I) false (-wall)}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (Xᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => -b (-z)) Eᵣ
    hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Yᵣ : OneWallLifetimeKernelFamily (fun z => a (-z)) (fun z => -d (-z)) Wᵣ
    hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Gᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => deriv (fun y => a (-y)) z-(-d (-z)))
    Eᵣ hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (uᵣ vᵣ : ↑((fun z : ℝ => -z) ⁻¹' I : Set ℝ)) (huvᵣ : uᵣ.val < vᵣ.val)
  (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)
local notation "hcᵣ" => (reflectedScalarStart (⟨c,hc⟩ : I)).property
local notation "hbᵣ" => lipschitzOnWith_reflectSpace hb
local notation "hNoiseᵣ" => scalarNoiseBound_reflectSpace hNoise
local notation "Dᵣ'" => ScalarRegularEndpointLimits.reflectSpace R' D'

variable {n : ℕ}
local notation "Idx" => Fin n ⊕ Fin (n+1)
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "Liveᵣ" => greaterYOneRegularRightLiveState n Iᵣ (-wall)
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "Oᵣ" => rankedInteriorTerminal (greaterYFlowRankEquiv n) Iᵣ
local notation "e" => greaterYReverseMeasurableEquiv n
local notation "Dᵣ" => ScalarRegularEndpointLimits.reflectSpace R D
local notation "qᵣ" => reflectedScalarStart q₀
local notation "raw" => absorbingGreaterYLeftBlockDensity (n := n) X Y G R R' D' hNull hc hk L hb hρ hNoise u v
local notation "rawᵣ" => absorbingRightBlockDensity Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ'
  hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ (greaterYRankStep n)
local notation "weightᵣ" => actualGreaterYOneRegularRightAmbientBlockWeight (n := n)
  Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ
local notation "Kᵣ" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n)
  Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ

/-- Weight of the literal left block on the physical live carrier and the
strict terminal chamber. -/
def actualGreaterYOneRegularLeftAmbientBlockWeight (t : ScalarPositiveTime) (x z : Idx → ℝ) : ℝ≥0∞ :=
  (Live ×ˢ O).indicator (fun w => ENNReal.ofReal (raw t.val w.1 w.2)) (x,z)

local notation "weight" => actualGreaterYOneRegularLeftAmbientBlockWeight (n := n)
  X Y G R R' D' hNull hc hk L hb hρ hNoise u v

include D hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftAmbientBlockWeight_eq_reflection
    (t : ScalarPositiveTime) (x z : Idx → ℝ) : weight t x z = weightᵣ t (e x) (e z) := by
  have hx := greaterYReverseMeasurableEquiv_mem_live_iff (I := I) (wall := wall) x
  have hz := mem_rankedInteriorTerminal_reverseNegate_iff (I := I) z
  have hBoth : (e x,e z) ∈ Liveᵣ ×ˢ Oᵣ ↔ (x,z) ∈ Live ×ˢ O := and_congr hx hz
  by_cases hw : (x,z) ∈ Live ×ˢ O
  · rw [actualGreaterYOneRegularLeftAmbientBlockWeight,actualGreaterYOneRegularRightAmbientBlockWeight,
      indicator_of_mem hw,indicator_of_mem (hBoth.mpr hw)]
    have hDet := absorbingGreaterYBlock_det_reflectSpace X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull
      hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ (Or.inr hN)
      (NNReal.coe_pos.mpr t.property) x z hw.1.2.2
      (rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hw.2)
    exact congrArg ENNReal.ofReal hDet.symm
  · rw [actualGreaterYOneRegularLeftAmbientBlockWeight,actualGreaterYOneRegularRightAmbientBlockWeight,
      indicator_of_notMem hw,indicator_of_notMem (fun h => hw (hBoth.mp h))]

include hN in
private theorem reflected_opposite_N : scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (reflectedScalarStart q₀).val = ⊤ := by
  change scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (-q₀.val) = ⊤
  rwa [scalarFellerLowerN_reflectSpace]

/-- The prescribed version of the Siegmund drift still agrees with the
literal derivative on the reflected open interval. -/
theorem dualDrift_eqOn_reflectSpace
    (R : ScalarDiffusionRegularOn a b I) (hd : EqOn d (fun z => deriv a z-b z) I) :
    EqOn (fun z => -d (-z)) (fun z => deriv (fun y => a (-y)) z - (-b (-z)))
      ((fun r : ℝ => -r) ⁻¹' I) := by
  intro z hz
  exact (congrArg Neg.neg (hd (show -z ∈ I from hz))).trans (scalarDualDrift_reflectSpace R hz).symm

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
theorem measurable_actualGreaterYOneRegularLeftAmbientBlockWeight_joint :
    Measurable (fun p : ScalarPositiveTime × (Idx → ℝ) × (Idx → ℝ) => weight p.1 p.2.1 p.2.2) := by
  have hW := measurable_actualGreaterYOneRegularRightAmbientBlockWeight_joint (n := n)
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ (reflected_opposite_N q₀ hN)
  have hm : Measurable (fun p : ScalarPositiveTime × (Idx → ℝ) × (Idx → ℝ) =>
      (p.1,e p.2.1,e p.2.2)) :=
    measurable_fst.prodMk (((greaterYReverseMeasurableEquiv n).measurable.comp measurable_snd.fst).prodMk
      ((greaterYReverseMeasurableEquiv n).measurable.comp measurable_snd.snd))
  convert hW.comp hm using 1
  funext p
  exact actualGreaterYOneRegularLeftAmbientBlockWeight_eq_reflection X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
    hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN p.1 p.2.1 p.2.2

/-- The literal absorbing-left transition acts on the ambient pair, with
the identity kernel at zero elapsed time. -/
def actualGreaterYOneRegularLeftAmbientBlockKernel (t : ℝ≥0) : Kernel (Idx → ℝ) (Idx → ℝ) :=
  if ht : 0 < t then densityKernel (volume.restrict O) (weight ⟨t,ht⟩) else Kernel.id

local notation "K" => actualGreaterYOneRegularLeftAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hb hρ hNoise u v

@[simp] theorem actualGreaterYOneRegularLeftAmbientBlockKernel_zero : K 0 = Kernel.id :=
  dite_eq_right (lt_irrefl _)

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftAmbientBlockKernel_apply {t : ℝ≥0} (ht : 0 < t)
    {x : Idx → ℝ} (hx : x ∈ Live) :
    K t x = (volume.restrict O).withDensity (fun z => ENNReal.ofReal (raw t x z)) := by
  have hM := Measurable.of_uncurry_left (f := fun r (p : (Idx → ℝ) × (Idx → ℝ)) => weight r p.1 p.2)
    (measurable_actualGreaterYOneRegularLeftAmbientBlockWeight_joint (n := n)
      X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN)
    (x := ⟨t,ht⟩)
  rw [actualGreaterYOneRegularLeftAmbientBlockKernel,dite_eq_left ht,densityKernel_apply _ hM]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen).measurableSet]
    with z hz
  exact indicator_of_mem (s := Live ×ˢ O) (show (x,z) ∈ Live ×ˢ O from ⟨hx,hz⟩) _

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftAmbientBlockKernel_apply_of_notMem {t : ℝ≥0} (ht : 0 < t)
    {x : Idx → ℝ} (hx : x ∉ Live) : K t x = 0 := by
  have hM := Measurable.of_uncurry_left (f := fun r (p : (Idx → ℝ) × (Idx → ℝ)) => weight r p.1 p.2)
    (measurable_actualGreaterYOneRegularLeftAmbientBlockWeight_joint (n := n)
      X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN)
    (x := ⟨t,ht⟩)
  rw [actualGreaterYOneRegularLeftAmbientBlockKernel,dite_eq_left ht,densityKernel_apply _ hM]
  have hzero : weight ⟨t,ht⟩ x = 0 := funext fun z => indicator_of_notMem (fun h => hx h.1) _
  rw [hzero,withDensity_zero]

include D hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftAmbientBlockKernel_eq_transport (t : ℝ≥0) :
    K t = transportKernel e (Kᵣ t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualGreaterYOneRegularLeftAmbientBlockKernel_zero,actualGreaterYOneRegularRightAmbientBlockKernel_zero,
      transportKernel_id]
  have hMeas := Measurable.of_uncurry_left (f := fun r (p : (Idx → ℝ) × (Idx → ℝ)) => weight r p.1 p.2)
    (measurable_actualGreaterYOneRegularLeftAmbientBlockWeight_joint (n := n)
      X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN) (x := ⟨t,ht⟩)
  have hMeasᵣ := measurable_actualGreaterYOneRegularRightAmbientBlockWeight (n := n)
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ (reflected_opposite_N q₀ hN) ⟨t,ht⟩
  ext w s hs
  rw [transportKernel_apply,actualGreaterYOneRegularLeftAmbientBlockKernel,dite_eq_left ht,
    actualGreaterYOneRegularRightAmbientBlockKernel,dite_eq_left ht,
    densityKernel_apply _ hMeas,densityKernel_apply _ hMeasᵣ,
    map_withDensity_measurableEquiv_of_inverse,greaterYReverseMeasurableEquiv_symm,
    map_restrict_rankedInteriorTerminal_greaterYReverse]
  congr 2
  funext z
  exact actualGreaterYOneRegularLeftAmbientBlockWeight_eq_reflection X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
    hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN ⟨t,ht⟩ w z

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
/-- The literal left determinant is nonnegative on the physical live starts
and strict terminal observations. -/
theorem absorbingGreaterYLeftBlockDensity_nonnegative {t : ℝ≥0} (ht : 0 < t)
    {x z : Idx → ℝ} (hx : x ∈ Live) (hz : z ∈ O) : 0 ≤ raw t x z := by
  have hxᵣ : e x ∈ Liveᵣ := (greaterYReverseMeasurableEquiv_mem_live_iff x).mpr hx
  have hzᵣ : e z ∈ Oᵣ := (mem_rankedInteriorTerminal_reverseNegate_iff z).mpr hz
  have hDet : rawᵣ t (e x) (e z) = raw t x z :=
    absorbingGreaterYBlock_det_reflectSpace X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull
      hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ (Or.inr hN) (NNReal.coe_pos.mpr ht) x z hx.2.2
    (rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hz)
  rw [← hDet]
  exact absorbingRightBlockDensity_nonneg_on_ranked Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ Dᵣ'
    (dualDrift_eqOn_reflectSpace R hd) hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ
    (reflected_opposite_N q₀ hN) ht hxᵣ hzᵣ

end InterlacingDiffusions.Stochastic.ScalarStartLaw
