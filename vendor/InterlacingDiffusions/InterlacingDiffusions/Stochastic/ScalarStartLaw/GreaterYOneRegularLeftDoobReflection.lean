module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftNormalizedKernel

/-! Spatial reflection of the actual normalized operators and the killed-lower eigenrelation. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option quotPrecheck false

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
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
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Pair" => GreaterYInitialLive I (n+1)
local notation "Q" => actualGreaterYOneRegularLeftInteriorPairKernel (n := n+1)
  X Y G R R' D' hNull hc hk L hb hρ hNoise u v
local notation "Qᵣ" => actualGreaterYOneRegularRightInteriorPairKernel (n := n+1)
  Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ
local notation "KY" => actualGreaterYOneRegularLeftInteriorLowerKernel (n := n+1)
  Y G R R' D' hNull hc hk L hb hρ hNoise u v
local notation "KYᵣ" => actualGreaterYOneRegularRightInteriorLowerKernel (n := n+1)
  Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ
local notation "KX" => actualFellerKMKernel (n := n+1) X R hNull hc hk
local notation "KXᵣ" => actualFellerKMKernel (n := n+1) Xᵣ R.reflectSpace hNull hcᵣ hk
local notation "weakL" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "hWeak" => isClosed_greaterYInterlacing (n+1)
local notation "Π" => liveYProjectionKernel weakL I I
local notation "Πᵣ" => liveYProjectionKernel weakL Iᵣ Iᵣ
local notation "Γ" => physicalWeightedFibreKernel R.isOpen hWeak (actualPhysicalDualSpeed I a b c k)
local notation "Γᵣ" => physicalWeightedFibreKernel R.reflectSpace.isOpen hWeak
  (actualPhysicalDualSpeed Iᵣ aᵣ bᵣ (-c) k)
local notation "iX" => greaterYInteriorChamberReflection I (n+1)
local notation "iY" => greaterYInteriorChamberReflection I (n+2)
local notation "iP" => greaterYInteriorPairReflection I (n+1)
local notation "Dᵣ" => ScalarRegularEndpointLimits.reflectSpace R D
local notation "qᵣ" => reflectedScalarStart q₀


local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "Hᵣ" => actualGreaterYNormalizer (n := n) (c := -c) (k := k) R.reflectSpace
local notation "Λ" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "Λᵣ" => actualGreaterYNormalizedLink (n := n) (c := -c) (k := k) R.reflectSpace
local notation "η" => fellerDoobEigenvalue


local notation "Qh" => actualGreaterYOneRegularLeftInteriorJointDoob (n := n)
  X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN
local notation "KYh" => actualGreaterYOneRegularLeftInteriorLowerDoob (n := n)
  Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN
local notation "KXh" => fun rate h t => actualFellerKMDoobKernel X R hNull hc hk t (η rate t) (H h)
local notation "Dᵣlaw" => ScalarRegularEndpointLimits.reflectSpace R D
local notation "qᵣlaw" => reflectedScalarStart q₀
local notation "hNᵣlaw" => greaterYOneRegularLeft_reflectedFellerLowerN q₀ hN
local notation "Qhᵣ" => actualGreaterYOneRegularRightInteriorJointDoob (n := n)
  Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣlaw Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
  hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣlaw uᵣ vᵣ huvᵣ hNᵣlaw
local notation "KYhᵣ" => actualGreaterYOneRegularRightInteriorLowerDoob (n := n)
  Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
  hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣlaw uᵣ vᵣ huvᵣ hNᵣlaw
local notation "KXhᵣ" => fun rate h t =>
  actualFellerKMDoobKernel Xᵣ R.reflectSpace hNull hcᵣ hk t (η rate t) (Hᵣ h)

include Yᵣ Gᵣ hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftInteriorLowerEigen_reflectSpace
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) :
    ∀ t y, ∫⁻ y', h ((iY).symm y') ∂KYᵣ t y = η rate t * h ((iY).symm y) := by
  intro t y
  have he := hEigen t ((iY).symm y)
  rw [actualGreaterYOneRegularLeftInteriorLowerKernel_eq_transport (n := n+1)
    Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN Yᵣ Gᵣ uᵣ vᵣ huvᵣ,
    transportKernelBetween_apply,(iY).apply_symm_apply,lintegral_map hh (iY).symm.measurable] at he
  exact he

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
/-- The weight at a fixed observation time is transported together with
the original determinant kernels, in both marginals and in the pair. -/
theorem actualGreaterYOneRegularLeftInteriorDoobKernels_eq_transport
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h) (t : ℝ≥0) :
    let hr := h ∘ (iY).symm
    Qh rate h t = transportKernelBetween iP iP (Qhᵣ rate hr t) ∧
    KYh rate h t = transportKernelBetween iY iY (KYhᵣ rate hr t) ∧
    KXh rate h t = transportKernelBetween iX iX (KXhᵣ rate hr t) := by
  let hr := h ∘ (iY).symm
  have hQ := actualGreaterYOneRegularLeftInteriorPairKernel_eq_transport (n := n+1)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t
  have hY := actualGreaterYOneRegularLeftInteriorLowerKernel_eq_transport (n := n+1)
    Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN Yᵣ Gᵣ uᵣ vᵣ huvᵣ t
  have hX := actualFellerKMKernel_eq_reflectSpace (n := n+1) X Xᵣ R hNull hc hk t
  let _ := actualGreaterYOneRegularLeftInteriorPairKernel_isFinite (n := n)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t
  let _ := actualGreaterYOneRegularRightInteriorPairKernel_isFinite (n := n+1)
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣlaw Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣlaw uᵣ vᵣ huvᵣ hNᵣlaw t
  let _ := actualGreaterYOneRegularLeftInteriorLowerKernel_isFinite (n := n+1)
    Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN t
  let _ := actualGreaterYOneRegularRightInteriorLowerKernel_isFinite (n := n+1)
    Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣlaw uᵣ vᵣ huvᵣ hNᵣlaw t
  let _ : IsSFiniteKernel Γ := physicalWeightedFibreKernel_isSFinite R.isOpen hWeak
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  let _ := actualFellerKMKernel_isFinite (n := n+1) X R hNull hc hk t
  let _ := actualFellerKMKernel_isFinite (n := n+1) Xᵣ R.reflectSpace hNull hcᵣ hk t
  have hPair : (h ∘ liveYProjection) ∘ (iP).symm = hr ∘ liveYProjection := by
    funext z
    have he := greaterYInteriorPairReflection_lower I (n+1) ((iP).symm z)
    rw [(iP).apply_symm_apply] at he
    exact congrArg h ((iY).symm_apply_eq.mpr he).symm
  have hH : H h ∘ (iX).symm = Hᵣ hr := by
    funext x
    rw [Function.comp_apply,actualGreaterYNormalizer_eq_transport R hc h hh,
      Function.comp_apply,(iX).apply_symm_apply]
  refine ⟨?_,?_,?_⟩
  · unfold actualGreaterYOneRegularLeftInteriorJointDoob actualGreaterYOneRegularRightInteriorJointDoob
    dsimp only
    simpa only [hPair] using hTransform_of_eq_transportKernelBetween iP (Q t) (Qᵣ t) hQ
      (η rate t) (h ∘ liveYProjection) (hh.comp measurable_liveYProjection)
  · unfold actualGreaterYOneRegularLeftInteriorLowerDoob actualGreaterYOneRegularRightInteriorLowerDoob
    exact hTransform_of_eq_transportKernelBetween iY (KY t) (KYᵣ t) hY (η rate t) h hh
  · unfold actualFellerKMDoobKernel
    dsimp only
    simpa only [hH] using hTransform_of_eq_transportKernelBetween iX (KX t) (KXᵣ t) hX
      (η rate t) (H h) (measurable_kernelNormalizer Γ (hh.comp measurable_liveYProjection))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
