module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftInteriorOperators

/-! The literal absorbing-left normalized link and three Doob semigroups. -/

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

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
/-- The joint transform uses the original block and the weight of the autonomous lower row. -/
def actualGreaterYOneRegularLeftInteriorJointDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Pair Pair :=
  let _ := actualGreaterYOneRegularLeftInteriorPairKernel_isFinite (n := n)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t
  hTransform (Q t) (η rate t) (h ∘ liveYProjection)

include hd q₀ huv hN in
/-- The lower transform acts on the collision-killed reflected dual row. -/
def actualGreaterYOneRegularLeftInteriorLowerDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Lower Lower :=
  let _ := actualGreaterYOneRegularLeftInteriorLowerKernel_isFinite (n := n+1)
    Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN t
  hTransform (KY t) (η rate t) h

local notation "Qh" => actualGreaterYOneRegularLeftInteriorJointDoob (n := n)
  X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN
local notation "KYh" => actualGreaterYOneRegularLeftInteriorLowerDoob (n := n)
  Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN
local notation "KXh" => fun rate h t => actualFellerKMDoobKernel X R hNull hc hk t (η rate t) (H h)

include hc in
theorem actualGreaterYNormalizer_eq_transport (h : Lower → ℝ≥0∞) (hh : Measurable h) :
    H h = Hᵣ (h ∘ (iY).symm) ∘ iX := by
  have hw : (h ∘ liveYProjection) ∘ (iP).symm = (h ∘ (iY).symm) ∘ liveYProjection := by
    funext z
    have he := greaterYInteriorPairReflection_lower I (n+1) ((iP).symm z)
    rw [(iP).apply_symm_apply] at he
    exact congrArg h ((iY).symm_apply_eq.mpr he).symm
  unfold actualGreaterYNormalizer
  rw [actualGreaterYPhysicalWeightedFibreKernel_eq_transport (n := n+1) R hc,
    kernelNormalizer_transportKernelBetween _ _ _ _ (hh.comp measurable_liveYProjection),hw]

include hc in
theorem actualGreaterYNormalizedLink_eq_transport (h : Lower → ℝ≥0∞) (hh : Measurable h) :
    Λ h = transportKernelBetween iX iP (Λᵣ (h ∘ (iY).symm)) := by
  let _ : IsSFiniteKernel Γᵣ := physicalWeightedFibreKernel_isSFinite R.reflectSpace.isOpen hWeak
    (actualPhysicalDualSpeed_ne_top (I := Iᵣ) (a := aᵣ) (b := bᵣ) (c := -c) (k := k))
  have hw : (h ∘ liveYProjection) ∘ (iP).symm = (h ∘ (iY).symm) ∘ liveYProjection := by
    funext z
    have he := greaterYInteriorPairReflection_lower I (n+1) ((iP).symm z)
    rw [(iP).apply_symm_apply] at he
    exact congrArg h ((iY).symm_apply_eq.mpr he).symm
  unfold actualGreaterYNormalizedLink
  dsimp only
  simp only [actualGreaterYPhysicalWeightedFibreKernel_eq_transport (n := n+1) R hc]
  rw [normalizedLink_transportKernelBetween _ _ _ _ (hh.comp measurable_liveYProjection),hw]

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
/-- The actual full-fibre integral is an eigenfunction of the killed
primal Karlin–McGregor kernel, with the original lower eigenvalue. -/
theorem actualGreaterYOneRegularLeftNormalizer_eigen
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) (t : ℝ≥0) (x : Upper) :
    ∫⁻ x', H h x' ∂KX t x = η rate t * H h x :=
  kernelNormalizer_eigen_of_intertwining (KX t) (Q t) Γ
    (hh.comp measurable_liveYProjection) (η rate t)
    (eigen_comp_projection measurable_liveYProjection (Q t) (KY t)
      (actualGreaterYOneRegularLeftInteriorPairKernel_project_y X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
        hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t) hh (hEigen t))
    (actualGreaterYOneRegularLeftInteriorWeightedLink_intertwining X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
      hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t) x

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
/-- The normalized joint transition projects onto the original lower
Doob law, using the all-time killed lower eigenrelation. -/
theorem actualGreaterYOneRegularLeftInteriorDoob_project_y
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) (t : ℝ≥0) :
    IsMarkovKernel (Qh rate h t) ∧ IsMarkovKernel (KYh rate h t) ∧
      Π ∘ₖ Qh rate h t = KYh rate h t ∘ₖ Π := by
  let _ := actualGreaterYOneRegularLeftInteriorPairKernel_isFinite (n := n)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t
  let _ := actualGreaterYOneRegularLeftInteriorLowerKernel_isFinite (n := n+1)
    Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN t
  exact projected_hTransform measurable_liveYProjection (Q t) (KY t)
    (actualGreaterYOneRegularLeftInteriorPairKernel_project_y X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
      hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t)
    hh hPos (fellerDoobEigenvalue_pos_finite rate t) (hEigen t)

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
/-- The positive and finite literal full-fibre normalizer and the lower
all-time eigenrelation yield all three source Doob semigroups and the
normalized intertwining. -/
theorem actualGreaterYOneRegularLeftInteriorDoobSemigroups
    (Lb : ℝ≥0) (hLb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) :
    (Qh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Qh rate h t)) ∧
      ∀ s t, Qh rate h (s+t) = Qh rate h t ∘ₖ Qh rate h s) ∧
    (KYh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KYh rate h t)) ∧
      ∀ s t, KYh rate h (s+t) = KYh rate h t ∘ₖ KYh rate h s) ∧
    (KXh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KXh rate h t)) ∧
      ∀ s t, KXh rate h (s+t) = KXh rate h t ∘ₖ KXh rate h s) ∧
    IsMarkovKernel (Λ h) ∧
    ∀ t, Λ h ∘ₖ KXh rate h t = Qh rate h t ∘ₖ Λ h := by
  let _ (t : ℝ≥0) := actualGreaterYOneRegularLeftInteriorPairKernel_isFinite (n := n)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t
  let _ (t : ℝ≥0) := actualGreaterYOneRegularLeftInteriorLowerKernel_isFinite (n := n+1)
    Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN t
  let _ (t : ℝ≥0) := actualFellerKMKernel_isFinite (n := n+1) X R hNull hc hk t
  let _ : IsSFiniteKernel Γ := physicalWeightedFibreKernel_isSFinite R.isOpen hWeak
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  have hWeighted : ∀ t, Γ ∘ₖ KX t = Q t ∘ₖ Γ :=
    actualGreaterYOneRegularLeftInteriorWeightedLink_intertwining X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
      hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN
  have hPairAdd := actualGreaterYOneRegularLeftInteriorPairKernel_add (n := n) X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
    hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN Lb hLb
  have hProj := actualGreaterYOneRegularLeftInteriorPairKernel_project_y (n := n) X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
    hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN
  let hJ : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hJm : Measurable hJ := hh.comp measurable_liveYProjection
  have hJpos (z : Pair) : 0 < hJ z ∧ hJ z < ∞ := hPos (liveYProjection z)
  have hJe (t : ℝ≥0) (z : Pair) : ∫⁻ z', hJ z' ∂Q t z = η rate t * hJ z :=
    eigen_comp_projection measurable_liveYProjection (Q t) (KY t) (hProj t) hh (hEigen t) z
  have hXm : Measurable (H h) := measurable_kernelNormalizer Γ hJm
  have hXe := actualGreaterYOneRegularLeftNormalizer_eigen X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
    hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN rate h hh hEigen
  refine ⟨?_,?_,?_,isMarkovKernel_normalizedLink Γ hJm hNormalizer,?_⟩
  · exact hTransform_semigroup Q (η rate) hJm hJpos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (actualGreaterYOneRegularLeftInteriorPairKernel_zero (n := n) X Y G R R' D' hNull hc hk
        L hb hρ hNoise u v) hPairAdd hJe
  · exact hTransform_semigroup KY (η rate) hh hPos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (actualGreaterYOneRegularLeftInteriorLowerKernel_zero Y G R R' D' hNull hc hk
        L hb hρ hNoise u v)
      (actualGreaterYOneRegularLeftInteriorLowerKernel_add Y G R R' D' hd hNull hc hk L hb hρ hNoise
        q₀ u v huv hN) hEigen
  · exact hTransform_semigroup KX (η rate) hXm hNormalizer
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (actualFellerKMKernel_zero X R hNull hc hk) (actualFellerKMKernel_add X R hNull hc hk) hXe
  · intro t
    exact normalizedLink_hTransform_intertwining (KX t) (Q t) Γ hJm hJpos hNormalizer (η rate t) (hWeighted t)

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
/-- The normalized lower fibre intertwines the actual upper and lower
Doob kernels on their original interior observation spaces. -/
theorem actualGreaterYOneRegularLeftNormalizedY_intertwining
    (Lb : ℝ≥0) (hLb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) (t : ℝ≥0) :
    (Π ∘ₖ Λ h) ∘ₖ KXh rate h t = KYh rate h t ∘ₖ (Π ∘ₖ Λ h) := by
  have hLink := (actualGreaterYOneRegularLeftInteriorDoobSemigroups X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
    hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN Lb hLb rate h hh hPos hNormalizer hEigen).2.2.2.2 t
  have hProj := (actualGreaterYOneRegularLeftInteriorDoob_project_y X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd
    hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN rate h hh hPos hEigen t).2.2
  calc
    _ = Π ∘ₖ (Λ h ∘ₖ KXh rate h t) := Kernel.comp_assoc _ _ _
    _ = (Π ∘ₖ Qh rate h t) ∘ₖ Λ h := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
