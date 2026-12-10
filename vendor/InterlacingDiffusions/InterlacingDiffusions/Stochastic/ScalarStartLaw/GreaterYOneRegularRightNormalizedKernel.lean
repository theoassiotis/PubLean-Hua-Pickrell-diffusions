module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYNormalizedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightInteriorWeightedLink
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightSourceLaw

/-! The three Doob semigroups and normalized link on the interior
observation carriers of the actual one-wall greater-Y problem. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val) (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Pair" => GreaterYInitialLive I (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing (n+1)
local notation "Γ" => physicalWeightedFibreKernel R.isOpen hw (actualPhysicalDualSpeed I a b c k)
local notation "Π" => liveYProjectionKernel weak I I
local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "Λ" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "Qi" => actualGreaterYOneRegularRightInteriorPairKernel (n := n+1)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "KY" => actualGreaterYOneRegularRightInteriorLowerKernel (n := n+1)
  Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "KX" => actualFellerKMKernel (n := n+1) X R hNull hc hk
local notation "η" => fellerDoobEigenvalue

include D hd q₀ huv hEnd in
/-- The joint Doob operator weights just the lower coordinate of the
actual source pair, at every deterministic observation time. -/
def actualGreaterYOneRegularRightInteriorJointDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Pair Pair :=
  let _ := actualGreaterYOneRegularRightInteriorPairKernel_isFinite (n := n+1)
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  hTransform (Qi t) (η rate t) (h ∘ liveYProjection)

include hd q₀ huv hEnd in
/-- The lower Doob operator uses the actual right-reflected dual killed
at lower collisions, with its interior deterministic observations. -/
def actualGreaterYOneRegularRightInteriorLowerDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Lower Lower :=
  let _ := actualGreaterYOneRegularRightInteriorLowerKernel_isFinite (n := n+1)
    Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  hTransform (KY t) (η rate t) h

local notation "Qh" => actualGreaterYOneRegularRightInteriorJointDoob (n := n)
  X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
local notation "KYh" => actualGreaterYOneRegularRightInteriorLowerDoob (n := n)
  Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
local notation "KXh" => fun rate h t => actualFellerKMDoobKernel X R hNull hc hk t (η rate t) (H h)

include D hd q₀ huv hEnd in
/-- The original interior pair composes in time. The proof internally
constructs the common independent Brownian basis for its physical law. -/
theorem actualGreaterYOneRegularRightInteriorPairKernel_add
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) (s t : ℝ≥0) : Qi (s+t) = Qi t ∘ₖ Qi s := by
  let ι := Fin (n+1) ⊕ Fin (n+2)
  let P' := constructedBrownianDriverMeasure ι
  let B' := constructedBrownianDriver ι
  let ℱ' := constructedBrownianDriverFiltration ι
  let : IsProbabilityMeasure P' := constructedBrownianDriverMeasure_probability ι
  obtain ⟨hB',hBa',hind',hCross,hJoint,hNull'⟩ := constructedBrownianDrivers_contract ι
  have hPaths := constructedBrownianDrivers_iIndepFun_paths ι
  have hInd (i : Fin (n+1)) (j : Fin (n+2)) :
      IndepFun (fun ω t => B' (.inl i) t ω) (fun ω t => B' (.inr j) t ω) P' :=
    hPaths.indepFun (show (Sum.inl i : ι) ≠ Sum.inr j from Sum.inl_ne_inr)
  have hAmbient := actualGreaterYOneRegularRightAmbientBlockKernel_add X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd B' hB' ℱ' hBa' hind' hNull'
    (fun _ hz => W.strict_side_of_mem R.ordConnected D.endpoint_outside hz)
    hCross hJoint hInd (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W)) Lb hb
  exact actualGreaterYOneRegularRightInteriorPairKernel_add_of_physical X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
    (actualGreaterYOneRegularRightPairKernel_add_of_ambient X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd hAmbient) s t

include D hd q₀ huv hEnd in
/-- The actual full-fibre integral is an eigenfunction of the killed
primal Karlin–McGregor kernel, with the original lower eigenvalue. -/
theorem actualGreaterYOneRegularRightNormalizer_eigen
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) (t : ℝ≥0) (x : Upper) :
    ∫⁻ x', H h x' ∂KX t x = η rate t * H h x :=
  kernelNormalizer_eigen_of_intertwining (KX t) (Qi t) Γ
    (hh.comp measurable_liveYProjection) (η rate t)
    (eigen_comp_projection measurable_liveYProjection (Qi t) (KY t)
      (actualGreaterYOneRegularRightInteriorPairKernel_project_y X Y G R R' D D' hd
        hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t) hh (hEigen t))
    (actualGreaterYOneRegularRightInteriorWeightedLink_intertwining X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t) x

include D hd q₀ huv hEnd in
/-- The normalized joint transition projects onto the original lower
Doob law, using the all-time killed lower eigenrelation. -/
theorem actualGreaterYOneRegularRightInteriorDoob_project_y
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) (t : ℝ≥0) :
    IsMarkovKernel (Qh rate h t) ∧ IsMarkovKernel (KYh rate h t) ∧
      Π ∘ₖ Qh rate h t = KYh rate h t ∘ₖ Π := by
  let _ := actualGreaterYOneRegularRightInteriorPairKernel_isFinite (n := n+1)
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  let _ := actualGreaterYOneRegularRightInteriorLowerKernel_isFinite (n := n+1)
    Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  exact projected_hTransform measurable_liveYProjection (Qi t) (KY t)
    (actualGreaterYOneRegularRightInteriorPairKernel_project_y X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t)
    hh hPos (fellerDoobEigenvalue_pos_finite rate t) (hEigen t)

include D hd q₀ huv hEnd in
/-- The positive and finite literal full-fibre normalizer and the lower
all-time eigenrelation yield all three source Doob semigroups and the
normalized intertwining. -/
theorem actualGreaterYOneRegularRightInteriorDoobSemigroups
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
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
  let _ (t : ℝ≥0) := actualGreaterYOneRegularRightInteriorPairKernel_isFinite (n := n+1)
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  let _ (t : ℝ≥0) := actualGreaterYOneRegularRightInteriorLowerKernel_isFinite (n := n+1)
    Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  let _ (t : ℝ≥0) := actualFellerKMKernel_isFinite (n := n+1) X R hNull hc hk t
  let _ : IsSFiniteKernel Γ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  have hWeighted : ∀ t, Γ ∘ₖ KX t = Qi t ∘ₖ Γ :=
    actualGreaterYOneRegularRightInteriorWeightedLink_intertwining X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
  have hPairAdd := actualGreaterYOneRegularRightInteriorPairKernel_add (n := n) X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd Lb hb
  have hProj := actualGreaterYOneRegularRightInteriorPairKernel_project_y (n := n+1) X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
  let hJ : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hJm : Measurable hJ := hh.comp measurable_liveYProjection
  have hJpos (z : Pair) : 0 < hJ z ∧ hJ z < ∞ := hPos (liveYProjection z)
  have hJe (t : ℝ≥0) (z : Pair) : ∫⁻ z', hJ z' ∂Qi t z = η rate t * hJ z :=
    eigen_comp_projection measurable_liveYProjection (Qi t) (KY t) (hProj t) hh (hEigen t) z
  have hXm : Measurable (H h) := measurable_kernelNormalizer Γ hJm
  have hXe := actualGreaterYOneRegularRightNormalizer_eigen X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd rate h hh hEigen
  refine ⟨?_,?_,?_,isMarkovKernel_normalizedLink Γ hJm hNormalizer,?_⟩
  · exact hTransform_semigroup Qi (η rate) hJm hJpos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (actualGreaterYOneRegularRightInteriorPairKernel_zero X Y G R R' D' hNull hc hk
        L hbd hρ hNoise u v) hPairAdd hJe
  · exact hTransform_semigroup KY (η rate) hh hPos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (actualGreaterYOneRegularRightInteriorLowerKernel_zero Y G R R' D' hNull hc hk
        L hbd hρ hNoise u v)
      (actualGreaterYOneRegularRightInteriorLowerKernel_add Y G R R' D' hd hNull hc hk L hbd hρ hNoise
        q₀ u v huv hEnd) hEigen
  · exact hTransform_semigroup KX (η rate) hXm hNormalizer
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (actualFellerKMKernel_zero X R hNull hc hk) (actualFellerKMKernel_add X R hNull hc hk) hXe
  · intro t
    exact normalizedLink_hTransform_intertwining (KX t) (Qi t) Γ hJm hJpos hNormalizer (η rate t) (hWeighted t)

include D hd q₀ huv hEnd in
/-- The normalized lower fibre intertwines the actual upper and lower
Doob kernels on their original interior observation spaces. -/
theorem actualGreaterYOneRegularRightNormalizedY_intertwining
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) (t : ℝ≥0) :
    (Π ∘ₖ Λ h) ∘ₖ KXh rate h t = KYh rate h t ∘ₖ (Π ∘ₖ Λ h) := by
  have hLink := (actualGreaterYOneRegularRightInteriorDoobSemigroups X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd Lb hb rate h hh hPos hNormalizer hEigen).2.2.2.2 t
  have hProj := (actualGreaterYOneRegularRightInteriorDoob_project_y X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd rate h hh hPos hEigen t).2.2
  calc
    _ = Π ∘ₖ (Λ h ∘ₖ KXh rate h t) := Kernel.comp_assoc _ _ _
    _ = (Π ∘ₖ Qh rate h t) ∘ₖ Λ h := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
