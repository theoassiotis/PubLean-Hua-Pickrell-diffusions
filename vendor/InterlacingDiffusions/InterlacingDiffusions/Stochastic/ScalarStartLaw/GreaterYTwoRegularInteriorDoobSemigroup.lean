module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorWeightedLink
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Kernel.ProjectedDoob

/-! The actual three transforms and intertwining with the paper's
interior eigenfunction hypothesis. The stochastic physical paths still
use the two reflecting walls. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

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

variable {n : ℕ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "I" => Ioo l u
local notation "J" => Icc l u

local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak I I
local notation "Lower" => interiorStrictChamber I (n+1)
local notation "Upper" => interiorStrictChamber I n
local notation "Qc" => F.actualGreaterYTwoRegularPairSemigroup (n := n) hlu hNull L hb R G hc hk
local notation "Q" => F.actualGreaterYTwoRegularInteriorPairKernel (n := n) hlu hNull L hb R G hc hk
local notation "KYc" => F.actualTwoRegularUpperKernel (m := n+1) hlu hNull L hb R
local notation "KY" => F.actualGreaterYTwoRegularInteriorLowerKernel (n := n) hlu hNull L hb R
local notation "KX" => actualFellerKMKernel (n := n) G (dualInteriorRegular (E := E)) hNull hc hk
local notation "Λc" => actualReverseAbsorbedWeightedFibre (n := n) E
local notation "Λ" => actualGreaterYTwoRegularInteriorWeightedLink (n := n) E
local notation "Πc" => liveYProjectionKernel weak J J
local notation "Π" => liveYProjectionKernel weak I I
local notation "η" => fellerDoobEigenvalue

/-- The joint transform weights only the lower coordinate. -/
def actualGreaterYTwoRegularInteriorJointDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Pair Pair :=
  let _ := F.actualGreaterYTwoRegularInteriorPairKernel_isSFinite hlu hNull L hb R G hc hk (n := n) t
  hTransform (Q t) (η rate t) (h ∘ liveYProjection)

/-- The transform of the actual collision-killed reflected lower row. -/
def actualGreaterYTwoRegularInteriorLowerDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Lower Lower :=
  let _ := F.actualGreaterYTwoRegularInteriorLowerKernel_isFinite (n := n) hlu hNull L hb R t
  hTransform (KY t) (η rate t) h

/-- The upper transform uses the literal fibre integral as its weight. -/
def actualGreaterYTwoRegularInteriorUpperDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Upper Upper :=
  let _ := actualFellerKMKernel_isFinite (n := n) G (dualInteriorRegular (E := E)) hNull hc hk t
  hTransform (KX t) (η rate t) (actualGreaterYTwoRegularInteriorNormalizer E h)

local notation "Qh" => F.actualGreaterYTwoRegularInteriorJointDoob (n := n) hlu hNull L hb R G hc hk
local notation "KYh" => F.actualGreaterYTwoRegularInteriorLowerDoob (n := n) hlu hNull L hb R
local notation "KXh" => actualGreaterYTwoRegularInteriorUpperDoob (E := E) (n := n) hNull G hc hk
/-- The original normalized fibre on the interior observation carrier. -/
def actualGreaterYTwoRegularInteriorNormalizedLink (h : Lower → ℝ≥0∞) : Kernel Upper Pair :=
  let _ := actualGreaterYTwoRegularInteriorWeightedLink_isSFinite (n := n) E
  normalizedLink Λ (h ∘ liveYProjection)

local notation "Λh" => actualGreaterYTwoRegularInteriorNormalizedLink (E := E) (n := n)

/-- The checked projection and weighted fibre identity transfer the
all-time lower eigenrelation to the joint and upper carriers. This
version can be read directly with the literal kernel identities. -/
theorem actualGreaterYTwoRegularInterior_doobSemigroups_of_closed_identities
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < actualGreaterYTwoRegularInteriorNormalizer E h x ∧
      actualGreaterYTwoRegularInteriorNormalizer E h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y)
    (hComp : ∀ s t, Qc (s+t) = Qc t ∘ₖ Qc s)
    (hProj : ∀ t, Πc ∘ₖ Qc t = KYc t ∘ₖ Πc)
    (hWeighted : ∀ t, Λc ∘ₖ KX t = Qc t ∘ₖ Λc) :
    (Qh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Qh rate h t)) ∧
      ∀ s t, Qh rate h (s+t) = Qh rate h t ∘ₖ Qh rate h s) ∧
    (KYh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KYh rate h t)) ∧
      ∀ s t, KYh rate h (s+t) = KYh rate h t ∘ₖ KYh rate h s) ∧
    (KXh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KXh rate h t)) ∧
      ∀ s t, KXh rate h (s+t) = KXh rate h t ∘ₖ KXh rate h s) ∧
    IsMarkovKernel (Λh h) ∧
    ∀ t, Λh h ∘ₖ KXh rate h t = Qh rate h t ∘ₖ Λh h := by
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) :=
    F.actualGreaterYTwoRegularInteriorPairKernel_isSFinite hlu hNull L hb R G hc hk t
  let _ (t : ℝ≥0) : IsFiniteKernel (KY t) :=
    F.actualGreaterYTwoRegularInteriorLowerKernel_isFinite hlu hNull L hb R t
  let _ (t : ℝ≥0) : IsFiniteKernel (KX t) :=
    actualFellerKMKernel_isFinite G (dualInteriorRegular (E := E)) hNull hc hk t
  let _ : IsSFiniteKernel Λ := actualGreaterYTwoRegularInteriorWeightedLink_isSFinite E
  have hCompI := F.actualGreaterYTwoRegularInteriorPairKernel_add_of_closed hlu hNull L hb R G hc hk hComp
  have hProjI := F.actualGreaterYTwoRegularInterior_projection_of_closed hlu hNull L hb R G hc hk hProj
  have hWeightI (t : ℝ≥0) := actualGreaterYTwoRegularInteriorWeightedLink_intertwining_of_closed E F
    hlu hNull L hb R G hc hk t (hWeighted t)
  let hJ : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hJm : Measurable hJ := hh.comp measurable_liveYProjection
  have hJpos : ∀ p, 0 < hJ p ∧ hJ p < ∞ := fun p => hPos (liveYProjection p)
  have hJe (t : ℝ≥0) (p : Pair) : ∫⁻ q, hJ q ∂Q t p = η rate t * hJ p :=
    eigen_comp_projection measurable_liveYProjection (Q t) (KY t) (hProjI t) hh (hEigen t) p
  have hXm : Measurable (actualGreaterYTwoRegularInteriorNormalizer E h) :=
    measurable_kernelNormalizer Λ hJm
  have hXe (t : ℝ≥0) (x : Upper) :
      ∫⁻ y, actualGreaterYTwoRegularInteriorNormalizer E h y ∂KX t x =
        η rate t * actualGreaterYTwoRegularInteriorNormalizer E h x :=
    kernelNormalizer_eigen_of_intertwining (KX t) (Q t) Λ hJm (η rate t) (hJe t) (hWeightI t) x
  refine ⟨?_,?_,?_,isMarkovKernel_normalizedLink Λ hJm hNormalizer,?_⟩
  · exact hTransform_semigroup Q (η rate) hJm hJpos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (F.actualGreaterYTwoRegularInteriorPairKernel_zero hlu hNull L hb R G hc hk) hCompI hJe
  · exact hTransform_semigroup KY (η rate) hh hPos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (F.actualGreaterYTwoRegularInteriorLowerKernel_zero hlu hNull L hb R)
      (F.actualGreaterYTwoRegularInteriorLowerKernel_add hlu hNull L hb R) hEigen
  · exact hTransform_semigroup KX (η rate) hXm hNormalizer
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (actualFellerKMKernel_zero G (dualInteriorRegular (E := E)) hNull hc hk)
      (actualFellerKMKernel_add G (dualInteriorRegular (E := E)) hNull hc hk) hXe
  · intro t
    exact normalizedLink_hTransform_intertwining (KX t) (Q t) Λ hJm hJpos hNormalizer (η rate t) (hWeightI t)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
