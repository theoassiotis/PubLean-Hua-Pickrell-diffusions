module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularPairSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularWeightedLink
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Kernel.ProjectedDoob

/-! The three literal Doob transforms on the finite double-regular
carriers. The positive finite upper normalizer is an explicit input. -/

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

local notation "Pair" => twoRegularGreaterYBlockLiveSet l u n
local notation "Lower" => interiorStrictChamber J (n+1)
local notation "Upper" => interiorStrictChamber I n
local notation "Q" => F.actualGreaterYTwoRegularPairSemigroup (n := n) hlu hNull L hb R G hc hk
local notation "KY" => F.actualTwoRegularUpperKernel (m := n+1) hlu hNull L hb R
local notation "KX" => actualFellerKMKernel (n := n) G (dualInteriorRegular (E := E)) hNull hc hk
local notation "Λ" => actualReverseAbsorbedWeightedFibre (n := n) E
local notation "Π" => liveYProjectionKernel
  {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} J J
local notation "η" => fellerDoobEigenvalue

/-- The joint transform weights only the lower coordinate. -/
def actualGreaterYTwoRegularJointDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Pair Pair :=
  let _ := F.actualGreaterYTwoRegularPairSemigroup_isSFinite hlu hNull L hb R G hc hk (n := n) t
  hTransform (Q t) (η rate t) (h ∘ liveYProjection)

/-- The transform of the actual collision-killed reflected lower row. -/
def actualGreaterYTwoRegularLowerDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Lower Lower :=
  let _ := F.actualTwoRegularUpperKernel_isFinite (n := n) hlu hNull L hb R t
  hTransform (KY t) (η rate t) h

/-- The upper transform uses the literal fibre integral as its weight. -/
def actualGreaterYTwoRegularUpperDoob (rate : ℝ) (h : Lower → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Upper Upper :=
  let _ := actualFellerKMKernel_isFinite (n := n) G (dualInteriorRegular (E := E)) hNull hc hk t
  hTransform (KX t) (η rate t) (actualReverseAbsorbedNormalizer E h)

local notation "Qh" => F.actualGreaterYTwoRegularJointDoob (n := n) hlu hNull L hb R G hc hk
local notation "KYh" => F.actualGreaterYTwoRegularLowerDoob (n := n) hlu hNull L hb R
local notation "KXh" => actualGreaterYTwoRegularUpperDoob (E := E) (n := n) hNull G hc hk
local notation "Λh" => actualReverseAbsorbedNormalizedLink (n := n) E

/-- The checked projection and weighted fibre identity transfer the
all-time lower eigenrelation to the joint and upper carriers. This
version can be read directly with the literal kernel identities. -/
theorem actualGreaterYTwoRegular_doobSemigroups_of_identities
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < actualReverseAbsorbedNormalizer E h x ∧
      actualReverseAbsorbedNormalizer E h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y)
    (hComp : ∀ s t, Q (s+t) = Q t ∘ₖ Q s)
    (hProj : ∀ t, Π ∘ₖ Q t = KY t ∘ₖ Π)
    (hWeighted : ∀ t, Λ ∘ₖ KX t = Q t ∘ₖ Λ) :
    (Qh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Qh rate h t)) ∧
      ∀ s t, Qh rate h (s+t) = Qh rate h t ∘ₖ Qh rate h s) ∧
    (KYh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KYh rate h t)) ∧
      ∀ s t, KYh rate h (s+t) = KYh rate h t ∘ₖ KYh rate h s) ∧
    (KXh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KXh rate h t)) ∧
      ∀ s t, KXh rate h (s+t) = KXh rate h t ∘ₖ KXh rate h s) ∧
    IsMarkovKernel (Λh h) ∧
    ∀ t, Λh h ∘ₖ KXh rate h t = Qh rate h t ∘ₖ Λh h := by
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) :=
    F.actualGreaterYTwoRegularPairSemigroup_isSFinite hlu hNull L hb R G hc hk t
  let _ (t : ℝ≥0) : IsFiniteKernel (KY t) :=
    F.actualTwoRegularUpperKernel_isFinite hlu hNull L hb R t
  let _ (t : ℝ≥0) : IsFiniteKernel (KX t) :=
    actualFellerKMKernel_isFinite G (dualInteriorRegular (E := E)) hNull hc hk t
  let _ : IsSFiniteKernel Λ := actualReverseAbsorbedWeightedFibre_isSFinite E
  let hJ : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hJm : Measurable hJ := hh.comp measurable_liveYProjection
  have hJpos : ∀ p, 0 < hJ p ∧ hJ p < ∞ := fun p => hPos (liveYProjection p)
  have hJe (t : ℝ≥0) (p : Pair) : ∫⁻ q, hJ q ∂Q t p = η rate t * hJ p :=
    eigen_comp_projection measurable_liveYProjection (Q t) (KY t) (hProj t) hh (hEigen t) p
  have hXm : Measurable (actualReverseAbsorbedNormalizer E h) :=
    measurable_kernelNormalizer Λ hJm
  have hXe (t : ℝ≥0) (x : Upper) :
      ∫⁻ y, actualReverseAbsorbedNormalizer E h y ∂KX t x =
        η rate t * actualReverseAbsorbedNormalizer E h x :=
    kernelNormalizer_eigen_of_intertwining (KX t) (Q t) Λ hJm (η rate t) (hJe t) (hWeighted t) x
  refine ⟨?_,?_,?_,actualReverseAbsorbedNormalizedLink_isMarkov E h hh hNormalizer,?_⟩
  · exact hTransform_semigroup Q (η rate) hJm hJpos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (F.actualGreaterYTwoRegularPairSemigroup_zero hlu hNull L hb R G hc hk) hComp hJe
  · exact hTransform_semigroup KY (η rate) hh hPos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (F.actualTwoRegularUpperKernel_zero hlu hNull L hb R)
      (F.actualTwoRegularUpperKernel_add hlu hNull L hb R) hEigen
  · exact hTransform_semigroup KX (η rate) hXm hNormalizer
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate)
      (actualFellerKMKernel_zero G (dualInteriorRegular (E := E)) hNull hc hk)
      (actualFellerKMKernel_add G (dualInteriorRegular (E := E)) hNull hc hk) hXe
  · intro t
    exact normalizedLink_hTransform_intertwining (KX t) (Q t) Λ hJm hJpos hNormalizer (η rate t) (hWeighted t)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
