module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularWeightedLink

/-! The literal weighted link and actual normalizer on the original
interior observation carriers. Only the path carrier includes the
physical reflecting walls. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u) {n : ℕ}
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "PairI" => interlacingLiveSet weak I I
local notation "Pair" => twoRegularGreaterYBlockLiveSet l u n
local notation "Upper" => interiorStrictChamber I n
local notation "LowerI" => interiorStrictChamber I (n+1)
local notation "W" => reverseAbsorbedPhysicalDualSpeed E
local notation "m" => scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1

/-- The literal speed-weighted initial link to the interior observation
pair. Both exterior lower intervals occur in its source fibre. -/
def actualGreaterYTwoRegularInteriorWeightedLink : Kernel Upper PairI :=
  physicalWeightedFibreKernel isOpen_Ioo (isClosed_greaterYInterlacing n) W

local notation "Λi" => actualGreaterYTwoRegularInteriorWeightedLink (n := n) E

theorem actualGreaterYTwoRegularInteriorWeightedLink_isSFinite : IsSFiniteKernel Λi :=
  physicalWeightedFibreKernel_isSFinite isOpen_Ioo (isClosed_greaterYInterlacing n)
    (reverseAbsorbedPhysicalDualSpeed_ne_top E)

local notation "inc" => greaterYTwoRegularInteriorPairInclusion (n := n) (l := l) (u := u)
local notation "hInc" => measurableEmbedding_greaterYTwoRegularInteriorPairInclusion (n := n) (l := l) (u := u)

/-- Lifting the literal interior link recovers the actual physical link. -/
theorem actualGreaterYTwoRegularWeightedLink_eq_inclusion :
    Kernel.deterministic inc (hInc).measurable ∘ₖ Λi = actualReverseAbsorbedWeightedFibre E := rfl

/-- The original fibre integral as the normalizer of the interior link. -/
def actualGreaterYTwoRegularInteriorNormalizer (h : LowerI → ℝ≥0∞) : Upper → ℝ≥0∞ :=
  kernelNormalizer Λi (h ∘ liveYProjection)

/-- The normalizer is the actual speed-weighted integral over the full
source fibre. The measurable ambient extension concerns null terminal
wall and collision sets. -/
theorem actualGreaterYTwoRegularInteriorNormalizer_eq_lintegral
    (h : LowerI → ℝ≥0∞) (hh : Measurable h) :
    ∃ hbar : (Fin (n+1) → ℝ) → ℝ≥0∞, Measurable hbar ∧
      (∀ y : LowerI, hbar y.val = h y) ∧
      ∀ x : Upper, actualGreaterYTwoRegularInteriorNormalizer E h x =
        ∫⁻ y in greaterYInitialFibre J x.val, ENNReal.ofReal (∏ i, m (y i))*hbar y := by
  let e : MeasurableEmbedding (Subtype.val : LowerI → (Fin (n+1) → ℝ)) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber isOpen_Ioo (n+1)).measurableSet
  obtain ⟨hbar,hbarM,hbarEq⟩ := e.exists_measurable_extend hh (fun _ => ⟨0⟩)
  refine ⟨hbar,hbarM,fun y => congrFun hbarEq y,?_⟩
  intro x
  have heq : (h ∘ (liveYProjection : PairI → LowerI)) = fun z => hbar z.val.2 :=
    funext fun z => (congrFun hbarEq (liveYProjection z)).symm
  unfold actualGreaterYTwoRegularInteriorNormalizer kernelNormalizer
  rw [heq]
  change (∫⁻ z : PairI, (hbar ∘ Prod.snd) z.val ∂Λi x) = _
  simp only [actualGreaterYTwoRegularInteriorWeightedLink]
  rw [← lintegral_map (hbarM.comp measurable_snd) measurable_subtype_coe,
    map_physicalWeightedFibreKernel isOpen_Ioo (isClosed_greaterYInterlacing n)
      (measurable_reverseAbsorbedPhysicalDualSpeed E) (reverseAbsorbedPhysicalDualSpeed_ne_top E),
    lintegral_map (hbarM.comp measurable_snd)
      (show Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → ((Fin n → ℝ) × (Fin (n+1) → ℝ))) from
        measurable_const.prodMk measurable_id)]
  simp only [Function.comp_def]
  have hW : Measurable (fun y : Fin (n+1) → ℝ => ∏ i, W (y i)) :=
    Finset.measurable_fun_prod _ fun i _ =>
      (measurable_reverseAbsorbedPhysicalDualSpeed E).comp (measurable_pi_apply i)
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hbarM,restrict_physicalLiveYFibre_greaterY_eq,
    restrict_greaterYInitialFibre_Ioo_eq_Icc]
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply,prod_reverseAbsorbedPhysicalDualSpeed]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

local notation "Dinc" => Kernel.deterministic inc (hInc).measurable
local notation "Λc" => actualReverseAbsorbedWeightedFibre (n := n) E
local notation "X" => actualFellerKMKernel (n := n) G (dualInteriorRegular (E := E)) hNull hc hk
local notation "Qc" => F.actualGreaterYTwoRegularPairSemigroup (n := n) hlu hNull L hb R G hc hk
local notation "Qi" => F.actualGreaterYTwoRegularInteriorPairKernel (n := n) hlu hNull L hb R G hc hk

/-- The physical weighted identity transfers to the actual restricted
observation kernel by the measurable inclusion of interior pairs. -/
theorem actualGreaterYTwoRegularInteriorWeightedLink_intertwining_of_closed
    (t : ℝ≥0) (hClosed : Λc ∘ₖ X t = Qc t ∘ₖ Λc) :
    Λi ∘ₖ X t = Qi t ∘ₖ Λi := by
  let D₀ : Kernel PairI Pair := Dinc
  let Li : Kernel Upper PairI := Λi
  let Lc : Kernel Upper Pair := Λc
  let Pi : Kernel PairI PairI := Qi t
  let Pc : Kernel Pair Pair := Qc t
  let U : Kernel Upper Upper := X t
  have hQ : D₀ ∘ₖ Pi = Pc ∘ₖ D₀ :=
    F.deterministic_comp_actualGreaterYTwoRegularInteriorPairKernel hlu hNull L hb R G hc hk (n := n) t
  have hL : D₀ ∘ₖ Li = Lc := actualGreaterYTwoRegularWeightedLink_eq_inclusion (n := n) E
  have hC : Lc ∘ₖ U = Pc ∘ₖ Lc := hClosed
  have he : D₀ ∘ₖ (Li ∘ₖ U) = D₀ ∘ₖ (Pi ∘ₖ Li) := by
    simp only [← Kernel.comp_assoc, hC, hQ, Kernel.comp_assoc Pc D₀, hL]
  ext1 x
  apply (hInc).map_injective
  have heX := congrArg (fun K : Kernel Upper Pair => K x) he
  simpa only [D₀,Kernel.deterministic_comp_eq_map,Kernel.map_apply _ (hInc).measurable] using heX

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
