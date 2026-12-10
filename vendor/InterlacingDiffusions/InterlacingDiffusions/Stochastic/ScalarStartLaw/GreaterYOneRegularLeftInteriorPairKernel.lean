module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftAmbientBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftTypedReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightNormalizedKernel

/-! The literal absorbing-left block on the typed interior pair. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option quotPrecheck false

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
local notation "PL" => GreaterYInitialLive I n
local notation "PR" => GreaterYInitialLive Iᵣ n
local notation "pairMap" => greaterYInteriorPairReflection I n
local notation "ambientMap" => greaterYReverseMeasurableEquiv n
local notation "K" => actualGreaterYOneRegularLeftAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hb hρ hNoise u v
local notation "Qᵣ" => actualGreaterYOneRegularRightInteriorPairKernel (n := n)
  Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ

/-- Join the physical interior pair coordinates in the determinant order. -/
def greaterYPackInterior {n : ℕ} {I : Set ℝ} (z : GreaterYInitialLive I n) :
    (Fin n ⊕ Fin (n+1)) → ℝ := Sum.elim z.val.1 z.val.2

theorem measurableEmbedding_greaterYPackInterior {n : ℕ} {I : Set ℝ} (hI : IsOpen I) :
    MeasurableEmbedding (greaterYPackInterior (I := I) (n := n)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (n+1) => ℝ)).symm.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe (interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
      hI.isLocallyClosed hI.isLocallyClosed))

theorem greaterYPackInterior_reflection {n : ℕ} {I : Set ℝ} (z : GreaterYInitialLive I n) :
    greaterYPackInterior (greaterYInteriorPairReflection I n z) =
      greaterYReverseMeasurableEquiv n (greaterYPackInterior z) := by
  funext i
  cases i <;> rfl

/-- Restrict the original absorbing-left determinant to the interior
observation carrier used in the weighted and normalized links. -/
def actualGreaterYOneRegularLeftInteriorPairKernel (t : ℝ≥0) : Kernel PL PL :=
  kernelOnEmbeddedCarrier (measurableEmbedding_greaterYPackInterior R.isOpen) (K t)

local notation "Q" => actualGreaterYOneRegularLeftInteriorPairKernel (n := n)
  X Y G R R' D' hNull hc hk L hb hρ hNoise u v

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftInteriorPairKernel_eq_transport (t : ℝ≥0) :
    Q t = transportKernelBetween pairMap pairMap (Qᵣ t) := by
  let Dᵣ := ScalarRegularEndpointLimits.reflectSpace R D
  let qᵣ := reflectedScalarStart q₀
  have hdᵣ := dualDrift_eqOn_reflectSpace R hd
  have hNᵣ : scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k qᵣ.val = ⊤ := by
    change scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (-q₀.val) = ⊤
    rwa [scalarFellerLowerN_reflectSpace]
  let hL := measurableEmbedding_greaterYPackInterior (n := n) R.isOpen
  let hR := measurableEmbedding_greaterYPackInterior (n := n) R.reflectSpace.isOpen
  have hRead : greaterYPackInterior (n := n) (I := I) ∘ (pairMap).symm =
      (ambientMap).symm ∘ greaterYPackInterior (n := n) (I := Iᵣ) := by
    funext z
    change greaterYPackInterior ((pairMap).symm z) = (ambientMap).symm (greaterYPackInterior z)
    apply (ambientMap).injective
    rw [← greaterYPackInterior_reflection ((pairMap).symm z),(pairMap).apply_symm_apply,
      (ambientMap).apply_symm_apply]
  have hAmbient := actualGreaterYOneRegularLeftAmbientBlockKernel_eq_transport (n := n)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t
  have hRight (z : PR) : Measure.map greaterYPackInterior (Qᵣ t z) =
      actualGreaterYOneRegularRightAmbientBlockKernel (n := n)
        Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ t
        (greaterYPackInterior z) := by
    let pack := greaterYOneRegularRightPackLive (n := n) (I := Iᵣ) (wall := -wall)
    let inc := greaterYOneRegularRightInteriorPairInclusion (n := n) (I := Iᵣ) (wall := -wall)
    change Measure.map (pack ∘ inc) (Qᵣ t z) = _
    rw [← Measure.map_map (measurableEmbedding_greaterYOneRegularRightPackLive R.reflectSpace.isOpen.measurableSet).measurable
      (measurableEmbedding_greaterYOneRegularRightInteriorPairInclusion R.reflectSpace.isOpen).measurable,
      map_actualGreaterYOneRegularRightInteriorPairKernel Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace
        Dᵣ Dᵣ' hdᵣ hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ hNᵣ,
      map_actualGreaterYOneRegularRightPairKernel Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace
        Dᵣ Dᵣ' hdᵣ hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ hNᵣ]
    rfl
  have hMap (z : PL) : Measure.map greaterYPackInterior
      (transportKernelBetween pairMap pairMap (Qᵣ t) z) = K t (greaterYPackInterior z) := by
    rw [transportKernelBetween_apply,Measure.map_map hL.measurable (pairMap).symm.measurable,hRead,
      ← Measure.map_map (ambientMap).symm.measurable hR.measurable,hRight,
      hAmbient,transportKernel_apply,greaterYPackInterior_reflection]
  ext1 z
  apply hL.map_injective
  have hs : ∀ᵐ w ∂K t (greaterYPackInterior z), w ∈ range (greaterYPackInterior (I := I) (n := n)) := by
    rw [← hMap z]
    exact (ae_map_iff hL.measurable.aemeasurable hL.measurableSet_range).mpr
      (ae_of_all _ (fun w => mem_range_self w))
  exact (map_kernelOnEmbeddedCarrier hL (K t) z hs).trans (hMap z).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
