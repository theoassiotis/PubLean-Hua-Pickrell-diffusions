module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftDoobReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightContinuousCoupling
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageCanonicalReflection
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularCanonicalSupport

/-! The original-coefficient continuous normalized coupling at the absorbing left wall. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option quotPrecheck false

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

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


local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+2))
local notation "Path" => C(ℝ≥0,V)
local notation "Phys" => greaterYOneRegularRightPairState (n+1) I wall
local notation "w" => InterlacingWallIndices.greaterY (n+1)
local notation "T" => greaterYReverseReflectedPath (n+1)

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
/-- The full normalized fibre initializes the continuous greater-Y
coupling at a regular absorbing left endpoint. The original Brownian
drivers, two moving pushes, and posterior on the full upper history
are carried by the same canonical law. -/
theorem actualGreaterYOneRegularLeftContinuousCoupling
    (Lb : ℝ≥0) (hLb : LipschitzOnWith Lb b I)
    (x : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν a b I w true wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x (Λ h) (Qh rate h) (KXh rate h) (KYh rate h) := by
  let hr := h ∘ (iY).symm
  have hhr : Measurable hr := hh.comp (iY).symm.measurable
  have hpr (y : interiorStrictChamber Iᵣ (n+2)) := hPos ((iY).symm y)
  have hHr (z : interiorStrictChamber Iᵣ (n+1)) : 0 < Hᵣ hr z ∧ Hᵣ hr z < ∞ := by
    have hz := hNormalizer ((iX).symm z)
    rw [actualGreaterYNormalizer_eq_transport R hc h hh,Function.comp_apply,(iX).apply_symm_apply] at hz
    exact hz
  have hEr := actualGreaterYOneRegularLeftInteriorLowerEigen_reflectSpace (n := n)
    Y G Yᵣ Gᵣ R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN rate h hh hEigen
  let Idx := Fin (n+1) ⊕ Fin (n+2)
  let Pp := constructedBrownianDriverMeasure Idx
  let Bp := constructedBrownianDriver Idx
  let : IsProbabilityMeasure Pp := constructedBrownianDriverMeasure_probability Idx
  obtain ⟨hBp,hBaP,_,_,_,_⟩ := constructedBrownianDrivers_contract Idx
  have hBm (i : Idx) (t : ℝ≥0) := ((hBaP i t).mono ((constructedBrownianDriverFiltration Idx).le t)).measurable
  have hBi := constructedBrownianDrivers_iIndepFun_paths Idx
  have hLbr := lipschitzOnWith_reflectSpace hLb
  have hdᵣ := dualDrift_eqOn_reflectSpace R hd
  have hBasis := exists_greaterYOneRegularRightNormalizedProductBasis (n := n)
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣlaw Dᵣ' hdᵣ
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣlaw uᵣ vᵣ huvᵣ hNᵣlaw
    Pp Bp hBp hBm hBi Lb hLbr (iX x) hr hhr (hHr (iX x))
  obtain ⟨ν,hν,zᵣ,_,_,_,_,hPhysical,hCanon,hReverse⟩ :=
    actualGreaterYOneRegularRightContinuousCoupling_and_reflection_of_reference (n := n)
      Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣlaw Dᵣ' hdᵣ
      hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣlaw uᵣ vᵣ huvᵣ hNᵣlaw
      Pp Bp hBp hBm hBi Lb hLbr (iX x) rate hr hhr hpr hHr hEr hBasis
  let _ : IsProbabilityMeasure ν := hν
  let νL := ν.map T
  let hνL : IsProbabilityMeasure νL := (Measure.isProbabilityMeasure_map_iff (T).measurable.aemeasurable).2 hν
  let _ : IsProbabilityMeasure νL := hνL
  obtain ⟨hSDER,hVInd,hDInd,hYInd⟩ := hReverse
  have hSDERL : HasCanonicalOneWallReflectedSDER νL a b I w true wall := by
    have hI : (fun r : ℝ => -r) ⁻¹' Iᵣ = I := by ext r; simp
    have ha : (fun r : ℝ => a (-(-r))) = a := funext fun r => by rw [neg_neg]
    have hb' : (fun r : ℝ => -(-b (-(-r)))) = b := funext fun r => by rw [neg_neg,neg_neg]
    simpa only [ha,hb',hI,neg_neg] using hSDER
  obtain ⟨_,_,_,hΛMarkov,hInter⟩ := actualGreaterYOneRegularRightInteriorDoobSemigroups (n := n)
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣlaw Dᵣ' hdᵣ
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣlaw uᵣ vᵣ huvᵣ hNᵣlaw Lb hLbr rate hr hhr hpr hHr hEr
  let _ : IsMarkovKernel (Λᵣ hr) := hΛMarkov
  have hProj (t : ℝ≥0) := (actualGreaterYOneRegularRightInteriorDoob_project_y (n := n)
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣlaw Dᵣ' hdᵣ
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣlaw uᵣ vᵣ huvᵣ hNᵣlaw rate hr hhr hpr hEr t).2.2
  have hSupport (z : interiorStrictChamber Iᵣ (n+1)) :
      ∀ᵐ p ∂Λᵣ hr z, physicalUpperProjection (iX x) p = z := by
    filter_upwards [actualGreaterYOneRegularRightNormalizedLink_initial_upper (n := n) (k := k)
      R.reflectSpace hcᵣ hr hhr z (hHr z)] with p hp
    exact Subtype.ext ((physicalUpperProjection_eq_of_mem (iX x) p (hp ▸ z.property)).trans hp)
  have hCanonL := HasCanonicalGreaterYInteriorCouplingLaws.reflectSpace (I := I) (n := n+1) R.isOpen
    ν zᵣ (iX x) (Λᵣ hr) (Qhᵣ rate hr) (KXhᵣ rate hr) (KYhᵣ rate hr) hCanon
    (hCanon.ae_raw_pair_mem (wall := -wall) (hPhysical.mono (fun _ hf t => (hf t).1))) hSupport hInter hProj
  have hTransport (t : ℝ≥0) := actualGreaterYOneRegularLeftInteriorDoobKernels_eq_transport (n := n)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN rate h hh t
  have hΛ := actualGreaterYNormalizedLink_eq_transport (n := n) (k := k) R hc h hh
  have hQ : Qh rate h = (fun t => transportKernelBetween iP iP (Qhᵣ rate hr t)) :=
    funext fun t => (hTransport t).1
  have hY : KYh rate h = (fun t => transportKernelBetween iY iY (KYhᵣ rate hr t)) :=
    funext fun t => (hTransport t).2.1
  have hX : KXh rate h = (fun t => transportKernelBetween iX iX (KXhᵣ rate hr t)) :=
    funext fun t => (hTransport t).2.2
  refine ⟨νL,hνL,(iP).symm zᵣ,hSDERL,hVInd,hDInd,hYInd,
    ae_greaterYReverseReflectedPath_support hPhysical,?_⟩
  rw [hΛ,hQ,hX,hY]
  simpa only [hr,MeasurableEquiv.symm_apply_apply] using hCanonL

end InterlacingDiffusions.Stochastic.ScalarStartLaw
