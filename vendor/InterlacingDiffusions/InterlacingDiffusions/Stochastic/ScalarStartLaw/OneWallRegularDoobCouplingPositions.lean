module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobCouplingReadout

/-! Joint, upper and lower position laws of the regular-wall coupling, with
the actual block and Karlin–McGregor Doob transitions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : A | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

local notation "XA" => (Fin (n+2) → ℝ)
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Ph" => X₀.actualOneWallUnequalUpperDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "eff" => fellerDoobEigenvalue

/-- The upper observation is kept in the ambient vector space, so a
continuous path is allowed to attain the reflecting wall. -/
theorem stronglyMeasurable_regularUpperPosition (t : ℝ≥0) :
    StronglyMeasurable (fun f : C(ℝ≥0,A) => (f t).1) :=
  (measurable_fst.comp (ContinuousMap.measurable_eval t)).stronglyMeasurable

include hSigma huv q₀ in
/-- The position-law part of the regular-wall unequal-size coupling.
The literal upper natural filtration has the displayed upper Doob
transition and the actual normalized lower-fibre posterior. The
original physical trajectories satisfy weak interlacing, strictly
ordered upper ranks, and the half-closed endpoint condition at every time. -/
theorem exists_actualOneWallUnequalDoobCouplingPositions
    (z₀ : Live) (x : Xi) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞) :
    ∃ (ν : Measure C(ℝ≥0,A)) (hν : IsProbabilityMeasure ν),
      letI := hν
      let Z (t : ℝ≥0) (f : C(ℝ≥0,A)) := observationIn z₀ id (f t)
      let X (t : ℝ≥0) (f : C(ℝ≥0,A)) := (f t).1
      let Yobs (t : ℝ≥0) (f : C(ℝ≥0,A)) := liveYProjection (Z t f)
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, f t ∈ Live ∧ (Yobs t f).val = (f t).2 ∧ StrictMono (X t f)) ∧
      (∀ t : ℝ≥0, ∀ᵐ f ∂ν, X t f ∈ (Xi : Set XA)) ∧
      ν.map (X 0) = Measure.dirac x.val ∧
      ν.map (Yobs 0) = (Λ h x).map (liveYProjection : Live → Y) ∧
      (∃ (M : MarkovTransitionFamily Live),
        (∀ s t, M.kernel s t = Qh (t-s) (eff rate (t-s)) h) ∧
        HasMarkovFiniteDimensionalLaws ν Z (Λ h x) M) ∧
      (∃ (P : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, P.kernel s t = Pd (t-s) (eff rate (t-s)) h) ∧
        HasNaturalMarkovProperty ν Yobs hY P) ∧
      (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
        ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (X t ω)) | Filtration.natural X stronglyMeasurable_regularUpperPosition s] =ᵐ[ν]
          fun ω => ∫ a, f a.val ∂Ph (t-s) rate h (observationIn x id (X s ω))) ∧
      (∀ (t : ℝ≥0) (f : Y → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (Yobs t ω)) | Filtration.natural X stronglyMeasurable_regularUpperPosition t] =ᵐ[ν]
          fun ω => ∫ y, f y ∂(Λ h (observationIn x id (X t ω))).map (liveYProjection : Live → Y)) := by
  let μ : Measure Live := Λ h x
  let _ : IsMarkovKernel (Λ h) := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hH
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Λ h x))
  obtain ⟨ν,M,hν,hMK,hPhysical,hFDD⟩ :=
    exists_actualOneWallUnequalDoobPositionMixture X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma z₀ h hh hPosFin (eff rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate) hEigen μ
  let _ : IsProbabilityMeasure ν := hν
  let raw (t : ℝ≥0) (f : C(ℝ≥0,A)) := f t
  let Z (t : ℝ≥0) (f : C(ℝ≥0,A)) := observationIn z₀ id (f t)
  have hS : MeasurableSet (Live : Set A) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall) weak
      R.isOpen (isClosed_unequalInterlacing (n+1))
  have hZ (t : ℝ≥0) : StronglyMeasurable (Z t) :=
    ((measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hPair (t : ℝ≥0) : (fun f => (Z t f).val) =ᵐ[ν] raw t :=
    hPhysical.mono fun f hf => observationIn_coe_of_mem z₀ id (f t) (hf t)
  have hCont : ∀ᵐ f ∂ν, Continuous (fun t => (raw t f).1) :=
    ae_of_all _ fun f => continuous_fst.comp f.continuous
  obtain ⟨hFull,_,hXi,hXInit,hYInit,hY,hX,hPosterior⟩ :=
    actualOneWallUnequalDoobCoupling_readout X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma ν x rate h hh hPosFin hEigen hH raw ContinuousMap.measurable_eval Z hZ
      M hMK hFDD hPhysical hPair hCont
  refine ⟨ν,hν,?_,hXi,hXInit,hYInit,⟨M,hMK,hFDD⟩,hY,hX,hPosterior⟩
  filter_upwards [hFull] with f hf t
  exact ⟨(hf t).1,congrArg Prod.snd (observationIn_coe_of_mem z₀ id (f t) (hf t).1),(hf t).2⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
