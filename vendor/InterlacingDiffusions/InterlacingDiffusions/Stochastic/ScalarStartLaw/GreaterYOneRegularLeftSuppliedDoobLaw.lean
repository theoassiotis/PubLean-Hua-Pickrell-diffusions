module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularSuppliedCanonicalComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSuppliedInteriorReadout

/-! The supplied transformed greater-Y pair at a regular absorbing left
endpoint has the canonical source Doob law and the physical posterior. -/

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
open ContinuousPathHorizon OneWallRegularTwoLevelStage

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

variable {n : ℕ}
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Pair" => GreaterYInitialLive I (n+1)
local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "Λh" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "KY" => actualGreaterYOneRegularLeftInteriorLowerKernel (n := n+1)
  Y G R R' D' hNull hc hk L hb hρ hNoise u v
local notation "η" => fellerDoobEigenvalue
local notation "Qh" => actualGreaterYOneRegularLeftInteriorJointDoob (n := n)
  X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN
local notation "KYh" => actualGreaterYOneRegularLeftInteriorLowerDoob (n := n)
  Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN
local notation "KXh" => fun rate h t => actualFellerKMDoobKernel X R hNull hc hk t (η rate t) (H h)

local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+2))
local notation "Path" => C(ℝ≥0,V)

local notation "Phys" => greaterYOneRegularRightPairState (n+1) I wall
local notation "w" => InterlacingWallIndices.greaterY (n+1)

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {A : Fin (n+1) → ℝ≥0 → Ξ → ℝ} {hA : ∀ i, IsBrownianReal (A i) Q}
  {ℱA : Filtration ℝ≥0 mΞ} {hAa : ∀ i, StronglyAdapted ℱA (A i)}
  {hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q}

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
/-- Lower Markov transitions and the normalized initial fibre identify
the supplied transformed pair on its original basis. Its upper
conditional transition and lower posterior use the actual upper history. -/
theorem suppliedGreaterYOneRegularLeftDoob_markov
    (Lb : ℝ≥0) (hLb : LipschitzOnWith Lb b I)
    (x : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y)
    (U : SuppliedOneWallTransformedSystem Q A hA ℱA hAa hindA a b (insert wall I) w true wall x.val)
    (YS : ℝ≥0 → Ξ → Lower) (hYS : ∀ t, StronglyMeasurable (YS t))
    (hYSraw : ∀ t, (fun ω => (YS t ω).val) =ᵐ[Q] fun ω => (U.lower t ω).val)
    (M : MarkovTransitionFamily Lower)
    (hLower : HasNaturalMarkovProperty Q YS hYS M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = KYh rate h (t-s))
    (hLowerInit : Q.map (YS 0) = (Λh h x).map liveYProjection) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν a b I w true wall ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) ∧
      IdentDistrib (fun ω t => U.observation t ω) (fun (f : Path) t => (f t).1) Q ν ∧
      HasSuppliedGreaterYInteriorCouplingLaws (P := Q) (IX := insert wall I) (IY := insert wall I)
        x z₀ (Λh h) (KXh rate h) (Qh rate h) U.observation U.observation_measurable YS := by
  obtain ⟨ν,hν,z₀,hSDER,_,hDrivers,hInd,hPhysical,hLaws⟩ :=
    actualGreaterYOneRegularLeftContinuousCoupling X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk
      L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN Lb hLb x rate h hh hPos hNormalizer hEigen
  let _ : IsProbabilityMeasure ν := hν
  obtain ⟨_,_,⟨_,hMkX,_⟩,hΛ,_⟩ :=
    actualGreaterYOneRegularLeftInteriorDoobSemigroups X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk
      L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN Lb hLb rate h hh hPos hNormalizer hEigen
  let _ : IsMarkovKernel (Λh h) := hΛ
  let _ (t : ℝ≥0) : IsMarkovKernel (KXh rate h t) := hMkX t
  let Yν (t : ℝ≥0) (f : Path) : Lower := liveYProjection
    (observationIn z₀ (fun e : V => e.1) (f t))
  obtain ⟨Mν,hYν,hKYν,hLowerν⟩ := hLaws.lower_markov
  let speed := actualPhysicalDualSpeed I a b c k
  have hSpeedFin (z : ℝ) : speed z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
  let μ := StrictGreaterYInitialFibre.measure (x := x) R.isOpen hSpeedFin (h ∘ liveYProjection)
  let _ : IsProbabilityMeasure μ := (greaterYStrictFibre_product_start Q R hc h hh x (hNormalizer x)).1
  let fallback : StrictGreaterYInitialFibre x := Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ)
  have hPair : IdentDistrib (fun ω t => U.observation t ω) (fun (f : Path) t => (f t).1) Q ν :=
    suppliedOneWallGreaterY_pair_identDistrib_of_lowerMarkov W R D Lb hLb hρ hNoise
      x fallback U ν hSDER (hPhysical.mono fun _ he t => (he t).1) hLaws.upper_initial
      YS hYS hYSraw Yν hYν hLaws.lower_observation (hLowerInit.trans hLaws.lower_initial.symm)
      M Mν (fun s t hst => (hKYν s t).trans (hLowerK s t hst).symm)
      hLower hLowerν hDrivers hInd
  have hCarrier : ∀ᵐ ω ∂Q, ∀ t, U.observation t ω ∈ Phys := by
    filter_upwards [U.actual_geometry] with ω hω t
    obtain ⟨hY,hYI,hX,hL,hU⟩ := hω t
    refine ⟨InterlacingWallIndices.greaterY_weak_incidence_iff.mpr ⟨hL,hU⟩,hY,?_,hYI⟩
    intro i
    change U.upper t ω i ∈ insert wall I
    simpa only [insert_idem] using hX i
  refine ⟨ν,hν,z₀,hSDER,hLaws,hPair,?_⟩
  exact hasSuppliedGreaterYInteriorCouplingLaws_of_identDistrib R.isOpen x z₀
    (Λh h) (KXh rate h) (Qh rate h) (KYh rate h) U.observation U.observation_measurable
    hCarrier U.upper_continuous YS hYSraw ν hLaws (hPhysical.mono fun _ ho t => (ho t).2) hPair

end InterlacingDiffusions.Stochastic.ScalarStartLaw
