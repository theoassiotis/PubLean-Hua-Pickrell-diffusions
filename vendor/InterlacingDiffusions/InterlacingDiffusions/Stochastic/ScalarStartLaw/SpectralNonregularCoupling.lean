module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualSpectralNormalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConservativeSpectralEndpointFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedUnequalDoobLaw

/-! Proposition 3.39 on strict interior starts with two inaccessible
primal endpoints. The actual coupling of Theorem 2.19 consumes the
verified spectral dual eigenrelation and physical fibre normalizer. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀} {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B₀ t sample - B₀ s sample) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c k : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) (hk : 0 < k)

local notation "kd" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "Khat" => (actualFellerKMKernel G₀ R.dual hNull hc kd)

/-- With two inaccessible primal endpoints, the source scalar transition
and differential eigenrelations supply the actual dual KM eigenrelation. -/
theorem actualDualSpectralWeight_eigen_of_inaccessible_endpoints {n : ℕ}
    {v : ℝ} (hv : v ∈ I)
    (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤)
    (hSpeed : scalarSpeedMeasure a b I c k univ < ⊤)
    (φ : Fin (n+1) → ℝ → ℝ) (rate : Fin (n+1) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ n (φ j) I)
    (hφ₂ : ∀ j : Fin n, ContDiffOn ℝ 2 (φ j.succ) I)
    (hφM : ∀ j : Fin n, Measurable (φ j.succ))
    (hφL2 : ∀ j : Fin n, MemLp (φ j.succ) 2 (scalarSpeedMeasure a b I c k))
    (hGen : ∀ j : Fin n, EqOn (scalarDiffusionGenerator a b (φ j.succ))
      (fun y => -rate j.succ * φ j.succ y) I)
    (hScalar : ∀ (j : Fin n) (t : ℝ≥0) (x : I), (∫ y, φ j.succ y ∂F₀.kernel R (x,t)) =
      Real.exp (-rate j.succ*(t:ℝ)) * φ j.succ x.val)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (t : ℝ≥0) (x : interiorStrictChamber I n) :
    (∫⁻ y, actualDualSpectralWeight a b c k φ y ∂Khat t x) =
      fellerDoobEigenvalue (-(∑ j : Fin n, rate j.succ)) t * actualDualSpectralWeight a b c k φ x := by
  have : IsFiniteMeasure (scalarSpeedMeasure a b I c k) := ⟨hSpeed⟩
  exact actualDualSpectralWeight_eigen_of_tails G₀ R hNull hc hk φ rate hφ hφ₂
    (fun j => (hφL2 j).integrable (by norm_num)) hGen (fun j =>
      F₀.scaleFlux_tails_of_inaccessible_endpoints R hc hk hNull hv hL hU hSpeed
        (φ j.succ) (hφM j) (hφ₂ j) (hφL2 j) (rate j.succ) (hGen j) (hScalar j))
    hECT hd hFirst t x

variable {n : ℕ}
local notation "Xset" => interiorStrictChamber I (n+2)
local notation "Yset" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] [Q.IsComplete]
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) Q)
  {ℱ : Filtration ℝ≥0 mΩ} (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B i t sample - B i s sample) inferInstance) (ℱ s) Q)

/-- A supplied original upper reflection off the lower spectral Doob
process has the source primal Doob Markov law at every strict interior
start. The lower initial law is the actual normalized spectral fibre. -/
theorem suppliedSpectralUnequalDoob_markov_of_inaccessible_endpoints
    {v : ℝ} (hv : v ∈ I)
    (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hSpeed : scalarSpeedMeasure a b I c k univ < ⊤)
    (φ : Fin (n+2) → ℝ → ℝ) (rate : Fin (n+2) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ (n+1 : ℕ) (φ j) I)
    (hφ₂ : ∀ j : Fin (n+1), ContDiffOn ℝ 2 (φ j.succ) I)
    (hφM : ∀ j : Fin (n+1), Measurable (φ j.succ))
    (hφL2 : ∀ j : Fin (n+1), MemLp (φ j.succ) 2 (scalarSpeedMeasure a b I c k))
    (hGen : ∀ j, EqOn (scalarDiffusionGenerator a b (φ j)) (fun y => -rate j * φ j y) I)
    (hScalar : ∀ (j : Fin (n+1)) (t : ℝ≥0) (x : I), (∫ y, φ j.succ y ∂F₀.kernel R (x,t)) =
      Real.exp (-rate j.succ*(t:ℝ)) * φ j.succ x.val)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (x : Xset) (U : SuppliedTransformedSystem Q B hB ℱ hBa hind a b I w x.val)
    (M : MarkovTransitionFamily Yset) (hYm : ∀ t, StronglyMeasurable (U.lower t))
    (hLowerMarkov : HasNaturalMarkovProperty Q U.lower hYm M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = actualFellerKMDoobKernel G₀ R.dual hNull hc kd (t-s)
      (fellerDoobEigenvalue (-(∑ j : Fin (n+1), rate j.succ)) (t-s))
      (actualDualSpectralWeight a b c k φ))
    (hLowerInit : Q.map (U.lower 0) = gtLowerLink R c k (actualDualSpectralWeight a b c k φ) x) :
    let Xobs (t : ℝ≥0) (sample : Ω) := observationIn x Prod.fst (U.observation t sample)
    (∀ᵐ sample ∂Q, ∀ t, (Xobs t sample).val = U.upper t sample) ∧
    Q.map (Xobs 0) = Measure.dirac x ∧
    ∃ (MX : MarkovTransitionFamily Xset) (hX : ∀ t, StronglyMeasurable (Xobs t)),
      (∀ s t, MX.kernel s t = actualFellerKMDoobKernel F₀ R hNull hc hk (t-s)
        (fellerDoobEigenvalue (-(∑ j, rate j)) (t-s)) (actualPrimalSpectralWeight φ)) ∧
      HasNaturalMarkovProperty Q Xobs hX MX := by
  intro Xobs
  let h := actualDualSpectralWeight (I := I) a b c k φ
  let r := -(∑ j : Fin (n+1), rate j.succ)
  have hh : Measurable h := measurable_actualDualSpectralWeight R hc hk φ
    (fun j => (hφ₂ j).of_le (by norm_num))
  have hPos := actualDualSpectralWeight_pos_finite (c := c) R hk φ hφ hECT hd hFirst
  have hEigen := actualDualSpectralWeight_eigen_of_inaccessible_endpoints F₀ G₀ R hNull hc hk
    hv hL hU hSpeed φ rate hφ hφ₂ hφM hφL2 (fun j => hGen j.succ) hScalar hECT hd hFirst
  have hNorm := gtFibreNormalizer_actualSpectralWeight_pos_finite R hc hk φ hφ hECT hd hFirst
  let L := physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
    (actualPhysicalDualSpeed I a b c k)
  let : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite R.isOpen
    (isClosed_unequalInterlacing (n+1)) (actualPhysicalDualSpeed_ne_top (I := I)
      (a := a) (b := b) (c := c) (k := k))
  have hInit : Q.map (U.lower 0) =
      Measure.map liveYProjection (normalizedLink L (h ∘ liveYProjection) ∘ₘ Measure.dirac x) := by
    rw [hLowerInit,gtLowerLink,Kernel.map_apply _ measurable_liveYProjection,
      Measure.dirac_bind (normalizedLink L (h ∘ liveYProjection)).measurable]
  obtain ⟨hPhys,hInitial,_,⟨MX,hX,hK,hM⟩,_⟩ :=
    suppliedUnequalDoob_markov_of_nonregular_BC F₀ G₀ R hNull hc hk x r h hB hBa hind
      hv hL hU Lb Ly K hb hyb hρ hnoise hh hPos hEigen hNorm U M hYm hLowerMarkov hLowerK hInit
  have hD (y : ℝ) (hy : y ∈ I) : deriv (φ 0) y = 0 := by
    have h := (hasDerivAt_const y d).congr_of_eventuallyEq
      (show φ 0 =ᶠ[𝓝 y] (fun _ => d) by
        filter_upwards [R.isOpen.mem_nhds hy] with z hz using hFirst hz)
    exact h.deriv
  have hD₂ : deriv (deriv (φ 0)) c = 0 := by
    have h := (hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq
      (show deriv (φ 0) =ᶠ[𝓝 c] (fun _ => 0) by
        filter_upwards [R.isOpen.mem_nhds hc] with y hy using hD y hy)
    exact h.deriv
  have h0 := hGen 0 hc
  change a c * deriv (deriv (φ 0)) c + b c * deriv (φ 0) c = -rate 0 * φ 0 c at h0
  rw [hD c hc,hD₂,hFirst hc,mul_zero,mul_zero,zero_add] at h0
  have hRateZero : rate 0 = 0 := by
    have := (mul_eq_zero.mp h0.symm).resolve_right hd.ne'
    exact neg_eq_zero.mp this
  have hRate : r = -(∑ j, rate j) := by simp only [r,Fin.sum_univ_succ,hRateZero,zero_add]
  refine ⟨hPhys.mono fun _ hx t => (hx t).2.1,hInitial,MX,hX,?_,hM⟩
  intro s t
  rw [hK,show kernelNormalizer L (h ∘ liveYProjection) = gtFibreNormalizer R c k h from rfl,
    actualFellerKMDoobKernel_spectral_normalizer_eq R hc hk φ hφ hECT hd hFirst F₀ hNull,hRate]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
