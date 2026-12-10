module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualRegularSpectralNormalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralRegularDualEigen
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedTransformedLaw

/-! Proposition 3.39 for either orientation of a regular reflecting wall
with an inaccessible opposite end. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

open ScalarStartLaw ContinuousPathHorizon OneWallLifetimeKernelFamily

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀} {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B₀ t sample - B₀ s sample) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c k : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hBa₀ hind₀)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) (hk : 0 < k) {n : ℕ}
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)

local notation "X" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Live" => interlacingLiveSet
  {z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces z.1 z.2} (insert wall I) I
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "η" => fellerDoobEigenvalue
local notation "kd" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "Kw" => F.actualOneWallUpperKernel (m := n+2) G R D hNull hc hk L hb hρ hNoise u v
local notation "K" => fun t => regularInteriorUpperKernel R.isOpen (Kw t)
local notation "KFin" => fun t =>
  letI := F.actualOneWallUnequalUpperKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma t
  regularInteriorUpperKernel_isFinite R.isOpen (Kw t)
local notation "Kdual" => actualFellerKMDoobKernel (n := n+1) G R.dual hNull hc kd

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B i t sample - B i s sample) inferInstance) (ℱ s) P}

/-- The original upper reflected trajectories have the source spectral
Doob transition at deterministic times and retain the regular wall in
its given orientation throughout the physical paths. -/
theorem suppliedSpectralUnequalDoob_one_wall
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hSpeed : scalarSpeedMeasure a b I c k univ < ⊤)
    (φ : Fin (n+2) → ℝ → ℝ) (rate : Fin (n+2) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ (n+1 : ℕ) (φ j) I)
    (hφ₂ : ∀ j : Fin (n+1), ContDiffOn ℝ 2 (φ j.succ) I)
    (hφM : ∀ j : Fin (n+1), Measurable (φ j.succ))
    (hφL2 : ∀ j : Fin (n+1), MemLp (φ j.succ) 2 (scalarSpeedMeasure a b I c k))
    (hGen : ∀ j : Fin (n+1), EqOn (scalarDiffusionGenerator a b (φ j.succ))
      (fun y => -rate j.succ * φ j.succ y) I)
    (hScalar : ∀ (j : Fin (n+1)) (t : ℝ≥0) (y : I),
      (∫ z, φ j.succ z ∂F.law ⟨y.val,Or.inr y.property⟩ t) =
        Real.exp (-rate j.succ*(t:ℝ)) * φ j.succ y.val)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (hRateZero : rate 0 = 0)
    (x : X) (S : SuppliedOneWallTransformedSystem P B hB ℱ hBa hind a b I w isLower wall x.val)
    (M : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (S.lower t))
    (hLowerMarkov : HasNaturalMarkovProperty P S.lower hY M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Kdual (t-s)
      (η (-(∑ j : Fin (n+1), rate j.succ)) (t-s)) (actualDualSpectralWeight a b c k φ))
    (hLowerInit : P.map (S.lower 0) = (Λ (actualDualSpectralWeight a b c k φ) x).map
      (liveYProjection : Live → Y)) :
    let hX (t : ℝ≥0) : StronglyMeasurable (S.upper t) := (S.upper_adapted t).mono (ℱ.le t)
    let Pφ (t : ℝ≥0) :=
      letI := KFin t
      hTransform (K t) (η (-(∑ j, rate j)) t) (actualPrimalSpectralWeight φ)
    (∀ᵐ sample ∂P, ∀ t, S.observation t sample ∈ Live ∧ StrictMono (S.upper t sample)) ∧
    P.map (S.upper 0) = Measure.dirac x.val ∧
    ∀ (s t : ℝ≥0), s ≤ t → ∀ (f : (Fin (n+2) → ℝ) → ℝ), Measurable f →
      ∀ C : ℝ≥0, (∀ z, ‖f z‖ ≤ (C : ℝ)) →
      P[(fun sample => f (S.upper t sample)) | Filtration.natural S.upper hX s] =ᵐ[P]
        fun sample => ∫ z, f z.val ∂Pφ (t-s) (observationIn x id (S.upper s sample)) := by
  intro hX Pφ
  let h := actualDualSpectralWeight (I := I) a b c k φ
  let r := -(∑ j : Fin (n+1), rate j.succ)
  have hh : Measurable h := measurable_actualDualSpectralWeight R hc hk φ
    (fun j => (hφ₂ j).of_le (by norm_num))
  have hPos := actualDualSpectralWeight_pos_finite (c := c) R hk φ hφ hECT hd hFirst
  have hEigen := actualDualSpectralWeight_eigen_of_one_wall F G R D hNull hc hk L hb hρ hNoise
    q₀.property hSigma hSpeed φ rate hφ hφ₂ hφM hφL2 hGen hScalar hECT hd hFirst
  have hEq := actualOneWallUnequalNormalizer_spectral_eq (W := W) R D hc hk φ hφ hECT hd hFirst
  have hPosUpper (z : X) : 0 < spectralDeterminant φ z.val :=
    hECT.spectralDeterminant_pos R.isOpen R.ordConnected hφ z.property.2 z.property.1
  have hH (z : X) : 0 < H h z ∧ H h z < ⊤ := by
    rw [hEq]
    exact ⟨ENNReal.ofReal_pos.mpr (div_pos (hPosUpper z) hd),ENNReal.ofReal_lt_top⟩
  have hLaw := suppliedOneWallUnequalDoob_markov F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma
    x r h Ly hyb hh hPos hEigen hH S M hY hLowerMarkov hLowerK hLowerInit
  obtain ⟨hPhysical,_,hInit,_,_,hMarkov,_⟩ := hLaw
  have hRate : r = -(∑ j, rate j) := by simp only [r,Fin.sum_univ_succ,hRateZero,zero_add]
  have hP (t : ℝ≥0) :
      F.actualOneWallUnequalUpperDoobKernel (n := n) G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hSigma t r h = Pφ t := by
    let : IsFiniteKernel (K t) := KFin t
    change hTransform (K t) (η r t) (H h) =
      hTransform (K t) (η (-(∑ j, rate j)) t) (actualPrimalSpectralWeight φ)
    rw [hRate]
    exact hTransform_eq_of_spectral_normalizer R φ hφ hECT hd (K t) t _ (H h) hEq
  refine ⟨hPhysical.mono fun _ he t => ⟨(he t).1,(he t).2.1⟩,hInit,?_⟩
  intro s t hst f hf C hC
  simpa only [hP] using hMarkov s t hst f hf C hC

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
