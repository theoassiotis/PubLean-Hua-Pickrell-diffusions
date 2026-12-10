module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualRegularSpectralNormalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralRegularDualEigen
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSuppliedTransformedLaw

/-! Proposition 3.39 for the actual two-wall reflecting diffusion. Its
conditional transition law uses the source determinant weight on the
strict interior chamber, and its physical paths retain both walls. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

open ScalarStartLaw ContinuousPathHorizon ScalarTwoRegularSiegmundFamily

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀} {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B₀ t sample - B₀ s sample) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {W : ScalarTwoRegularExtension a b l u}
  {E : ScalarInteriorExhaustion (Ioo l u) ((l+u)/2)}
  (F : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ W) (hlu : l < u)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (G : LifetimeScalarKernelFamily W.diffusion W.dualDrift E hB₀ ℱ₀ hBa₀ hind₀)
  {n : ℕ}

local notation "I" => Ioo l u
local notation "c" => ((l+u)/2)
local notation "hc" => (show c ∈ I from ⟨by linarith,by linarith⟩)
local notation "X" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "η" => fellerDoobEigenvalue
local notation "RD" => (dualInteriorRegular (E := W))
local notation "kd" => (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos))
local notation "K" => F.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull L hb R
local notation "KFin" => F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull L hb R
local notation "Kdual" => actualFellerKMDoobKernel (n := n+1) G RD hNull hc kd

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B i t sample - B i s sample) inferInstance) (ℱ s) P}

include Dₗ Dᵤ in
/-- Under the two-wall hypotheses of Theorem 2.19, the original supplied
upper process has the literal primal spectral Doob transition given the
lower spectral Doob law and its actual normalized initial fibre. -/
theorem suppliedSpectralUnequalDoob_two_regular
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (φ : Fin (n+2) → ℝ → ℝ) (rate : Fin (n+2) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ (n+1 : ℕ) (φ j) I)
    (hφ₂ : ∀ j : Fin (n+1), ContDiffOn ℝ 2 (φ j.succ) I)
    (hφM : ∀ j : Fin (n+1), Measurable (φ j.succ))
    (hφL2 : ∀ j : Fin (n+1), MemLp (φ j.succ) 2 (scalarSpeedMeasure a b I c 1))
    (hGen : ∀ j : Fin (n+1), EqOn (scalarDiffusionGenerator a b (φ j.succ))
      (fun y => -rate j.succ * φ j.succ y) I)
    (hScalar : ∀ (j : Fin (n+1)) (t : ℝ≥0) (x : ℝ), x ∈ I →
      (∫ y, φ j.succ y ∂F.ambientReflectedTimeKernel hlu hNull L hb t x) =
        Real.exp (-rate j.succ*(t:ℝ)) * φ j.succ x)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (hRateZero : rate 0 = 0)
    (x : X) (S : SuppliedTwoRegularTransformedSystem P B hB ℱ hBa hind a b l u w x.val)
    (M : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (S.lower t))
    (hLowerMarkov : HasNaturalMarkovProperty P S.lower hY M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Kdual (t-s)
      (η (-(∑ j : Fin (n+1), rate j.succ)) (t-s)) (actualDualSpectralWeight a b c 1 φ))
    (hLowerInit : P.map (S.lower 0) = (Λ (actualDualSpectralWeight a b c 1 φ) x).map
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
  let h : Y → ℝ≥0∞ := actualDualSpectralWeight a b c 1 φ
  let r := -(∑ j : Fin (n+1), rate j.succ)
  have hh : Measurable h := measurable_actualDualSpectralWeight R hc one_pos φ
    (fun j => (hφ₂ j).of_le (by norm_num))
  have hPos (y : Y) : 0 < h y ∧ h y < ⊤ :=
    actualDualSpectralWeight_pos_finite R one_pos φ hφ hECT hd hFirst y
  have hEigen := actualDualSpectralWeight_eigen_of_two_regular F G R hlu hNull L hb φ rate hφ hφ₂
    hφM hφL2 hGen hScalar hECT hd hFirst
  have hEq := actualTwoRegularUnequalNormalizer_spectral_eq R hc φ hφ hECT hd hFirst
  have hPosUpper (z : X) : 0 < spectralDeterminant φ z.val :=
    hECT.spectralDeterminant_pos R.isOpen R.ordConnected hφ z.property.2 z.property.1
  have hH (z : X) : 0 < H h z ∧ H h z < ⊤ := by
    rw [hEq]
    exact ⟨ENNReal.ofReal_pos.mpr (div_pos (hPosUpper z) hd),ENNReal.ofReal_lt_top⟩
  have hLaw := suppliedTwoRegularUnequalDoob_markov F hlu hNull L hb R Dₗ Dᵤ G hc
    x r h hρ hNoise Ly hyb hh hPos hEigen hH S M hY hLowerMarkov hLowerK hLowerInit
  obtain ⟨hPhysical,_,hInit,_,_,hMarkov,_⟩ := hLaw
  have hRate : r = -(∑ j, rate j) := by simp only [r,Fin.sum_univ_succ,hRateZero,zero_add]
  have hP (t : ℝ≥0) :
      letI := KFin t
      hTransform (K t) (η r t) (H h) = Pφ t := by
    let : IsFiniteKernel (K t) := KFin t
    change hTransform (K t) (η r t) (H h) =
      hTransform (K t) (η (-(∑ j, rate j)) t) (actualPrimalSpectralWeight φ)
    rw [hRate]
    exact hTransform_eq_of_spectral_normalizer R φ hφ hECT hd (K t) t _ (H h) hEq
  refine ⟨hPhysical.mono fun _ he t => ⟨(he t).1,(he t).2.1⟩,hInit,?_⟩
  intro s t hst f hf C hC
  simpa only [hP] using hMarkov s t hst f hf C hC

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
