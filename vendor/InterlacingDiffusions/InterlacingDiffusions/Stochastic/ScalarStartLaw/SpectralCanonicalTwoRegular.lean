module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualRegularSpectralNormalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralRegularDualEigen
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalConstructedCoupling

/-! The canonical construction of the two-wall spectral coupling in
Proposition 3.39, including the literal primal Doob transition. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option quotPrecheck false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ScalarTwoRegularSiegmundFamily TwoRegularJointRandomStage

attribute [local instance] constructedScalarMeasure_probability

variable {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))

local notation "I" => Ioo l u
local notation "c" => ((l+u)/2)
local notation "hc" => (show c ∈ I from ⟨by linarith,by linarith⟩)
local notation "C" => canonicalTwoRegularFamilies R hlu Dₗ Dᵤ hc
local notation "F" => TwoRegularCanonicalFamilies.primal C
local notation "G" => TwoRegularCanonicalFamilies.dual C
local notation "hNull" => constructedScalarFiltration_null_initial
local notation "η" => fellerDoobEigenvalue
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "K" => (F).actualTwoRegularInteriorUpperKernel (n := n) hlu hNull L hb R
local notation "KFin" => (F).actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull L hb R

include Ly hyb in
/-- The canonical continuous reflected law exists for the actual spectral
lower weight, and its normalized upper transition uses the literal
primal spectral determinant. -/
theorem actualTwoRegularSpectralConstructedCoupling
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (φ : Fin (n+2) → ℝ → ℝ) (rate : Fin (n+2) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ (n+1 : ℕ) (φ j) I)
    (hφ₂ : ∀ j : Fin (n+1), ContDiffOn ℝ 2 (φ j.succ) I)
    (hφM : ∀ j : Fin (n+1), Measurable (φ j.succ))
    (hφL2 : ∀ j : Fin (n+1), MemLp (φ j.succ) 2 (scalarSpeedMeasure a b I c 1))
    (hGen : ∀ j : Fin (n+1), EqOn (scalarDiffusionGenerator a b (φ j.succ))
      (fun y => -rate j.succ * φ j.succ y) I)
    (hScalar : ∀ (j : Fin (n+1)) (t : ℝ≥0) (x : ℝ), x ∈ I →
      (∫ y, φ j.succ y ∂(F).ambientReflectedTimeKernel hlu hNull L hb t x) =
        Real.exp (-rate j.succ*(t:ℝ)) * φ j.succ x)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (hRateZero : rate 0 = 0) (x : interiorStrictChamber I (n+2)) :
    let h : interiorStrictChamber I (n+1) → ℝ≥0∞ := actualDualSpectralWeight a b c 1 φ
    let r := -(∑ j : Fin (n+1), rate j.succ)
    ActualTwoRegularUnequalContinuousCoupling F hlu hNull L hb R G hc x r h ∧
      ∀ t : ℝ≥0, letI := KFin t
        hTransform (K t) (η r t) (H h) =
          hTransform (K t) (η (-(∑ j, rate j)) t) (actualPrimalSpectralWeight φ) := by
  intro h r
  have hh : Measurable h := measurable_actualDualSpectralWeight R hc one_pos φ
    (fun j => (hφ₂ j).of_le (by norm_num))
  have hPos (y : interiorStrictChamber I (n+1)) : 0 < h y ∧ h y < ⊤ :=
    actualDualSpectralWeight_pos_finite R one_pos φ hφ hECT hd hFirst y
  have hEigen := actualDualSpectralWeight_eigen_of_two_regular F G R hlu hNull L hb φ rate hφ hφ₂
    hφM hφL2 hGen hScalar hECT hd hFirst
  have hEq := actualTwoRegularUnequalNormalizer_spectral_eq R hc φ hφ hECT hd hFirst
  have hH (z : interiorStrictChamber I (n+2)) : 0 < H h z ∧ H h z < ⊤ := by
    rw [hEq]
    exact ⟨ENNReal.ofReal_pos.mpr (div_pos (hECT.spectralDeterminant_pos R.isOpen R.ordConnected
      hφ z.property.2 z.property.1) hd),ENNReal.ofReal_lt_top⟩
  refine ⟨actualTwoRegularUnequalConstructedBrownianCoupling R hlu Dₗ Dᵤ L hb Ly hyb hc hρ hNoise
    x r h hh hPos hEigen hH,?_⟩
  intro t
  let : IsFiniteKernel (K t) := KFin t
  have hRate : r = -(∑ j, rate j) := by simp only [r,Fin.sum_univ_succ,hRateZero,zero_add]
  rw [hRate]
  exact hTransform_eq_of_spectral_normalizer R φ hφ hECT hd (K t) t _ (H h) hEq

end InterlacingDiffusions.Stochastic.ScalarStartLaw
