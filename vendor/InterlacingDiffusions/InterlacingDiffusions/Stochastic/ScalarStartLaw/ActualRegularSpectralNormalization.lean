module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualSpectralNormalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularNormalizedFibreReadout

/-! The literal spectral initial-link normalizers for both regular
endpoint models of Proposition 3.39. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ContDiff BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section OneWall

variable {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c k : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hc : c ∈ I) (hk : 0 < k) {n : ℕ}

include W D hc hk in
/-- The actual normalized one-wall fibre has the same determinant
normalizer on every strict interior upper start. -/
theorem actualOneWallUnequalNormalizer_spectral_eq
    (φ : Fin (n+2) → ℝ → ℝ) (hφ : ∀ j, ContDiffOn ℝ (n+1 : ℕ) (φ j) I)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (x : interiorStrictChamber I (n+2)) :
    actualOneWallUnequalNormalizer (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)
      R.isOpen (actualDualSpectralWeight a b c k φ) x =
        ENNReal.ofReal (spectralDeterminant φ x.val / d) := by
  let h := actualDualSpectralWeight (I := I) a b c k φ
  have hh : Measurable h := measurable_actualDualSpectralWeight R hc hk φ
    (fun j => (hφ j.succ).of_le (by exact_mod_cast (Nat.succ_pos n)))
  obtain ⟨gbar,_,hbar,hNorm⟩ := OneWallLifetimeKernelFamily.actualOneWallUnequalNormalizer_eq_lintegral
    (W := W) R D hc h hh
  rw [hNorm]
  have hD := lintegral_spectralDualWeight_fibre_eq R hk φ hφ hECT hd hFirst gbar hbar x
  rw [← hD]
  apply lintegral_congr_ae
  filter_upwards [ae_mem_strictFibre_restrict_volume x.val] with y hy
  have hF := strictFibre_subset_fibre x.val hy
  have hY (j : Fin (n+1)) : y j ∈ I :=
    R.ordConnected.out (x.property.2 j.castSucc) (x.property.2 j.succ) ⟨hF.1 j,hF.2 j⟩
  rw [prod_actualPhysicalDualSpeed hk y hY]

end OneWall

section TwoRegular

open ScalarTwoRegularSiegmundFamily

variable {a b : ℝ → ℝ} {l u c : ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (hc : c ∈ Ioo l u) {n : ℕ}

include R hc in
/-- The actual two-wall fibre identification is independent of the
regular extension used to realize the scalar diffusions. -/
theorem actualTwoRegularUnequalNormalizer_spectral_eq
    (φ : Fin (n+2) → ℝ → ℝ) (hφ : ∀ j, ContDiffOn ℝ (n+1 : ℕ) (φ j) (Ioo l u))
    (hECT : PositiveECTOn φ (Ioo l u)) {d : ℝ} (hd : 0 < d)
    (hFirst : EqOn (φ 0) (fun _ => d) (Ioo l u)) (x : interiorStrictChamber (Ioo l u) (n+2)) :
    actualTwoRegularUnequalNormalizer a b l u c n (actualDualSpectralWeight a b c 1 φ) x =
      ENNReal.ofReal (spectralDeterminant φ x.val / d) := by
  let h := actualDualSpectralWeight (I := Ioo l u) a b c 1 φ
  have hh : Measurable h := measurable_actualDualSpectralWeight R hc one_pos φ
    (fun j => (hφ j.succ).of_le (by exact_mod_cast (Nat.succ_pos n)))
  obtain ⟨gbar,_,hbar,hNorm⟩ := actualTwoRegularUnequalNormalizer_eq_lintegral R hc h hh
  rw [hNorm]
  exact lintegral_spectralDualWeight_fibre_eq R one_pos φ hφ hECT hd hFirst gbar hbar x

end TwoRegular

end InterlacingDiffusions.Stochastic.ScalarStartLaw
