module

/- Hermitian Gaussian spectral law.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import HuaPickrell.DysonReuse.AngularDensity
public import HuaPickrell.DysonReuse.SpectralGaussianRadial
public import HuaPickrell.DysonReuse.SourceWeylComplete

/-! A strict diagonal-source Gaussian matrix law is identified using the
exact finite chamber density. The reference matrix measure is the
literal Lebesgue measure on independent Hermitian entries. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory CauchyMoments InterlacingDiffusions
open scoped ENNReal NNReal BigOperators

namespace HuaPickrell.DysonReuse

noncomputable section

/-- Inclusion of strict tuples into the weak ordered chamber. -/
def strictChamberTuple {n : ℕ} (x : StrictY n) : DenseWegnerAscendingTuple n :=
  ⟨x.val, x.property.monotone⟩

theorem continuous_strictChamberTuple (n : ℕ) : Continuous (@strictChamberTuple n) :=
  continuous_subtype_val.subtype_mk _

theorem denseWegnerAscendingSpectrumSubtype_classFunction (n : ℕ) :
    HermitianClassFunction (@denseWegnerAscendingSpectrumSubtype n) := by
  intro U H
  apply Subtype.ext
  exact denseWegnerAscendingSpectrum_classFunction n U H

theorem denseWegnerAscendingSpectrumSubtype_diagonal {n : ℕ} (y : StrictY n) :
    denseWegnerAscendingSpectrumSubtype (hermitianDiagonal y.val) = strictChamberTuple y := by
  apply Subtype.ext
  exact denseWegnerAscendingSpectrum_diagonal_of_monotone y.val y.property.monotone

private theorem denseWegnerAngularWeight_eq_weyl_weight {n : ℕ}
    {t : Time} (ht : t ≠ 0) (x y : StrictY n) :
    denseWegnerAngularWeight t x y =
      ENNReal.ofReal (eigenvalueVandermonde (fun i => x.val i / (t : ℝ))) *
        (denseWegnerGaussianRadial (t : ℝ) (hermitianDiagonal y.val) *
          denseSourceWeylWeight (fun i => x.val i / (t : ℝ)) y.val) := by
  let b : Fin n → ℝ := fun i => x.val i / (t : ℝ)
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hb : StrictMono b := fun i j hij => div_lt_div_of_pos_right (x.property hij) htR
  have hV := eigenvalueVandermonde_pos_of_strictMono b hb
  rw [denseWegnerGaussianRadial_diagonal _ _ y.property.monotone,
    denseSourceWeylWeight_factor _ _ y.property]
  unfold denseWegnerAngularWeight chamberVandermonde
  rw [vandermonde, Matrix.det_vandermonde]
  change _ = ENNReal.ofReal (eigenvalueVandermonde b) *
    (_ * (ENNReal.ofReal (eigenvalueVandermonde y.val) *
      ENNReal.ofReal (exponentialDet b y.val / eigenvalueVandermonde b)))
  have hCancel : ENNReal.ofReal (eigenvalueVandermonde b) *
      ENNReal.ofReal (exponentialDet b y.val / eigenvalueVandermonde b) =
      ENNReal.ofReal (exponentialDet b y.val) := by
    rw [← ENNReal.ofReal_mul hV.le]
    congr 1
    exact mul_div_cancel₀ _ hV.ne'
  rw [← hCancel]
  simp only [eigenvalueVandermonde]
  ac_rfl

/-- Identification of the true configuration image from the exact
diagonal-source angular integration formula and the entry density. -/
theorem denseWegnerSpectralImage_eq_gaussianDyson_of_source_density {n : ℕ}
    {t : Time} (ht : t ≠ 0) (x : StrictY n)
    (μ : Measure (HermitianMatrix n)) [IsProbabilityMeasure μ] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hDensity : μ = (hermitianEntryMeasure n).withDensity (fun H =>
      c * denseWegnerGaussianRadial (t : ℝ) H *
        denseSourceTilt (fun i => x.val i / (t : ℝ)) H)) :
    μ.map denseWegnerAscendingSpectrumSubtype =
      (gaussianDyson n t x).map strictChamberTuple := by
  let b : Fin n → ℝ := fun i => x.val i / (t : ℝ)
  let d := ENNReal.ofReal (denseSourceWeylConstant n)
  let v := ENNReal.ofReal (eigenvalueVandermonde b)
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hb : StrictMono b := fun i j hij => div_lt_div_of_pos_right (x.property hij) htR
  have hv : v ≠ 0 := (ENNReal.ofReal_pos.mpr (eigenvalueVandermonde_pos_of_strictMono b hb)).ne'
  have hv' : v ≠ ⊤ := ENNReal.ofReal_ne_top
  let ν := (chamberVolume n).withDensity (fun y => (c * d / v) * denseWegnerAngularWeight t x y)
  have hSpectral : μ.map denseWegnerAscendingSpectrumSubtype = ν.map strictChamberTuple := by
    ext s hs
    let f : DenseWegnerAscendingTuple n → ℝ≥0∞ := s.indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator hs
    let F : HermitianMatrix n → ℝ≥0∞ := fun H =>
      denseWegnerGaussianRadial (t : ℝ) H * f (denseWegnerAscendingSpectrumSubtype H)
    have hF : Measurable F := (measurable_denseWegnerGaussianRadial _).mul
      (hf.comp (measurable_denseWegnerAscendingSpectrumSubtype n))
    have hFclass : HermitianClassFunction F := by
      intro U H
      simp only [F, denseWegnerGaussianRadial_classFunction _ U H,
        denseWegnerAscendingSpectrumSubtype_classFunction n U H]
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    change (∫⁻ y, f y ∂μ.map denseWegnerAscendingSpectrumSubtype) =
      (∫⁻ y, f y ∂ν.map strictChamberTuple)
    rw [lintegral_map hf (measurable_denseWegnerAscendingSpectrumSubtype n),
      lintegral_map hf (continuous_strictChamberTuple n).measurable, hDensity]
    change (∫⁻ H, f (denseWegnerAscendingSpectrumSubtype H) ∂
      (hermitianEntryMeasure n).withDensity (fun H => c * denseWegnerGaussianRadial (t : ℝ) H *
        denseSourceTilt b H)) = _
    have hm : Measurable (fun H : HermitianMatrix n => c *
        denseWegnerGaussianRadial (t : ℝ) H * denseSourceTilt b H) :=
      (measurable_const.mul (measurable_denseWegnerGaussianRadial _)).mul
        (measurable_denseSourceTilt b)
    have hg : Measurable (fun H => f (denseWegnerAscendingSpectrumSubtype (N := n) H)) :=
      hf.comp (measurable_denseWegnerAscendingSpectrumSubtype n)
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hg]
    calc
      _ = c * (∫⁻ H, denseSourceTilt b H * F H ∂hermitianEntryMeasure n) := by
        have hprod : Measurable (fun H => denseSourceTilt b H * F H) :=
          (measurable_denseSourceTilt b).mul hF
        rw [← lintegral_const_mul c hprod]
        apply lintegral_congr
        intro H
        change (c * denseWegnerGaussianRadial (t : ℝ) H * denseSourceTilt b H) *
          f (denseWegnerAscendingSpectrumSubtype H) = _
        dsimp only [F]
        ac_rfl
      _ = c * (d * ∫⁻ y : StrictY n, denseSourceWeylWeight b y.val *
          F (hermitianDiagonal y.val) ∂chamberVolume n) := by
        rw [lintegral_chamberVolume n fun y => denseSourceWeylWeight b y * F (hermitianDiagonal y)]
        exact congrArg (fun r => c * r) (lintegral_denseSourceTilt_eq_ordered_spectral n b hb F hF hFclass)
      _ = _ := by
        dsimp only [ν]
        have hmν : Measurable (fun y => (c * d / v) * denseWegnerAngularWeight t x y) :=
          measurable_const.mul (measurable_denseWegnerAngularWeight t x)
        have hgf : Measurable (fun y : StrictY n => f (strictChamberTuple y)) :=
          hf.comp (continuous_strictChamberTuple n).measurable
        rw [lintegral_withDensity_eq_lintegral_mul _ hmν hgf]
        rw [← mul_assoc, ← lintegral_const_mul' (c * d)]
        · apply lintegral_congr
          intro y
          have hWeight := denseWegnerAngularWeight_eq_weyl_weight ht x y
          change _ = ((c * d / v) * denseWegnerAngularWeight t x y) *
            f (strictChamberTuple y)
          rw [hWeight]
          have hCancel : c * d / v * v = c * d := ENNReal.div_mul_cancel hv hv'
          change _ = (c * d / v *
            (v * (denseWegnerGaussianRadial (t : ℝ) (hermitianDiagonal y.val) *
              denseSourceWeylWeight b y.val))) * f (strictChamberTuple y)
          rw [← mul_assoc (c * d / v) v, hCancel]
          dsimp only [F, Pi.mul_apply]
          rw [denseWegnerAscendingSpectrumSubtype_diagonal]
          ac_rfl
        · exact ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  have hMapped : IsProbabilityMeasure (μ.map denseWegnerAscendingSpectrumSubtype) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_denseWegnerAscendingSpectrumSubtype n).aemeasurable).mpr
      inferInstance
  rw [hSpectral] at hMapped
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (continuous_strictChamberTuple n).measurable.aemeasurable).mp
      hMapped
  rw [hSpectral, eq_gaussianDyson_of_angular_density ht x ν rfl]

end

end HuaPickrell.DysonReuse
