module

public import HuaPickrell.CayleyDensityJacobian
public import HuaPickrell.FiniteInvariant
import InterlacingDiffusions.Kernel.IndependentTilt

/-! The actual finite Hua–Pickrell invariant law at s=0 pushes forward to
the normalized CUE weight on the ordered open angle cut. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal
open InterlacingDiffusions

namespace HuaPickrell.Cayley

/-- The mass of the unnormalized CUE weight on the ordered open cut. -/
def cueAngleNormalizer (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (cueAngleWeight θ) ∂(volume.restrict (orderedCut n))

theorem continuous_cueAngleWeight (n : ℕ) : Continuous (@cueAngleWeight n) := by
  unfold cueAngleWeight
  fun_prop

/-- The full Jacobian pushforward of the unnormalized density, with
the exact constant for the source's rank and Lebesgue convention. -/
theorem map_hpWeight_smul_eq_cueWeight (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)^(n*n)) •
      (((chamberVolume n).withDensity (fun x => ENNReal.ofReal (hpWeight 0 n x))).map
        (fun x => angle ∘ x.val)) =
    ((volume : Measure (Fin n → ℝ)).restrict (orderedCut n)).withDensity
      (fun θ => ENNReal.ofReal (cueAngleWeight θ)) := by
  let f := fun x : Chamber n => angle ∘ x.val
  let W := fun x : Chamber n => ENNReal.ofReal (hpWeight 0 n x)
  let J := fun x : Chamber n => ENNReal.ofReal (∏ i : Fin n, 2 / a (x.val i))
  let V := fun θ : Fin n → ℝ => ENNReal.ofReal (cueAngleWeight θ)
  let C := ENNReal.ofReal ((2 : ℝ)^(n*n))
  have hf : Measurable f := (continuous_angleCoordinates n).measurable.comp measurable_subtype_coe
  have hW : Measurable W := (continuous_hpWeight 0 n).measurable.ennreal_ofReal
  have hV : Measurable V := (continuous_cueAngleWeight n).measurable.ennreal_ofReal
  have hJ : Measurable J := by
    have hj : Continuous (fun x : Chamber n => ∏ i : Fin n, 2 / a (x.val i)) := by
      refine continuous_finsetProd _ (fun i _ => ?_)
      have ha₀ : Continuous a := by unfold a; fun_prop
      have ha : Continuous (fun x : Chamber n => a (x.val i)) :=
        ha₀.comp ((continuous_apply i).comp continuous_subtype_val)
      exact continuous_const.div ha (fun x => by unfold a; positivity)
    exact hj.measurable.ennreal_ofReal
  have hWeight : C • W = J * (V ∘ f) := by
    funext x
    have h₁ : 0 ≤ (2 : ℝ)^(n*n) := by positivity
    have h₂ : 0 ≤ ∏ i : Fin n, 2 / a (x.val i) :=
      Finset.prod_nonneg fun i _ => by unfold a; positivity
    simp only [C, W, J, V, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply,
      f, ← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂, mul_comm (∏ i : Fin n, 2 / a (x.val i)),
      cueAngleWeight_change]
  change C • (((chamberVolume n).withDensity W).map f) = _
  rw [← Measure.map_smul _ hf.aemeasurable, ← withDensity_smul C hW,
    hWeight, withDensity_mul _ hJ (hV.comp hf), map_withDensity_observable _ f V hf hV]
  exact congrArg (fun ν => ν.withDensity V) (map_angle_jacobian n)

theorem cueAngleNormalizer_eq (n : ℕ) :
    cueAngleNormalizer n =
      ENNReal.ofReal ((2 : ℝ)^(n*n)) * hpNormalizer 0 n := by
  have h := congrArg (fun μ : Measure (Fin n → ℝ) => μ univ)
    (map_hpWeight_smul_eq_cueWeight n)
  have hf : Measurable (fun x : Chamber n => angle ∘ x.val) :=
    (continuous_angleCoordinates n).measurable.comp measurable_subtype_coe
  simpa only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply hf MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    cueAngleNormalizer, hpNormalizer] using h.symm

/-- Push the actual finite HP law at s=0 to the normalized CUE density
on the ordered open cut. -/
theorem map_finiteHP_zero_eq_cue (n : ℕ) (μ : ProbabilityMeasure (Chamber n))
    (hμ : IsFiniteHPLaw 0 n μ) :
    (μ : Measure (Chamber n)).map (fun x => angle ∘ x.val) =
      ((volume : Measure (Fin n → ℝ)).restrict (orderedCut n)).withDensity
        (fun θ => (cueAngleNormalizer n)⁻¹ * ENNReal.ofReal (cueAngleWeight θ)) := by
  let f := fun x : Chamber n => angle ∘ x.val
  let W := fun x : Chamber n => ENNReal.ofReal (hpWeight 0 n x)
  let V := fun θ : Fin n → ℝ => ENNReal.ofReal (cueAngleWeight θ)
  let C := ENNReal.ofReal ((2 : ℝ)^(n*n))
  have hf : Measurable f := (continuous_angleCoordinates n).measurable.comp measurable_subtype_coe
  have hW : Measurable W := (continuous_hpWeight 0 n).measurable.ennreal_ofReal
  have hV : Measurable V := (continuous_cueAngleWeight n).measurable.ennreal_ofReal
  have hC₀ : C ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hCtop : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hconst : (C * hpNormalizer 0 n)⁻¹ * C = (hpNormalizer 0 n)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hC₀) (Or.inl hCtop), mul_comm C⁻¹ (hpNormalizer 0 n)⁻¹,
      mul_assoc, ENNReal.inv_mul_cancel hC₀ hCtop, mul_one]
  change Measure.map f (μ : Measure (Chamber n)) =
    (volume.restrict (orderedCut n)).withDensity ((cueAngleNormalizer n)⁻¹ • V)
  rw [hμ.2.2]
  change (((chamberVolume n).withDensity ((hpNormalizer 0 n)⁻¹ • W)).map f) = _
  rw [withDensity_smul _ hW, Measure.map_smul _ hf.aemeasurable, withDensity_smul _ hV]
  rw [← map_hpWeight_smul_eq_cueWeight n, cueAngleNormalizer_eq, smul_smul]
  change (hpNormalizer 0 n)⁻¹ • (((chamberVolume n).withDensity W).map f) =
    ((C * hpNormalizer 0 n)⁻¹ * C) • (((chamberVolume n).withDensity W).map f)
  rw [hconst]

end HuaPickrell.Cayley
