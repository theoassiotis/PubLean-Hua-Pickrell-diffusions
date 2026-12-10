module

public import InterlacingDiffusions.Stochastic.BrownianBlockIto
public import InterlacingDiffusions.Stochastic.StieltjesMeasurability

/-! Coordinate product rules for the terminal-weighted contact test. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem differentiable_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  have h : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (by convert hf using 1; norm_num)
  exact h.differentiable (by norm_num)

/-- The first derivative product rule uses the actual canonical coordinate derivative. -/
theorem vectorPartial_mul_eq
    {I : Type*} [Fintype I] [DecidableEq I] {F W : (I → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) (hW : ContDiff ℝ 2 W) (i : I) (v : I → ℝ) :
    vectorPartial (fun x => W x*F x) i v =
      W v*vectorPartial F i v + F v*vectorPartial W i v := by
  rw [vectorPartial_eq_deriv_update _ ((hW.mul hF).differentiable (by norm_num)),
    vectorPartial_eq_deriv_update _ (hF.differentiable (by norm_num)),
    vectorPartial_eq_deriv_update _ (hW.differentiable (by norm_num))]
  let f (x : ℝ) := F (Function.update v i x)
  let w (x : ℝ) := W (Function.update v i x)
  have hf : ContDiff ℝ 2 f := hF.comp (contDiff_update _ v i)
  have hw : ContDiff ℝ 2 w := hW.comp (contDiff_update _ v i)
  change deriv (w*f) (v i) = _
  rw [deriv_mul ((hw.differentiable (by norm_num)) _) ((hf.differentiable (by norm_num)) _)]
  simp only [f,w,Function.update_eq_self]
  ring

/-- The diagonal Hessian product rule retains the doubled cross term. -/
theorem vectorSecondPartial_diag_mul_eq
    {I : Type*} [Fintype I] [DecidableEq I] {F W : (I → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) (hW : ContDiff ℝ 2 W) (i : I) (v : I → ℝ) :
    vectorSecondPartial (fun x => W x*F x) i i v =
      W v*vectorSecondPartial F i i v + F v*vectorSecondPartial W i i v +
        2*(vectorPartial W i v*vectorPartial F i v) := by
  rw [vectorSecondPartial_diag_eq_deriv_deriv_update _ (hW.mul hF),
    vectorSecondPartial_diag_eq_deriv_deriv_update _ hF,
    vectorSecondPartial_diag_eq_deriv_deriv_update _ hW,
    vectorPartial_eq_deriv_update _ (hF.differentiable (by norm_num)),
    vectorPartial_eq_deriv_update _ (hW.differentiable (by norm_num))]
  let f (x : ℝ) := F (Function.update v i x)
  let w (x : ℝ) := W (Function.update v i x)
  have hf : ContDiff ℝ 2 f := hF.comp (contDiff_update _ v i)
  have hw : ContDiff ℝ 2 w := hW.comp (contDiff_update _ v i)
  have hfa : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hwa : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hfd := differentiable_deriv_of_contDiff_two hf
  have hwd := differentiable_deriv_of_contDiff_two hw
  have hDer : deriv (w*f) = deriv w*f+w*deriv f :=
    funext fun x => deriv_mul (hwa x) (hfa x)
  change deriv (deriv (w*f)) (v i) = _
  rw [hDer,deriv_add ((hwd.mul hfa) _) ((hwa.mul hfd) _),
    deriv_mul (hwd _) (hfa _),deriv_mul (hwa _) (hfd _)]
  simp only [f,w,Function.update_eq_self]
  ring

/-- The time derivative and generator of the unit-noise vector. -/
def unitItoGenerator {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℝ) (F : ((Unit ⊕ I) → ℝ) → ℝ) (v : (Unit ⊕ I) → ℝ) : ℝ :=
  vectorPartial F (Sum.inl ()) v + ∑ i, (b i*vectorPartial F (Sum.inr i) v +
    (1/2 : ℝ)*vectorSecondPartial F (Sum.inr i) (Sum.inr i) v)

/-- The weighted tested generator splits into the two separate generators
and their actual unit-noise cross derivative. -/
theorem unitItoGenerator_mul_eq {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℝ) {F W : ((Unit ⊕ I) → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) (hW : ContDiff ℝ 2 W) (v : (Unit ⊕ I) → ℝ) :
    unitItoGenerator b (fun x => W x*F x) v =
      W v*unitItoGenerator b F v + F v*unitItoGenerator b W v +
        ∑ i, vectorPartial W (Sum.inr i) v*vectorPartial F (Sum.inr i) v := by
  have h (i : I) :
      b i*vectorPartial (fun x => W x*F x) (Sum.inr i) v +
        (1/2 : ℝ)*vectorSecondPartial (fun x => W x*F x) (Sum.inr i) (Sum.inr i) v =
      W v*(b i*vectorPartial F (Sum.inr i) v +
        (1/2 : ℝ)*vectorSecondPartial F (Sum.inr i) (Sum.inr i) v) +
      F v*(b i*vectorPartial W (Sum.inr i) v +
        (1/2 : ℝ)*vectorSecondPartial W (Sum.inr i) (Sum.inr i) v) +
      vectorPartial W (Sum.inr i) v*vectorPartial F (Sum.inr i) v := by
    rw [vectorPartial_mul_eq hF hW,vectorSecondPartial_diag_mul_eq hF hW]
    ring
  simp only [unitItoGenerator,vectorPartial_mul_eq hF hW (Sum.inl ()) v,h,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- A harmonic weight produces the coordinate log-derivative shift in
the weighted generator, with no condition on the size of that shift. -/
theorem unitItoGenerator_mul_eq_of_harmonic {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℝ) {F W : ((Unit ⊕ I) → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) (hW : ContDiff ℝ 2 W) (v : (Unit ⊕ I) → ℝ)
    (hNonzero : W v ≠ 0) (hHarmonic : unitItoGenerator b W v = 0) :
    unitItoGenerator b (fun x => W x*F x) v =
      W v*unitItoGenerator (fun i => b i+vectorPartial W (Sum.inr i) v / W v) F v := by
  rw [unitItoGenerator_mul_eq b hF hW v,hHarmonic,mul_zero,add_zero]
  have h (i : I) :
      W v*((b i+vectorPartial W (Sum.inr i) v / W v)*vectorPartial F (Sum.inr i) v +
          (1/2 : ℝ)*vectorSecondPartial F (Sum.inr i) (Sum.inr i) v) =
        W v*(b i*vectorPartial F (Sum.inr i) v +
          (1/2 : ℝ)*vectorSecondPartial F (Sum.inr i) (Sum.inr i) v) +
        vectorPartial W (Sum.inr i) v*vectorPartial F (Sum.inr i) v := by
    field_simp [hNonzero]
    ring
  unfold unitItoGenerator
  conv_rhs =>
    rw [mul_add,Finset.mul_sum]
    simp only [h,Finset.sum_add_distrib]
  conv_lhs => rw [mul_add,Finset.mul_sum]
  rw [add_assoc]

/-- A weight unchanged by varying a coordinate has zero derivative
in that coordinate at the stated position. -/
theorem vectorPartial_eq_zero_of_update_eq
    {I : Type*} [Fintype I] [DecidableEq I] {W : (I → ℝ) → ℝ}
    (hW : Differentiable ℝ W) (i : I) (v : I → ℝ)
    (hFree : ∀ z : ℝ, W (Function.update v i z) = W v) :
    vectorPartial W i v = 0 := by
  rw [vectorPartial_eq_deriv_update _ hW,show (fun r => W (Function.update v i r)) =
    (fun _ : ℝ => W v) from funext hFree]
  exact deriv_const _ _

/-- If the weighting function has zero normal derivative on the actual
contacts, the product-test contact integral is exactly the original
contact integral with the weight inserted. -/
theorem signedStieltjesIntegral_product_eq_weighted_contact
    {Ω I : Type*} [Fintype I] [DecidableEq I]
    (X : ℝ≥0 → Ω → I → ℝ) (kL kU : Ω → StieltjesFunction ℝ≥0)
    {F W : ((Unit ⊕ I) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (hW : ContDiff ℝ 2 W)
    (i : I) (T : ℝ≥0) (ω : Ω)
    (hL : (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω)) =ᵐ[(kL ω).measure.restrict (Icc 0 T)]
      fun _ => 0)
    (hU : (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω)) =ᵐ[(kU ω).measure.restrict (Icc 0 T)]
      fun _ => 0) :
    signedStieltjesIntegral kL kU
        (fun t p => vectorPartial (fun v => W v*F v) (Sum.inr i) (timeSpaceState X t p)) T ω =
      signedStieltjesIntegral kL kU (fun t p =>
        W (timeSpaceState X t p)*vectorPartial F (Sum.inr i) (timeSpaceState X t p)) T ω := by
  unfold signedStieltjesIntegral
  apply congrArg₂ (· - ·)
  · apply integral_congr_ae
    filter_upwards [hL] with t ht
    rw [vectorPartial_mul_eq hF hW,ht,mul_zero,add_zero]
  · apply integral_congr_ae
    filter_upwards [hU] with t ht
    rw [vectorPartial_mul_eq hF hW,ht,mul_zero,add_zero]

end InterlacingDiffusions.Stochastic
