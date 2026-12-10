module

public import InterlacingDiffusions.Analysis.WeightedEigenfunctionRecursionNormalizer
public import InterlacingDiffusions.Analysis.ScalarDiffusionScale

/-! The normalization of the scalar h-transform dual speed used in
Proposition 3.40. Endpoint and semigroup hypotheses are not changed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set MeasureTheory
open scoped Topology ContDiff
namespace InterlacingDiffusions.Analysis

/-- Drift of L^h when L=a∂²+b∂. -/
def scalarHTransformDrift (a b h : ℝ → ℝ) : ℝ → ℝ :=
  fun x => b x+2*a x*deriv h x/h x

/-- Interior regularity of the transformed drift. This states no
boundary classification or conservativity of its scalar process. -/
theorem regular_scalarHTransformDrift {a b h : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) (hh : ContDiffOn ℝ 1 h I)
    (hpos : ∀ x∈I, 0<h x) : ScalarDiffusionRegularOn a (scalarHTransformDrift a b h) I where
  isOpen := R.isOpen
  ordConnected := R.ordConnected
  diffusion := R.diffusion
  positive := R.positive
  drift := R.drift.add (((continuousOn_const.mul R.diffusion.continuousOn).mul
    (hh.continuousOn_deriv_of_isOpen R.isOpen (by norm_num))).div hh.continuousOn
      (fun x hx => (hpos x hx).ne'))

/-- The printed h⁻²s′ requires the compatible scale constant k/h(c)².
This identity is proved from the actual scale-density integral. -/
theorem scalarScaleDensity_hTransform {a b h : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) (hh : ContDiffOn ℝ 1 h I)
    (hpos : ∀ x∈I, 0<h x) {c x k : ℝ} (hc : c∈I) (hx : x∈I) :
    scalarScaleDensity a (scalarHTransformDrift a b h) c (k/(h c)^2) x=
      transformedDualSpeed h (scalarScaleDensity a b c k) x := by
  have hdh : ContinuousOn (deriv h) I := hh.continuousOn_deriv_of_isOpen R.isOpen (by norm_num)
  have hratio : ContinuousOn (fun y => deriv h y/h y) I := hdh.div hh.continuousOn
    (fun y hy => (hpos y hy).ne')
  have hlog (y : ℝ) (hy : y∈I) : HasDerivAt (fun z => Real.log (h z)) (deriv h y/h y) y :=
    ((hh.contDiffAt (R.isOpen.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt.log (hpos y hy).ne'
  have hint : IntervalIntegrable (fun y => deriv h y/h y) volume c x :=
    (hratio.mono (R.ordConnected.uIcc_subset hc hx)).intervalIntegrable
  have hlogInt : (∫ y in c..x, deriv h y/h y)=Real.log (h x)-Real.log (h c) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hlog y (R.ordConnected.uIcc_subset hc hx hy)) hint
  have hratioEq : (∫ y in c..x, scalarHTransformDrift a b h y/a y)=
      (∫ y in c..x, b y/a y)+2*(Real.log (h x)-Real.log (h c)) := by
    calc
      _ = ∫ y in c..x, b y/a y+2*(deriv h y/h y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        have hay := (R.positive y (R.ordConnected.uIcc_subset hc hx hy)).ne'
        dsimp [scalarHTransformDrift]
        field_simp
      _ = _ := by
        rw [intervalIntegral.integral_add
          ((R.ratio_continuousOn.mono (R.ordConnected.uIcc_subset hc hx)).intervalIntegrable)
          (hint.const_mul 2),intervalIntegral.integral_const_mul,hlogInt]
  have he : Real.exp (-(2*(Real.log (h x)-Real.log (h c))))=(h c/h x)^2 := by
    rw [show -(2*(Real.log (h x)-Real.log (h c)))=2*(Real.log (h c)-Real.log (h x)) by ring,
      show Real.exp (2*(Real.log (h c)-Real.log (h x)))=
        (Real.exp (Real.log (h c)-Real.log (h x)))^2 by
          rw [two_mul,Real.exp_add,pow_two],Real.exp_sub,Real.exp_log (hpos c hc),Real.exp_log (hpos x hx)]
  unfold scalarScaleDensity
  rw [hratioEq,neg_add,Real.exp_add,he]
  unfold transformedDualSpeed
  simp only [zpow_neg,zpow_ofNat]
  field_simp [(hpos c hc).ne',(hpos x hx).ne']

end InterlacingDiffusions.Analysis
