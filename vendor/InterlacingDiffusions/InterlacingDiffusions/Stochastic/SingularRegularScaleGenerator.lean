module

public import InterlacingDiffusions.Stochastic.SingularRegularFoldedClock
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive

/-! In shifted natural scale the exact Appendix 6 clock generator is the
pullback of `a d²/dx² + b d/dx`, for either orientation of the scale. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology ContDiff

namespace InterlacingDiffusions

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem affine_scalePullback_generator {c k x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    (D e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    scalarDiffusionGenerator a b (fun z => g (D * scalarScalePrimitive a b c k z + e)) x =
      a x * (D * scalarScaleDensity a b c k x)^2 *
        iteratedDeriv 2 g (D * scalarScalePrimitive a b c k x + e) := by
  let s := scalarScalePrimitive a b c k
  let d := scalarScaleDensity a b c k
  let Q (z : ℝ) := D * s z + e
  let G (z : ℝ) := g (Q z)
  have hg₁ := hg.differentiable (by norm_num)
  have hg₂ := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from hg)).2.2).differentiable
    (by norm_num)
  have hQ (z : ℝ) (hz : z ∈ I) : HasDerivAt Q (D * d z) z :=
    ((R.hasDerivAt_scalePrimitive hc hz k).const_mul D).add_const e
  have hFirst : deriv G =ᶠ[𝓝 x] fun z => deriv g (Q z) * (D * d z) := by
    filter_upwards [R.isOpen.mem_nhds hx] with z hz
    exact ((hg₁ (Q z)).hasDerivAt.comp z (hQ z hz)).deriv
  have hD := (((hg₂ (Q x)).hasDerivAt.comp x (hQ x hx)).mul
    ((R.hasDerivAt_scaleDensity hc hx k).const_mul D)).deriv
  change deriv (fun z => deriv g (Q z) * (D * d z)) x = _ at hD
  change scalarDiffusionGenerator a b G x = a x * (D * d x)^2 * iteratedDeriv 2 g (Q x)
  rw [scalarDiffusionGenerator,hFirst.deriv_eq,hD,hFirst.self_of_nhds,iteratedDeriv_succ,iteratedDeriv_one]
  change a x * (deriv (deriv g) (Q x) * (D * d x) * (D * d x) +
    deriv g (Q x) * (D * (-(b x / a x) * d x))) + b x * (deriv g (Q x) * (D * d x)) = _
  field_simp [(R.positive x hx).ne']
  ring

theorem lower_regularClock_generator {c k x e : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    let s := scalarScalePrimitive a b c k
    ((1 / 2 : ℝ) * iteratedDeriv 2 g (s x - e)) /
        ((1 / 2 : ℝ) * scalarNaturalScaleSpeedDensity a b I c k (s x)) =
      scalarDiffusionGenerator a b (fun z => g (s z - e)) x := by
  intro s
  have hGen := R.affine_scalePullback_generator (k := k) hc hx 1 (-e) hg
  simp only [one_mul,← sub_eq_add_neg] at hGen
  rw [hGen]
  dsimp only [s]
  rw [scalarNaturalScaleSpeedDensity,R.scaleInverse_scale hc hk hx]
  field_simp [(R.positive x hx).ne',(scalarScaleDensity_pos a b c hk x).ne']

end ScalarDiffusionRegularOn
end InterlacingDiffusions
