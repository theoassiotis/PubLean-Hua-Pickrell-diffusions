module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualOwnTraceGeometry
public import InterlacingDiffusions.Stochastic.CanonicalStoppedPayoffHorizon

/-! The smooth own-gap curvature payoff as a literal function of the
canonical position path and the same chart clock as the push payoff. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData

open PositiveTimePathLaw

variable {n : ℕ} {a b : ℝ → ℝ} {l u : ℝ}
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)

/-- Half the smooth own-gap curvature times the actual raw quadratic
variation density. The coefficient extension agrees with the paper
coefficient throughout the closed physical interval. -/
def ownCurvatureRealCost (E : ScalarTwoRegularExtension a b l u)
    (lower : Bool) (i j : Fin (n+1)) (m : ℕ) (z : Pair) : ℝ :=
  (1/2 : ℝ) * softAbsoluteCurvature (1 / (m+1 : ℝ)) (ownGap lower i j z) *
    (2*E.diffusion (z.1 i)+2*E.diffusion (z.2 j))

/-- The nonnegative cost used by the canonical occupation payoff. -/
def ownCurvatureCost (E : ScalarTwoRegularExtension a b l u)
    (lower : Bool) (i j : Fin (n+1)) (m : ℕ) (z : Pair) : ℝ≥0∞ :=
  ENNReal.ofReal (ownCurvatureRealCost E lower i j m z)

lemma continuous_ownGap (lower : Bool) (i j : Fin (n+1)) : Continuous (ownGap lower i j) := by
  cases lower
  · exact ((continuous_apply j).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)
  · exact ((continuous_apply i).comp continuous_fst).sub ((continuous_apply j).comp continuous_snd)

lemma continuous_ownCurvatureRealCost (E : ScalarTwoRegularExtension a b l u)
    (lower : Bool) (i j : Fin (n+1)) (m : ℕ) : Continuous (ownCurvatureRealCost E lower i j m) := by
  have ha : Continuous E.diffusion := continuousOn_univ.mp E.regular.diffusion.continuousOn
  have hc := LinearTraceOccupation.continuous_curvature (1 / (m+1 : ℝ)) (by positivity)
  exact (continuous_const.mul (hc.comp (continuous_ownGap lower i j))).mul
    ((continuous_const.mul (ha.comp ((continuous_apply i).comp continuous_fst))).add
      (continuous_const.mul (ha.comp ((continuous_apply j).comp continuous_snd))))

lemma ownCurvatureRealCost_nonneg (E : ScalarTwoRegularExtension a b l u)
    (lower : Bool) (i j : Fin (n+1)) (m : ℕ) (z : Pair) :
    0 ≤ ownCurvatureRealCost E lower i j m z := by
  unfold ownCurvatureRealCost
  exact mul_nonneg (mul_nonneg (by norm_num) (softAbsoluteCurvature_nonneg _ _))
    (add_nonneg (mul_nonneg (by norm_num) (E.regular.positive _ (mem_univ _)).le)
      (mul_nonneg (by norm_num) (E.regular.positive _ (mem_univ _)).le))

lemma measurable_ownCurvatureCost (E : ScalarTwoRegularExtension a b l u)
    (lower : Bool) (i j : Fin (n+1)) (m : ℕ) : Measurable (ownCurvatureCost E lower i j m) :=
  (continuous_ownCurvatureRealCost E lower i j m).measurable.ennreal_ofReal

lemma ownCurvatureRealCost_eq_of_mem (E : ScalarTwoRegularExtension a b l u)
    (lower : Bool) (i j : Fin (n+1)) (m : ℕ) (z : Pair)
    (hx : z.1 i ∈ Icc l u) (hy : z.2 j ∈ Icc l u) :
    ownCurvatureRealCost E lower i j m z =
      (1/2 : ℝ) * softAbsoluteCurvature (1 / (m+1 : ℝ)) (ownGap lower i j z) *
        (2*a (z.1 i)+2*a (z.2 j)) := by
  rw [ownCurvatureRealCost,E.diffusion_eq hx,E.diffusion_eq hy]

/-- The finite canonical payoff is exactly the real integral of the
same smooth curvature cost, with either choice of endpoint convention. -/
theorem coincidenceStoppedOccupationPayoff_toReal_ownCurvatureCost
    (E : ScalarTwoRegularExtension a b l u) (lower : Bool) (i j : Fin (n+1)) (m : ℕ)
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (p : Path) :
    (coincidenceStoppedOccupationPayoff sensor T (ownCurvatureCost E lower i j m)
      (canonicalReflectedPositionPushPaths p)).toReal =
      ∫ r in Ioc (0 : ℝ) (continuousChartExit sensor T (canonicalReflectedPositions p) : ℝ),
        ownCurvatureRealCost E lower i j m (canonicalReflectedPositions p r.toNNReal) := by
  let R := continuousChartExit sensor T (canonicalReflectedPositions p)
  let C := ownCurvatureRealCost E lower i j m
  let f (r : ℝ) := C (canonicalReflectedPositions p r.toNNReal)
  have hf : Continuous f := (continuous_ownCurvatureRealCost E lower i j m).comp
    ((canonicalReflectedPositions p).continuous.comp continuous_real_toNNReal)
  have hf₀ (r : ℝ) : 0 ≤ f r := ownCurvatureRealCost_nonneg E lower i j m _
  have hI : IntegrableOn f (Ioo (0 : ℝ) (R : ℝ)) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change (∫⁻ r in Ioo (0 : ℝ) (R : ℝ), ENNReal.ofReal (f r)).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hf₀),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (Eventually.of_forall hf₀)),integral_Ioc_eq_integral_Ioo]

end InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData
