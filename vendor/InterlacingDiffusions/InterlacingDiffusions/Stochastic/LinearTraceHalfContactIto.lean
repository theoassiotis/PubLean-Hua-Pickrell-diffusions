module

public import InterlacingDiffusions.Stochastic.LinearTraceOccupation
public import InterlacingDiffusions.Stochastic.YamadaWatanabeLocal

/-! The vector Itô identity for the affine gap minus its smooth absolute
value. The original coordinate martingales and signed Stieltjes measures
remain in the formula. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.LinearTraceOccupation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The test whose slope tends to the indicator of contact on a nonnegative gap. -/
def halfContactTest (c : ι → ℝ) (d ε : ℝ) (x : ι → ℝ) : ℝ :=
  trace c d x - softAbsolute ε (trace c d x)

omit [DecidableEq ι] in
lemma contDiff_halfContactTest (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ 2 (halfContactTest c d ε) :=
  ((traceCLM c).contDiff.sub contDiff_const).sub (contDiff_test c d ε hε)

omit [DecidableEq ι] in
private lemma fderiv_halfContactTest (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) :
    fderiv ℝ (halfContactTest c d ε) x = (1-softAbsoluteSlope ε (trace c d x)) • traceCLM c := by
  have h := ((traceCLM c).hasFDerivAt.sub_const d).sub (hasFDerivAt_test c d ε hε x)
  change HasFDerivAt (halfContactTest c d ε) (traceCLM c-softAbsoluteSlope ε (trace c d x) • traceCLM c) x at h
  rw [h.fderiv]
  symm
  simpa only [one_smul] using sub_smul (1 : ℝ) (softAbsoluteSlope ε (trace c d x)) (traceCLM c)

lemma partial_halfContactTest (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) (i : ι) :
    vectorPartial (halfContactTest c d ε) i x = (1-softAbsoluteSlope ε (trace c d x))*c i := by
  rw [vectorPartial,fderiv_halfContactTest c d ε hε]
  simp only [smul_apply,smul_eq_mul,traceCLM_single]

lemma secondPartial_halfContactTest (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε)
    (x : ι → ℝ) (i j : ι) :
    vectorSecondPartial (halfContactTest c d ε) i j x = -vectorSecondPartial (test c d ε) i j x := by
  have hscalar := (hasDerivAt_softAbsoluteSlope ε (trace c d x) hε).const_sub 1
  have hd := hscalar.comp_hasFDerivAt x ((traceCLM c).hasFDerivAt.sub_const d)
  have hh := hd.smul_const (traceCLM c)
  have he : fderiv ℝ (halfContactTest c d ε) =
      fun y => (1-softAbsoluteSlope ε (trace c d y)) • traceCLM c :=
    funext (fderiv_halfContactTest c d ε hε)
  simp only [Function.comp_def] at hh
  rw [vectorSecondPartial,he,hh.fderiv,secondPartial_test c d ε hε]
  simp only [ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,traceCLM_single]
  ring

omit [DecidableEq ι] in
lemma halfContactTest_bounds (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε)
    (x : ι → ℝ) (hx : 0 ≤ trace c d x) : 0 ≤ halfContactTest c d ε x ∧ halfContactTest c d ε x ≤ ε := by
  obtain ⟨_,hlo,hhi⟩ := softAbsolute_bounds ε (trace c d x) hε
  rw [abs_of_nonneg hx] at hlo hhi
  exact ⟨sub_nonneg.mpr hlo,hhi⟩

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual vector Itô identity with the nonnegative curvature term
isolated. The stochastic integrands are precisely the original noises
multiplied by the half-contact slope and the trace coefficients. -/
theorem Data.halfContactIto (S : Data (ι := ι) m P) (c : ι → ℝ) (d ε : ℝ) (hε : 0 < ε) :
    ∃ J : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, CanonicalLocalItoSpec (hB := S.hB i) (hBa := S.hBa i) (hind := S.hind i)
        (fun t ω => (1-softAbsoluteSlope ε (trace c d (S.X t ω)))*(c i*S.K t ω i)) (J i)) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        (1/2 : ℝ)*curvatureIntegral (fun t ω => trace c d (S.X t ω))
          (fun t ω => quadratic c (S.K t ω)) (fun _ => T) ε ω =
        (∑ i, J i T ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          (1-softAbsoluteSlope ε (trace c d (S.X r.toNNReal ω)))*(c i*S.a r.toNNReal ω i)) +
        (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, (1-softAbsoluteSlope ε (trace c d (S.X t ω)))*c i ∂(S.kL i ω).measure) -
          (∫ t in Icc (0 : ℝ≥0) T, (1-softAbsoluteSlope ε (trace c d (S.X t ω)))*c i ∂(S.kU i ω).measure))) -
        (halfContactTest c d ε (S.X T ω)-halfContactTest c d ε (S.X 0 ω)) := by
  obtain ⟨J,hJs,hIto⟩ := vector_ito_C2_finiteVariation_continuous
    S.B S.hB S.filtration S.hBa S.hind S.hcross S.hjoint S.X S.a S.K S.hXa S.hXc S.ha
      S.hKa S.hKc S.kL S.kU S.hkL S.hkU S.hkL0 S.hkU0 S.hRa S.hXI
      (halfContactTest c d ε) (contDiff_halfContactTest c d ε hε)
  refine ⟨J,?_,?_⟩
  · intro i
    have he : (fun t ω => vectorPartial (halfContactTest c d ε) i (S.X t ω)*S.K t ω i) =
        (fun t ω => (1-softAbsoluteSlope ε (trace c d (S.X t ω)))*(c i*S.K t ω i)) := by
      funext t ω
      rw [partial_halfContactTest c d ε hε,mul_assoc]
    have hs : CanonicalLocalItoSpec (hB := S.hB i) (hBa := S.hBa i) (hind := S.hind i)
        (fun t ω => vectorPartial (halfContactTest c d ε) i (S.X t ω)*S.K t ω i) (J i) := hJs i
    rwa [he] at hs
  · filter_upwards [hIto,S.hXc,ae_all_iff.mpr S.hKc] with ω hi hx hk
    intro T
    have he := hi T
    simp only [partial_halfContactTest c d ε hε,secondPartial_halfContactTest c d ε hε,
      mul_assoc,neg_mul,integral_neg,Finset.sum_neg_distrib] at he
    rw [quadratic_integral_eq c d ε hε S.X S.K (fun _ => T) ω hx (continuous_pi hk)] at he
    linarith only [he]

end InterlacingDiffusions.Stochastic.LinearTraceOccupation
