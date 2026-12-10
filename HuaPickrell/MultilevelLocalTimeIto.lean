module

public import HuaPickrell.MultilevelLocalTimeProfile
public import InterlacingDiffusions.Stochastic.HalfContactSlopeItoLimit

/-! Compare the smooth approximation with the upper and lower continuous
occupation windows by applying Itô to the difference of the two primitives. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
open LaguerreGeneral.Internal

namespace HuaPickrell.ContactLocalTime

/-- The continuous lower or upper approximation to the literal normalized
quadratic variation in the right occupation window. -/
def profileOccupation {Ω : Type*} (Z Q : Time → Ω → ℝ) (q : Ω → Time)
    (upper : Bool) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (q ω : ℝ),
    (profile upper n (Z r.toNNReal ω) / width n) * Q r.toNNReal ω

/-- The continuous first derivative of the difference of the window and
square-root tests. At zero their limiting slopes agree. -/
def slopeDifference (upper : Bool) (n : ℕ) (x : ℝ) : ℝ :=
  slope upper n x - halfContactWeight n x

theorem continuous_slopeDifference (upper : Bool) (n : ℕ) :
    Continuous (slopeDifference upper n) :=
  (continuous_slope upper n).sub (continuous_halfContactWeight n)

theorem norm_slopeDifference_le (upper : Bool) (n : ℕ) (x : ℝ) :
    ‖slopeDifference upper n x‖ ≤ 6 := by
  have hSlope : ‖slope upper n x‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (slope_nonneg_le_four upper n x).1]
    exact (slope_nonneg_le_four upper n x).2
  calc
    ‖slopeDifference upper n x‖ ≤ ‖slope upper n x‖ + ‖halfContactWeight n x‖ := norm_sub_le _ _
    _ ≤ 4 + 2 := add_le_add hSlope (norm_halfContactWeight_le_two n x)
    _ = 6 := by norm_num

theorem slopeDifference_tendsto (upper : Bool) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => slopeDifference upper n x) atTop (𝓝 0) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa only [slopeDifference, halfContactWeight_zero, sub_self] using
      (slope_zero_tendsto_one upper).sub_const 1
  · simpa only [slopeDifference, sub_zero] using
      (slope_tendsto_zero upper h).sub (halfContactWeight_tendsto_zero_of_pos h)

private def curvatureDifference (upper : Bool) (n : ℕ) (x : ℝ) : ℝ :=
  profile upper n x / width n - softAbsoluteCurvature (width n) x

/-- Difference of the continuous window test and the square-root contact test. -/
def differenceTest {ι : Type*} [Fintype ι] (c : ι → ℝ) (d : ℝ)
    (upper : Bool) (n : ℕ) (x : ι → ℝ) : ℝ :=
  test upper n (trace c d x) - halfContactTest c d (width n) x

private theorem contDiff_differenceTest {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (d : ℝ) (upper : Bool) (n : ℕ) : ContDiff ℝ 2 (differenceTest c d upper n) :=
  ((contDiff_test upper n).comp ((traceCLM c).contDiff.sub contDiff_const)).sub
    (contDiff_halfContactTest c d (width n) (width_pos n))

private theorem hasFDerivAt_differenceTest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (d : ℝ) (upper : Bool) (n : ℕ) (x : ι → ℝ) :
    HasFDerivAt (differenceTest c d upper n) (slopeDifference upper n (trace c d x) • traceCLM c) x := by
  let D := (traceCLM c).hasFDerivAt.sub_const d (x := x)
  have ht := (hasDerivAt_test upper n (trace c d x)).comp_hasFDerivAt x D
  have hs := (hasDerivAt_softAbsolute (width n) (trace c d x) (width_pos n)).comp_hasFDerivAt x D
  have h := ht.sub (D.sub hs)
  have he : slopeDifference upper n (trace c d x) • traceCLM c =
      slope upper n (trace c d x) • traceCLM c -
        (traceCLM c - softAbsoluteSlope (width n) (trace c d x) • traceCLM c) := by
    change (slope upper n (trace c d x) - (1 - softAbsoluteSlope (width n) (trace c d x))) • _ = _
    ext y
    simp only [smul_apply, smul_eq_mul, sub_apply]
    ring
  rw [he]
  exact h

private theorem hasDerivAt_slopeDifference (upper : Bool) (n : ℕ) (x : ℝ) :
    HasDerivAt (slopeDifference upper n) (-curvatureDifference upper n x) x := by
  have h := (hasDerivAt_slope upper n x).sub
    ((hasDerivAt_softAbsoluteSlope (width n) x (width_pos n)).const_sub 1)
  have he : -curvatureDifference upper n x =
      -(profile upper n x / width n) - -softAbsoluteCurvature (width n) x := by
    unfold curvatureDifference
    ring
  rw [he]
  exact h

private theorem partial_differenceTest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (d : ℝ) (upper : Bool) (n : ℕ) (x : ι → ℝ) (i : ι) :
    vectorPartial (differenceTest c d upper n) i x = slopeDifference upper n (trace c d x) * c i := by
  rw [vectorPartial, (hasFDerivAt_differenceTest c d upper n x).fderiv]
  simp only [smul_apply, smul_eq_mul, traceCLM_single]

private theorem secondPartial_differenceTest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (d : ℝ) (upper : Bool) (n : ℕ) (x : ι → ℝ) (i j : ι) :
    vectorSecondPartial (differenceTest c d upper n) i j x =
      -curvatureDifference upper n (trace c d x) * c i * c j := by
  have h := (hasDerivAt_slopeDifference upper n (trace c d x)).comp_hasFDerivAt x
    ((traceCLM c).hasFDerivAt.sub_const d)
  have hh := h.smul_const (traceCLM c)
  have he : fderiv ℝ (differenceTest c d upper n) =
      fun y => slopeDifference upper n (trace c d y) • traceCLM c :=
    funext fun y => (hasFDerivAt_differenceTest c d upper n y).fderiv
  simp only [Function.comp_def] at hh
  rw [vectorSecondPartial, he, hh.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, traceCLM_single]

theorem differenceTest_tendsto_zero {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (d : ℝ) (upper : Bool) (x : ι → ℝ) (hx : 0 ≤ trace c d x) :
    Tendsto (fun n => differenceTest c d upper n x) atTop (𝓝 0) := by
  have hp := squeeze_zero (fun n => (test_nonneg_le upper n hx).1)
    (fun n => (test_nonneg_le upper n hx).2) (by simpa using (edge_tendsto upper).const_mul 4)
  have hs := squeeze_zero (fun n => (halfContactTest_bounds c d _ (width_pos n) x hx).1)
    (fun n => (halfContactTest_bounds c d _ (width_pos n) x hx).2) width_tendsto
  simpa only [sub_zero, differenceTest] using hp.sub hs

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem profileDifference_quadratic (S : Data (ι := ι) m μ)
    (c : ι → ℝ) (d : ℝ) (upper : Bool) (n : ℕ) (q : Ω → Time) (ω : Ω)
    (hX : Continuous (fun t => S.X t ω)) (hK : ∀ i, Continuous (fun t => S.K t ω i)) :
    (∑ i, ∫ r in Ioc (0 : ℝ) (q ω : ℝ),
      vectorSecondPartial (differenceTest c d upper n) i i (S.X r.toNNReal ω) * S.K r.toNNReal ω i ^ 2) =
      contactOccupationApprox S c d q n ω -
        profileOccupation (fun t ω => trace c d (S.X t ω)) (fun t ω => quadratic c (S.K t ω)) q upper n ω := by
  let A := Ioc (0 : ℝ) (q ω : ℝ)
  have hi (i : ι) : IntegrableOn (fun r : ℝ =>
      vectorSecondPartial (differenceTest c d upper n) i i (S.X r.toNNReal ω) * S.K r.toNNReal ω i ^ 2) A :=
    ((((vectorSecondPartial_continuous _ (contDiff_differenceTest c d upper n) i i).comp hX).mul
      ((hK i).pow 2)).comp continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hZ : Continuous (fun r : ℝ => trace c d (S.X r.toNNReal ω)) :=
    (((traceCLM c).continuous.comp hX).sub continuous_const).comp continuous_real_toNNReal
  have hQ : Continuous (fun r : ℝ => quadratic c (S.K r.toNNReal ω)) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul ((hK i).pow 2)).comp continuous_real_toNNReal
  have hSoft : IntegrableOn (fun r : ℝ => softAbsoluteCurvature (width n)
      (trace c d (S.X r.toNNReal ω)) * quadratic c (S.K r.toNNReal ω)) A :=
    (((continuous_curvature _ (width_pos n)).comp hZ).mul hQ).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hProfile : IntegrableOn (fun r : ℝ => (profile upper n
      (trace c d (S.X r.toNNReal ω)) / width n) * quadratic c (S.K r.toNNReal ω)) A :=
    ((((continuous_profile upper n).comp hZ).div_const _).mul hQ).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  unfold contactOccupationApprox curvatureIntegral profileOccupation
  change _ = (∫ r in A, softAbsoluteCurvature (width n) (trace c d (S.X r.toNNReal ω)) *
    quadratic c (S.K r.toNNReal ω)) - ∫ r in A, (profile upper n (trace c d (S.X r.toNNReal ω)) /
      width n) * quadratic c (S.K r.toNNReal ω)
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_sub hSoft hProfile]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  simp only [secondPartial_differenceTest, curvatureDifference, quadratic, Finset.mul_sum,
    ← Finset.sum_sub_distrib, width]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The difference of the two bracket-weighted quadratic terms is the
actual Itô formula on the original diagonal Brownian basis. -/
theorem profileDifference_ito (S : Data (ι := ι) m μ) (c : ι → ℝ) (d : ℝ)
    (upper : Bool) (n : ℕ) :
    ∃ J : ι → Time → Ω → ℝ,
      (∀ i, CanonicalLocalItoSpec (hB := S.hB i) (hBa := S.hBa i) (hind := S.hind i)
        (fun t ω => slopeDifference upper n (trace c d (S.X t ω)) * (c i * S.K t ω i)) (J i)) ∧
      ∀ᵐ ω ∂μ, ∀ T : Time,
        (1/2 : ℝ) * (profileOccupation (fun t ω => trace c d (S.X t ω))
          (fun t ω => quadratic c (S.K t ω)) (fun _ => T) upper n ω -
          contactOccupationApprox S c d (fun _ => T) n ω) =
        (∑ i, J i T ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          slopeDifference upper n (trace c d (S.X r.toNNReal ω)) * (c i * S.a r.toNNReal ω i)) +
        (∑ i, ((∫ t in Icc (0 : Time) T, slopeDifference upper n (trace c d (S.X t ω)) * c i ∂(S.kL i ω).measure) -
          (∫ t in Icc (0 : Time) T, slopeDifference upper n (trace c d (S.X t ω)) * c i ∂(S.kU i ω).measure))) -
        (differenceTest c d upper n (S.X T ω) - differenceTest c d upper n (S.X 0 ω)) := by
  obtain ⟨J, hJ, hIto⟩ := vector_ito_C2_finiteVariation_continuous
    S.B S.hB S.filtration S.hBa S.hind S.hcross S.hjoint S.X S.a S.K S.hXa S.hXc S.ha
    S.hKa S.hKc S.kL S.kU S.hkL S.hkU S.hkL0 S.hkU0 S.hRa S.hXI
    (differenceTest c d upper n) (contDiff_differenceTest c d upper n)
  refine ⟨J, ?_, ?_⟩
  · intro i
    have hs : CanonicalLocalItoSpec (hB := S.hB i) (hBa := S.hBa i) (hind := S.hind i)
        (fun t ω => vectorPartial (differenceTest c d upper n) i (S.X t ω) * S.K t ω i) (J i) := hJ i
    simpa only [partial_differenceTest, mul_assoc] using hs
  · filter_upwards [hIto, S.hXc, ae_all_iff.mpr S.hKc] with ω hi hx hk
    intro T
    have h := hi T
    rw [profileDifference_quadratic S c d upper n (fun _ => T) ω hx hk] at h
    simp only [partial_differenceTest, mul_assoc] at h
    linarith only [h]

end HuaPickrell.ContactLocalTime
