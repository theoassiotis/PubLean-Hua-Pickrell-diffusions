module

public import HuaPickrell.SDE
public import InterlacingDiffusions.Stochastic.LinearTraceOwnPushCurvature
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationUncappedVariation
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationFaces
public import LaguerreEvolution.Internal.ContinuousProcessLimits
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

                                                                     

                                                                       
                                                                           
                                                                         
                                                                      
                                                                           

                                             
                                         
  

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
open LaguerreGeneral.Internal

namespace HuaPickrell

/-- The even curvature kernel has unit mass on the occupied half-line.
This is the normalization for one-sided occupation of a nonnegative gap. -/
theorem softAbsoluteCurvature_integral_pos (ε : ℝ) (hε : 0 < ε) :
    (∫ x in Ioi (0 : ℝ), softAbsoluteCurvature ε x) = 1 := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hr : Tendsto (fun x : ℝ => 1 + (ε / x) ^ 2) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add ((hinv.const_mul ε).pow 2)
  have hs : Tendsto (fun x : ℝ => Real.sqrt (1 + (ε / x) ^ 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hr)
  have ht : Tendsto (fun x : ℝ => (Real.sqrt (1 + (ε / x) ^ 2))⁻¹) atTop (𝓝 1) := by
    simpa using hs.inv₀ one_ne_zero
  have he : (fun x : ℝ => (Real.sqrt (1 + (ε / x) ^ 2))⁻¹) =ᶠ[atTop] softAbsoluteSlope ε := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hrw : x ^ 2 + ε ^ 2 = x ^ 2 * (1 + (ε / x) ^ 2) := by
      field_simp [hx.ne']
    rw [softAbsoluteSlope, hrw, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    rw [div_mul_eq_div_div, div_self hx.ne', one_div]
  simpa [softAbsoluteSlope] using integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (0 : ℝ)) (fun x _ => hasDerivAt_softAbsoluteSlope ε x hε)
    (fun x _ => softAbsoluteCurvature_nonneg ε x) (ht.congr' he)

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The smooth one-sided occupation approximation of a nonnegative affine
gap, weighted by its actual original-driver quadratic variation. -/
def contactOccupationApprox (S : Data (ι := ι) m μ)
    (c : ι → ℝ) (d : ℝ) (q : Ω → Time) (n : ℕ) (ω : Ω) : ℝ :=
  curvatureIntegral (fun t ω => trace c d (S.X t ω))
    (fun t ω => quadratic c (S.K t ω)) q (1 / (n+1 : ℝ)) ω

omit [DecidableEq ι] in
/-- Reversing the gap preserves the exact smooth occupation approximation.
This connects the nonpositive upper gap printed in (15) to its nonnegative
orientation. The occupied sides are interchanged and the even curvature
preserves the occupation normalization. -/
theorem contactOccupationApprox_neg (S : Data (ι := ι) m μ)
    (c : ι → ℝ) (d : ℝ) (q : Ω → Time) (n : ℕ) (ω : Ω) :
    contactOccupationApprox S (-c) (-d) q n ω = contactOccupationApprox S c d q n ω := by
  have ht (x : ι → ℝ) : trace (-c) (-d) x = -trace c d x := by
    simp only [trace, traceCLM_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    ring
  have hQ (x : ι → ℝ) : quadratic (-c) x = quadratic c x := by
    simp only [quadratic, Pi.neg_apply, neg_sq]
  unfold contactOccupationApprox curvatureIntegral
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  dsimp only
  rw [ht, hQ]
  simp only [softAbsoluteCurvature, neg_sq]

/-- The chosen original regulator is carried by the zero gap; every other
regulator contributing to that gap gives no mass to its zero set. -/
def HasIsolatedContact (S : Data (ι := ι) m μ) (c : ι → ℝ) (d : ℝ)
    (q : Ω → Time) (i : ι) (lower : Bool) : Prop :=
  ∀ᵐ ω ∂μ,
    (∀ᵐ t ∂((if lower then S.kL else S.kU) i ω).measure.restrict (Icc 0 (q ω)),
      trace c d (S.X t ω) = 0) ∧
    (∀ j, c j ≠ 0 → ¬ (lower = true ∧ j = i) →
      ∀ᵐ t ∂(S.kL j ω).measure.restrict (Icc 0 (q ω)), trace c d (S.X t ω) ≠ 0) ∧
    (∀ j, c j ≠ 0 → ¬ (lower = false ∧ j = i) →
      ∀ᵐ t ∂(S.kU j ω).measure.restrict (Icc 0 (q ω)), trace c d (S.X t ω) ≠ 0)

/-- The gap is coordinate minus lower wall, or upper wall minus coordinate. -/
def orientedGapCoefficients (lower : Bool) (i j : ι) : ι → ℝ :=
  if lower then differenceCoefficients i j else differenceCoefficients j i

theorem orientedGapCoefficients_trace (lower : Bool) (i j : ι) (x : ι → ℝ) :
    trace (orientedGapCoefficients lower i j) 0 x =
      if lower then x i - x j else x j - x i := by
  cases lower <;> simp only [orientedGapCoefficients, Bool.false_eq_true,
    ite_false, ite_true, difference_trace]

omit [Fintype ι] in
theorem orientedGapCoefficients_own (lower : Bool) (i j : ι) (hij : i ≠ j) :
    (if lower then orientedGapCoefficients lower i j i else
      -orientedGapCoefficients lower i j i) = 1 := by
  cases lower <;> simp [orientedGapCoefficients, differenceCoefficients, hij]

/-- Both original noises enter the moving-gap bracket, with no missing
factor of two and no replacement of the moving wall by a fixed wall. -/
theorem orientedGapCoefficients_hp_quadratic (lower : Bool) (i j : ι) (hij : i ≠ j)
    (x : ι → ℝ) :
    quadratic (orientedGapCoefficients lower i j) (fun k => sigma (x k)) =
      2 * (1 + x i ^ 2) + 2 * (1 + x j ^ 2) := by
  have ha (k : ι) : 0 ≤ a (x k) := by unfold a; positivity
  simp only [sigma]
  cases lower
  · rw [orientedGapCoefficients, ite_eq_right (by decide : false ≠ true),
      difference_sqrt_quadratic j i hij.symm (fun k => a (x k)) (ha j) (ha i)]
    simp only [a]
    ring
  · rw [orientedGapCoefficients, ite_eq_left rfl,
      difference_sqrt_quadratic i j hij (fun k => a (x k)) (ha i) (ha j)]
    simp only [a]

theorem orientedGapCoefficients_hp_quadratic_ge_four
    (lower : Bool) (i j : ι) (hij : i ≠ j) (x : ι → ℝ) :
    4 ≤ quadratic (orientedGapCoefficients lower i j) (fun k => sigma (x k)) := by
  rw [orientedGapCoefficients_hp_quadratic lower i j hij]
  nlinarith only [sq_nonneg (x i), sq_nonneg (x j)]

/-- In the raw adjacent coupling the wall coordinate has no reflection.
The opposite push of the upper coordinate either vanishes or acts only
at a distinct wall. These are the only pushes that enter the contact gap. -/
theorem hasIsolatedContact_of_unreflected_wall
    (S : Data (ι := ι) m μ) (q : Ω → Time) (i j : ι) (lower : Bool)
    (h : ∀ᵐ ω ∂μ,
      ((S.kL j ω).measure.restrict (Icc 0 (q ω)) = 0) ∧
      ((S.kU j ω).measure.restrict (Icc 0 (q ω)) = 0) ∧
      (∀ᵐ t ∂((if lower then S.kL else S.kU) i ω).measure.restrict (Icc 0 (q ω)),
        S.X t ω i = S.X t ω j) ∧
      (∀ᵐ t ∂((if lower then S.kU else S.kL) i ω).measure.restrict (Icc 0 (q ω)),
        S.X t ω i ≠ S.X t ω j)) :
    HasIsolatedContact S (orientedGapCoefficients lower i j) 0 q i lower := by
  have hsparse (k : ι) (hk : orientedGapCoefficients lower i j k ≠ 0) : k = i ∨ k = j := by
    by_contra! hne
    cases lower <;> simp [orientedGapCoefficients, differenceCoefficients, hne.1, hne.2] at hk
  have htrace (x : ι → ℝ) : trace (orientedGapCoefficients lower i j) 0 x = 0 ↔ x i = x j := by
    rw [orientedGapCoefficients_trace]
    cases lower <;> simp [sub_eq_zero, eq_comm]
  filter_upwards [h] with ω hω
  obtain ⟨hL, hU, hOwn, hOpposite⟩ := hω
  have hOther := hOpposite.mono (fun t ht => mt (htrace (S.X t ω)).mp ht)
  refine ⟨hOwn.mono (fun t ht => (htrace (S.X t ω)).mpr ht), ?_, ?_⟩
  · intro k hk hnot
    rcases hsparse k hk with rfl | rfl
    · have hside : lower = false := Bool.eq_false_iff.mpr (fun he => hnot ⟨he, rfl⟩)
      simpa [hside] using hOther
    · simp [hL]
  · intro k hk hnot
    rcases hsparse k hk with rfl | rfl
    · have hside : lower = true := by
        cases lower with
        | false => exact (hnot ⟨rfl, rfl⟩).elim
        | true => rfl
      simpa [hside] using hOther
    · simp [hU]

private theorem twice_tendstoInMeasure {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (h : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure μ (fun n ω => 2 * f n ω) atTop (fun ω => 2 * g ω) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).const_mul 2)).2
  intro ns hns
  obtain ⟨ms, hms, hlim⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms, hms, hlim.mono fun ω hω => hω.const_mul 2⟩

/-- At a bounded stop, a nonnegative zero-occupation gap with one isolated
supported push has smooth occupation limit equal to twice that original
push. The orientation condition gives the exact plus sign for both faces. -/
theorem contactOccupationApprox_tendsto_twice_push
    (S : Data (ι := ι) m μ) (c : ι → ℝ) (d : ℝ) (T : Time) (q : Ω → Time)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop Time)))
    (hT : ∀ᵐ ω ∂μ, q ω ≤ T)
    (hNonneg : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, 0 ≤ trace c d (S.X t ω))
    (hOccupation : ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (q ω : ℝ)),
      trace c d (S.X r.toNNReal ω) ≠ 0)
    (i : ι) (lower : Bool) (hOrientation : (if lower then c i else -c i) = 1)
    (hContact : HasIsolatedContact S c d q i lower) :
    TendstoInMeasure μ (contactOccupationApprox S c d q) atTop
      (fun ω => 2 * ((if lower then S.kL else S.kU) i ω) (q ω)) := by
  have h := S.curvature_tendsto_selectedPush c d T q hq hT hNonneg hOccupation i lower hContact
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun ω => (1/2 : ℝ) * contactOccupationApprox S c d q n ω) μ :=
    (S.curvatureIntegral_aestronglyMeasurable c d q hq (1 / (n+1 : ℝ))
      (by positivity)).const_mul (1/2 : ℝ)
  have hh := twice_tendstoInMeasure hm h
  change TendstoInMeasure μ (fun (n : ℕ) (ω : Ω) => curvatureIntegral
    (fun t ω => trace c d (S.X t ω)) (fun t ω => quadratic c (S.K t ω))
      q (1 / (n+1 : ℝ)) ω) atTop _
  simpa only [hOrientation, one_mul, ← mul_assoc, show (2 : ℝ) * (1/2) = 1 by norm_num,
    contactOccupationApprox] using hh

/-- Compact positive quadratic variation on contact supplies the zero
occupation premise. No fixed-time atomlessness or local-time identity is
assumed. The variation cap is only on this stopped prefix. -/
theorem contactOccupationApprox_tendsto_twice_push_of_compact_bounds
    (S : Data (ι := ι) m μ) (c : ι → ℝ) (d : ℝ) (T : Time) (q : Ω → Time)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop Time)))
    (hT : ∀ ω, q ω ≤ T) (C : ι → ℝ≥0) (R D V : ℝ≥0)
    (hK : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, ∀ i, ‖S.K t ω i‖ ≤ (C i : ℝ))
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, |trace c d (S.X t ω)| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂μ, (∑ i, ∫ r in Ioc (0 : ℝ) (q ω : ℝ),
      |c i * S.a r.toNNReal ω i|) ≤ (D : ℝ))
    (hV : ∀ᵐ ω ∂μ, (∑ i, |c i| * ((S.kL i ω (q ω) - S.kL i ω 0) +
      (S.kU i ω (q ω) - S.kU i ω 0))) ≤ (V : ℝ))
    (hpos : ∀ᵐ ω ∂μ, ∀ t ≤ q ω,
      trace c d (S.X t ω) = 0 → 0 < quadratic c (S.K t ω))
    (hNonneg : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, 0 ≤ trace c d (S.X t ω))
    (i : ι) (lower : Bool) (hOrientation : (if lower then c i else -c i) = 1)
    (hContact : HasIsolatedContact S c d q i lower) :
    TendstoInMeasure μ (contactOccupationApprox S c d q) atTop
      (fun ω => 2 * ((if lower then S.kL else S.kU) i ω) (q ω)) := by
  apply contactOccupationApprox_tendsto_twice_push S c d T q hq
    (Eventually.of_forall hT) hNonneg _ i lower hOrientation hContact
  exact ae_trace_ne_zero S c d q hq T hT C R D V hK hR hD hV hpos

/-- The same normalization needs no numerical regulator-variation cap:
an adapted continuous finite-variation bound suffices by localization. -/
theorem contactOccupationApprox_tendsto_twice_push_of_finiteVariation
    (S : Data (ι := ι) m μ)
    (hNull : ∀ N : Set Ω, MeasurableSet N → μ N = 0 → MeasurableSet[S.filtration 0] N)
    (c : ι → ℝ) (d : ℝ) (T : Time) (q : Ω → Time)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop Time)))
    (hT : ∀ ω, q ω ≤ T) (C : ι → ℝ≥0) (R D : ℝ≥0)
    (hK : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, ∀ i, ‖S.K t ω i‖ ≤ (C i : ℝ))
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, |trace c d (S.X t ω)| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂μ, ∀ t ≤ q ω,
      (∑ i, ∫ r in Ioc (0 : ℝ) (t : ℝ), |c i * S.a r.toNNReal ω i|) ≤ (D : ℝ))
    (V : Time → Ω → ℝ) (hVa : StronglyAdapted S.filtration V)
    (hVc : ∀ᵐ ω ∂μ, Continuous (fun t => V t ω)) (hV₀ : ∀ᵐ ω ∂μ, V 0 ω ≤ 0)
    (hV : ∀ᵐ ω ∂μ, ∀ t ≤ q ω,
      (∑ i, |c i| * ((S.kL i ω t - S.kL i ω 0) + (S.kU i ω t - S.kU i ω 0))) ≤ V t ω)
    (hpos : ∀ᵐ ω ∂μ, ∀ t ≤ q ω,
      trace c d (S.X t ω) = 0 → 0 < quadratic c (S.K t ω))
    (hNonneg : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, 0 ≤ trace c d (S.X t ω))
    (i : ι) (lower : Bool) (hOrientation : (if lower then c i else -c i) = 1)
    (hContact : HasIsolatedContact S c d q i lower) :
    TendstoInMeasure μ (contactOccupationApprox S c d q) atTop
      (fun ω => 2 * ((if lower then S.kL else S.kU) i ω) (q ω)) := by
  apply contactOccupationApprox_tendsto_twice_push S c d T q hq
    (Eventually.of_forall hT) hNonneg _ i lower hOrientation hContact
  exact S.ae_trace_ne_zero_of_finiteVariation hNull c d q hq T hT C R D hK hR hD
    V hVa hVc hV₀ hV hpos

/-- The HP moving-gap specialization. Its bracket includes the noises of
both physical coordinates and is at least four, so positive covariation
on the contact face is proved rather than assumed. -/
theorem hp_gap_occupation_tendsto_twice_push_of_compact_bounds
    (S : Data (ι := ι) m μ) (T : Time) (q : Ω → Time)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop Time)))
    (hT : ∀ ω, q ω ≤ T) (C : ι → ℝ≥0) (R D V : ℝ≥0)
    (i j : ι) (hij : i ≠ j) (lower : Bool)
    (hNoise : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, ∀ k, S.K t ω k = sigma (S.X t ω k))
    (hK : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, ∀ k, ‖S.K t ω k‖ ≤ (C k : ℝ))
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ q ω,
      |trace (orientedGapCoefficients lower i j) 0 (S.X t ω)| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂μ, (∑ k, ∫ r in Ioc (0 : ℝ) (q ω : ℝ),
      |orientedGapCoefficients lower i j k * S.a r.toNNReal ω k|) ≤ (D : ℝ))
    (hV : ∀ᵐ ω ∂μ, (∑ k, |orientedGapCoefficients lower i j k| *
      ((S.kL k ω (q ω) - S.kL k ω 0) + (S.kU k ω (q ω) - S.kU k ω 0))) ≤ (V : ℝ))
    (hNonneg : ∀ᵐ ω ∂μ, ∀ t ≤ q ω,
      0 ≤ trace (orientedGapCoefficients lower i j) 0 (S.X t ω))
    (hContact : HasIsolatedContact S (orientedGapCoefficients lower i j) 0 q i lower) :
    TendstoInMeasure μ (contactOccupationApprox S (orientedGapCoefficients lower i j) 0 q)
      atTop (fun ω => 2 * ((if lower then S.kL else S.kU) i ω) (q ω)) := by
  apply contactOccupationApprox_tendsto_twice_push_of_compact_bounds S
    (orientedGapCoefficients lower i j) 0 T q hq hT C R D V hK hR hD hV _
    hNonneg i lower (orientedGapCoefficients_own lower i j hij) hContact
  filter_upwards [hNoise] with ω hω t ht _
  rw [show S.K t ω = fun k => sigma (S.X t ω k) from funext (hω t ht)]
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    (orientedGapCoefficients_hp_quadratic_ge_four lower i j hij (S.X t ω))

omit [DecidableEq ι] in
/-- An independently supplied one-sided local-time process characterized by
this occupation approximation equals twice the original regulator. This
uses uniqueness of the occupation limit and does not define local time by
renaming the regulator. -/
theorem twice_push_eq_of_contactOccupationApprox_limit
    (S : Data (ι := ι) m μ) (c : ι → ℝ) (d : ℝ) (q : Ω → Time)
    (i : ι) (lower : Bool) (L : Ω → ℝ)
    (hPush : TendstoInMeasure μ (contactOccupationApprox S c d q) atTop
      (fun ω => 2 * ((if lower then S.kL else S.kU) i ω) (q ω)))
    (hL : TendstoInMeasure μ (contactOccupationApprox S c d q) atTop L) :
    (fun ω => 2 * ((if lower then S.kL else S.kU) i ω) (q ω)) =ᵐ[μ] L :=
  tendstoInMeasure_ae_unique hPush hL

omit [DecidableEq ι] in
/-- The literal half-local-time coefficient in (15), once the one-sided
local time has independently been characterized by this occupation limit. -/
theorem push_eq_half_of_contactOccupationApprox_limit
    (S : Data (ι := ι) m μ) (c : ι → ℝ) (d : ℝ) (q : Ω → Time)
    (i : ι) (lower : Bool) (L : Ω → ℝ)
    (hPush : TendstoInMeasure μ (contactOccupationApprox S c d q) atTop
      (fun ω => 2 * ((if lower then S.kL else S.kU) i ω) (q ω)))
    (hL : TendstoInMeasure μ (contactOccupationApprox S c d q) atTop L) :
    (fun ω => ((if lower then S.kL else S.kU) i ω) (q ω)) =ᵐ[μ]
      fun ω => (1/2 : ℝ) * L ω := by
  filter_upwards [twice_push_eq_of_contactOccupationApprox_limit S c d q i lower L hPush hL]
    with ω hω
  linarith only [hω]

omit [DecidableEq ι] in
/-- Fixed-horizon occupation characterizations determine the whole
continuous half-local-time normalization on one event for all times. -/
theorem push_eq_half_continuous_occupationLimit
    (S : Data (ι := ι) m μ) (c : ι → ℝ) (d : ℝ)
    (i : ι) (lower : Bool) (L : Time → Ω → ℝ)
    (hLC : ∀ᵐ ω ∂μ, Continuous (fun t => L t ω))
    (hPush : ∀ T : Time,
      TendstoInMeasure μ (contactOccupationApprox S c d (fun _ => T)) atTop
        (fun ω => 2 * ((if lower then S.kL else S.kU) i ω) T))
    (hL : ∀ T : Time,
      TendstoInMeasure μ (contactOccupationApprox S c d (fun _ => T)) atTop (L T)) :
    ∀ᵐ ω ∂μ, ∀ T : Time,
      ((if lower then S.kL else S.kU) i ω) T = (1/2 : ℝ) * L T ω := by
  have hkC : ∀ᵐ ω ∂μ, Continuous ((if lower then S.kL else S.kU) i ω) := by
    cases lower
    · exact S.hkU i
    · exact S.hkL i
  exact LaguerreGeneral.Internal.continuous_process_indistinguishable
    (fun t ω => ((if lower then S.kL else S.kU) i ω) t)
    (fun t ω => (1/2 : ℝ) * L t ω) hkC
    (hLC.mono fun _ hc => continuous_const.mul hc)
    (fun T => push_eq_half_of_contactOccupationApprox_limit S c d (fun _ => T)
      i lower (L T) (hPush T) (hL T))

end HuaPickrell
