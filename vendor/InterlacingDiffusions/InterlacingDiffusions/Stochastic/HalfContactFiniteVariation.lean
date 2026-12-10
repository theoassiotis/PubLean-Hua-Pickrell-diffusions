module

public import InterlacingDiffusions.Stochastic.LinearTraceOccupationMeasure
public import InterlacingDiffusions.Reflection.IntervalPushContactIntegrals

/-! The smooth one-sided contact weight recovers the original signed
finite variation carried by the contact of a nonnegative stopped gap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Smooth deficit of the signed slope of the square-root regularizer. -/
def halfContactWeight (n : ℕ) (x : ℝ) : ℝ :=
  1 - softAbsoluteSlope (1 / ((n : ℝ)+1)) x

theorem continuous_halfContactWeight (n : ℕ) : Continuous (halfContactWeight n) := by
  have hε : 0 < 1 / ((n : ℝ)+1) := by positivity
  have h (x : ℝ) : (Real.sqrt (x^2+(1 / ((n : ℝ)+1))^2)) ≠ 0 :=
    (softAbsolute_radius_pos _ x hε).ne'
  exact continuous_const.sub (continuous_id.div
    (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)) h)

theorem halfContactWeight_nonneg_le_two (n : ℕ) (x : ℝ) :
    0 ≤ halfContactWeight n x ∧ halfContactWeight n x ≤ 2 := by
  have h := abs_le.mp (softAbsoluteSlope_abs_le_one (1 / ((n : ℝ)+1)) x (by positivity))
  unfold halfContactWeight
  constructor <;> linarith [h.1,h.2]

theorem norm_halfContactWeight_le_two (n : ℕ) (x : ℝ) : ‖halfContactWeight n x‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (halfContactWeight_nonneg_le_two n x).1]
  exact (halfContactWeight_nonneg_le_two n x).2

theorem halfContactWeight_nonneg_le_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ halfContactWeight n x ∧ halfContactWeight n x ≤ 1 := by
  refine ⟨(halfContactWeight_nonneg_le_two n x).1,?_⟩
  have hs : 0 ≤ softAbsoluteSlope (1 / ((n : ℝ)+1)) x :=
    div_nonneg hx (Real.sqrt_nonneg _)
  exact sub_le_self _ hs

@[simp] theorem halfContactWeight_zero (n : ℕ) : halfContactWeight n 0 = 1 := by
  simp [halfContactWeight,softAbsoluteSlope]

theorem halfContactWeight_tendsto_zero_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => halfContactWeight n x) atTop (𝓝 0) := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hRad : Tendsto (fun n => Real.sqrt (x^2+(e n)^2)) atTop (𝓝 x) := by
    have hh := (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (he.pow 2) :
      Tendsto (fun n => x^2+(e n)^2) atTop (𝓝 (x^2+(0:ℝ)^2)))
    rw [zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq hx.le] at hh
    exact hh
  have hSlope : Tendsto (fun n => softAbsoluteSlope (e n) x) atTop (𝓝 (1:ℝ)) := by
    have hh : Tendsto (fun n => x / Real.sqrt (x^2+(e n)^2)) atTop (𝓝 (x/x)) :=
      tendsto_const_nhds.div hRad hx.ne'
    rw [div_self hx.ne'] at hh
    exact hh
  simpa only [halfContactWeight,e,sub_self] using
    (tendsto_const_nhds.sub hSlope :
      Tendsto (fun n => 1-softAbsoluteSlope (e n) x) atTop (𝓝 (1-1:ℝ)))

theorem halfContactWeight_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => halfContactWeight n x) atTop (𝓝 (if x = 0 then 1 else 0)) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa only [halfContactWeight_zero,ite_true] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  · simpa only [ite_eq_right h.ne'] using halfContactWeight_tendsto_zero_of_pos h

/-- The weight converges under any finite-variation integrand on a
measure for which the gap is nonnegative almost everywhere. -/
theorem halfContactWeight_mul_integral_tendsto
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (D A : S → ℝ) (hD : Measurable D) (hA : Integrable A μ)
    (hNonneg : ∀ᵐ r ∂μ, 0 ≤ D r) :
    Tendsto (fun n => ∫ r, halfContactWeight n (D r) * A r ∂μ) atTop
      (𝓝 (∫ r, (if D r = 0 then 1 else 0) * A r ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun r => ‖A r‖)
  · intro n
    exact (((continuous_halfContactWeight n).measurable.comp hD).aestronglyMeasurable).mul
      hA.aestronglyMeasurable
  · exact hA.norm
  · intro n
    filter_upwards [hNonneg] with r hr
    have hw := halfContactWeight_nonneg_le_one n hr
    rw [norm_mul,Real.norm_of_nonneg hw.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hw.2
  · exact hNonneg.mono fun r hr => (halfContactWeight_tendsto hr).mul_const (A r)

/-- Zero Lebesgue occupation eliminates the weighted drift through the
literal stopped horizon. -/
theorem integral_halfContactWeight_drift_tendsto_zero
    (D : ℝ≥0 → ℝ) (hD : Measurable D) (T : ℝ≥0) (A : ℝ → ℝ)
    (hA : IntegrableOn A (Ioc (0 : ℝ) (T : ℝ)) volume)
    (hNonneg : ∀ t ≤ T, 0 ≤ D t)
    (hLeb : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), D r.toNNReal ≠ 0) :
    Tendsto (fun n => ∫ r in Ioc (0 : ℝ) (T : ℝ), halfContactWeight n (D r.toNNReal) * A r)
      atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have hDOn : ∀ᵐ r ∂μ, 0 ≤ D r.toNNReal := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact hNonneg _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  have h := halfContactWeight_mul_integral_tendsto μ (fun r => D r.toNNReal) A
    (hD.comp measurable_real_toNNReal) hA hDOn
  have hZero : (∫ r, (if D r.toNNReal = 0 then 1 else 0) * A r ∂μ) = 0 := by
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hLeb] with r hr
        rw [ite_eq_right hr,zero_mul]
      _ = _ := by simp
  rwa [hZero] at h

/-- On the own Stieltjes contact measure the weight is one at every
regularization scale, so the stopped normalized push is recovered exactly. -/
theorem integral_halfContactWeight_own_stieltjes
    (D : ℝ≥0 → ℝ) (T : ℝ≥0) (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (hk0 : k 0 = 0) (hOwn : ∀ᵐ t ∂k.measure.restrict (Icc 0 T), D t = 0) (n : ℕ) :
    (∫ t in Icc 0 T, halfContactWeight n (D t) ∂k.measure) = k T := by
  have he : (fun t => halfContactWeight n (D t)) =ᵐ[k.measure.restrict (Icc 0 T)] fun _ => 1 :=
    hOwn.mono fun t ht => by
      change halfContactWeight n (D t) = 1
      rw [ht,halfContactWeight_zero]
  rw [integral_congr_ae he,setIntegral_const,Reflection.stieltjes_real_Icc_of_zero k hk hk0 T,
    smul_eq_mul,mul_one]

/-- A different Stieltjes measure with no charge on the contact set
contributes zero to the regularization limit on the stopped window. -/
theorem integral_halfContactWeight_away_stieltjes_tendsto_zero
    (D : ℝ≥0 → ℝ) (hD : Measurable D) (T : ℝ≥0) (k : StieltjesFunction ℝ≥0)
    (hNonneg : ∀ t ≤ T, 0 ≤ D t)
    (hAway : ∀ᵐ t ∂k.measure.restrict (Icc 0 T), D t ≠ 0) :
    Tendsto (fun n => ∫ t in Icc 0 T, halfContactWeight n (D t) ∂k.measure)
      atTop (𝓝 0) := by
  let μ := k.measure.restrict (Icc 0 T)
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ,StieltjesFunction.measure_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hDOn : ∀ᵐ t ∂μ, 0 ≤ D t := by
    filter_upwards [ae_restrict_mem (μ := k.measure) measurableSet_Icc] with t ht
    exact hNonneg t ht.2
  have h := halfContactWeight_mul_integral_tendsto μ D (fun _ => (1:ℝ)) hD
    (integrable_const 1) hDOn
  have hZero : (∫ t, (if D t = 0 then 1 else 0) * (1:ℝ) ∂μ) = 0 := by
    calc
      _ = ∫ _ : ℝ≥0, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hAway] with t ht
        rw [ite_eq_right ht,zero_mul]
      _ = _ := by simp
  rw [hZero] at h
  simpa only [mul_one] using h

/-- Signed finite variation of a nonnegative stopped gap recovers only
the original own contact push. The coefficients retain their original
signs, whether the own contact is an upper or a lower reflection. -/
theorem halfContactWeight_signed_finiteVariation_tendsto
    {J : Type*} [Fintype J] (D : ℝ≥0 → ℝ) (hD : Measurable D) (T : ℝ≥0) (A : ℝ → ℝ)
    (hA : IntegrableOn A (Ioc (0 : ℝ) (T : ℝ)) volume)
    (hNonneg : ∀ t ≤ T, 0 ≤ D t)
    (hLeb : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), D r.toNNReal ≠ 0)
    (k : J → StieltjesFunction ℝ≥0) (c : J → ℝ) (j₀ : J)
    (hK : Continuous (k j₀)) (hK0 : k j₀ 0 = 0)
    (hOwn : ∀ᵐ t ∂(k j₀).measure.restrict (Icc 0 T), D t = 0)
    (hAway : ∀ j ≠ j₀, ∀ᵐ t ∂(k j).measure.restrict (Icc 0 T), D t ≠ 0) :
    Tendsto (fun n =>
      (∫ r in Ioc (0 : ℝ) (T : ℝ), halfContactWeight n (D r.toNNReal) * A r) +
      ∑ j, c j * (∫ t in Icc 0 T, halfContactWeight n (D t) ∂(k j).measure))
      atTop (𝓝 (c j₀ * k j₀ T)) := by
  classical
  have hOne (j : J) : Tendsto
      (fun n => c j * (∫ t in Icc 0 T, halfContactWeight n (D t) ∂(k j).measure))
      atTop (𝓝 (if j = j₀ then c j₀ * k j₀ T else 0)) := by
    by_cases hj : j = j₀
    · subst j
      simp only [ite_true,integral_halfContactWeight_own_stieltjes D T (k j₀) hK hK0 hOwn]
      exact tendsto_const_nhds
    · simpa only [ite_eq_right hj,mul_zero] using
        (integral_halfContactWeight_away_stieltjes_tendsto_zero D hD T (k j)
          hNonneg (hAway j hj)).const_mul (c j)
  have hSum := tendsto_finsetSum Finset.univ fun j _ => hOne j
  have hDrift := integral_halfContactWeight_drift_tendsto_zero D hD T A hA hNonneg hLeb
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,zero_add] using hDrift.add hSum

/-- Coordinate form of the signed limit, with the original lower/upper
Stieltjes arrays and the exact integrands in the affine trace Itô
identity. A coordinate with zero trace coefficient requires no
contact hypothesis. -/
theorem halfContactWeight_coordinate_finiteVariation_tendsto
    {ι : Type*} [Fintype ι] (D : ℝ≥0 → ℝ) (hD : Measurable D) (T : ℝ≥0)
    (A : ι → ℝ → ℝ) (c : ι → ℝ)
    (hA : ∀ i, IntegrableOn (A i) (Ioc (0 : ℝ) (T : ℝ)) volume)
    (hNonneg : ∀ t ≤ T, 0 ≤ D t)
    (hLeb : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), D r.toNNReal ≠ 0)
    (kL kU : ι → StieltjesFunction ℝ≥0) (own : ι) (lower : Bool)
    (hK : Continuous ((if lower then kL else kU) own))
    (hK0 : (if lower then kL else kU) own 0 = 0)
    (hOwn : ∀ᵐ t ∂((if lower then kL else kU) own).measure.restrict (Icc 0 T), D t = 0)
    (hAwayL : ∀ i, c i ≠ 0 → ¬ (lower = true ∧ i = own) →
      ∀ᵐ t ∂(kL i).measure.restrict (Icc 0 T), D t ≠ 0)
    (hAwayU : ∀ i, c i ≠ 0 → ¬ (lower = false ∧ i = own) →
      ∀ᵐ t ∂(kU i).measure.restrict (Icc 0 T), D t ≠ 0) :
    Tendsto (fun n =>
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), halfContactWeight n (D r.toNNReal) * (c i * A i r)) +
      ∑ i, ((∫ t in Icc 0 T, halfContactWeight n (D t) * c i ∂(kL i).measure) -
        (∫ t in Icc 0 T, halfContactWeight n (D t) * c i ∂(kU i).measure)))
      atTop (𝓝 ((if lower then c own else -c own) * (if lower then kL else kU) own T)) := by
  classical
  have hSide (K : ι → StieltjesFunction ℝ≥0) (active : Prop)
      (hKCont : active → Continuous (K own)) (hKZero : active → K own 0 = 0)
      (hKOwn : active → ∀ᵐ t ∂(K own).measure.restrict (Icc 0 T), D t = 0)
      (hKAway : ∀ i, c i ≠ 0 → ¬ (active ∧ i = own) →
        ∀ᵐ t ∂(K i).measure.restrict (Icc 0 T), D t ≠ 0) :
      Tendsto (fun n => ∑ i, ∫ t in Icc 0 T, halfContactWeight n (D t) * c i ∂(K i).measure)
        atTop (𝓝 (if active then c own * K own T else 0)) := by
    have hi (i : ι) : Tendsto
        (fun n => ∫ t in Icc 0 T, halfContactWeight n (D t) * c i ∂(K i).measure) atTop
        (𝓝 (if active ∧ i = own then c own * K own T else 0)) := by
      by_cases hActive : active ∧ i = own
      · obtain ⟨he,hi⟩ := hActive
        subst i
        have hEq (n : ℕ) :
            (∫ t in Icc 0 T, halfContactWeight n (D t) * c own ∂(K own).measure) =
              c own * K own T := by
          rw [integral_mul_const, integral_halfContactWeight_own_stieltjes D T (K own)
            (hKCont he) (hKZero he) (hKOwn he),mul_comm]
        simpa only [hEq,he,and_true,eq_self,ite_true] using
          (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => c own * K own T) atTop (𝓝 (c own * K own T)))
      · rw [ite_eq_right hActive]
        by_cases hc : c i = 0
        · simpa only [hc,mul_zero,integral_zero] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
        · have h := (integral_halfContactWeight_away_stieltjes_tendsto_zero D hD T (K i) hNonneg
            (hKAway i hc hActive)).mul_const (c i)
          simp only [zero_mul] at h
          convert h using 1
          funext n
          rw [integral_mul_const]
    have h := tendsto_finsetSum Finset.univ fun i _ => hi i
    by_cases he : active
    · simpa only [he,true_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h
    · simpa only [he,false_and,ite_false,Finset.sum_const_zero] using h
  have hL := hSide kL (lower = true)
    (fun hl => by simpa only [hl,ite_true] using hK)
    (fun hl => by simpa only [hl,ite_true] using hK0)
    (fun hl => by simpa only [hl,ite_true] using hOwn) hAwayL
  have hU := hSide kU (lower = false)
    (fun hl => by simpa only [hl,Bool.false_eq_true,ite_false] using hK)
    (fun hl => by simpa only [hl,Bool.false_eq_true,ite_false] using hK0)
    (fun hl => by simpa only [hl,Bool.false_eq_true,ite_false] using hOwn) hAwayU
  have hDrift := tendsto_finsetSum Finset.univ fun i _ =>
    integral_halfContactWeight_drift_tendsto_zero D hD T (fun r => c i * A i r)
      ((hA i).const_mul (c i)) hNonneg hLeb
  have hBoth := hDrift.add (hL.sub hU)
  cases lower
  · simpa only [Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,zero_add,
      zero_sub,neg_mul,Finset.sum_sub_distrib] using hBoth
  · simpa only [Bool.true_eq_false,ite_false,ite_true,Finset.sum_const_zero,zero_add,
      sub_zero,Finset.sum_sub_distrib] using hBoth

end InterlacingDiffusions.Stochastic
