module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeWeakHeat
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A genuine reversible transition eigenrelation gives the integrated
generator identity against bounded Dynkin tests. The eigenfunction need
only be integrable and need not belong to a supplied generator domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology Interval ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

set_option maxHeartbeats 950000 in
/-- Reversibility and the actual time-one Dynkin identity move the
generator onto an integrable transition eigenfunction in the pairing.
The bounded test may have nonzero limits at the state-space endpoints. -/
theorem reversible_eigenfunction_pairing_of_dynkin
    (μ : Measure ℝ) [SigmaFinite μ] (K : Kernel (ℝ × ℝ≥0) ℝ)
    (hMass : ∀ q, K q univ ≤ 1)
    (hRev : ∀ t, Measure.map Prod.swap (μ ⊗ₘ scalarTimeSliceKernel K t) =
      μ ⊗ₘ scalarTimeSliceKernel K t)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφi : Integrable φ μ) (rate : ℝ)
    (hEig : ∀ t : ℝ≥0, (fun x => ∫ y, φ y ∂K (x,t)) =ᵐ[μ]
      fun x => Real.exp (-rate*(t:ℝ)) * φ x)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (C D : ℝ≥0) (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D)
    (hDynkin : ∀ᵐ x ∂μ,
      (∫ y, f y ∂K (x,1)) - f x =
        ∫ r in Ioc (0 : ℝ) 1, ∫ y, g y ∂K (x,r.toNNReal)) :
    (∫ x, φ x * g x ∂μ) = -rate * ∫ x, φ x * f x ∂μ := by
  let A (u : ℝ → ℝ) (s : ℝ≥0) (x : ℝ) := ∫ y, u y ∂K (x,s)
  let κ := scalarTimeSliceKernel K
  let : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, hMass⟩⟩
  let (s : ℝ≥0) : IsFiniteKernel (κ s) :=
    ⟨⟨1,ENNReal.one_lt_top,fun x => hMass (x,s)⟩⟩
  let w (r : ℝ) := Real.exp (-rate*r)
  let pair (u : ℝ → ℝ) := ∫ x, φ x * u x ∂μ
  have hSwap (u : ℝ → ℝ) (hu : Measurable u) (B : ℝ≥0) (hB : ∀ x, ‖u x‖ ≤ B)
      (s : ℝ≥0) : (∫ x, φ x * A u s x ∂μ) = w s * pair u := by
    have h := reversibleKernel_integral_product μ (κ s) (fun x => hMass (x,s))
      (hRev s) φ u hφ hφi hu B B.coe_nonneg hB
    change (∫ x, φ x * A u s x ∂μ) = ∫ y, A φ s y * u y ∂μ at h
    rw [h, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hEig s] with x hx
    change A φ s x = w s * φ x at hx
    change A φ s x * u x = w s * (φ x * u x)
    rw [hx]
    ring
  have hMeas (u : ℝ → ℝ) (hu : Measurable u) (s : ℝ≥0) : Measurable (A u s) :=
    hu.stronglyMeasurable.integral_kernel.measurable.comp (measurable_id.prodMk measurable_const)
  have hFa : Integrable (fun x => φ x * A f 1 x) μ :=
    hφi.mul_bdd (hMeas f hf 1).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_integral_subprobability_le (K (x,1))
        (hMass (x,1)) C.coe_nonneg hC)
  have hF : Integrable (fun x => φ x * f x) μ :=
    hφi.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hC)
  let ρ := volume.restrict (Ioc (0 : ℝ) 1)
  let : IsFiniteMeasure ρ :=
    ⟨by dsimp only [ρ]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let V (r x : ℝ) := φ x * A g r.toNNReal x
  have hmV : Measurable (uncurry V) := by
    apply (hφ.comp measurable_snd).mul
    exact hg.stronglyMeasurable.integral_kernel.measurable.comp
      (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))
  have hiV : Integrable (uncurry V) (ρ.prod μ) := by
    refine ((integrable_const (1:ℝ) (μ := ρ)).mul_prod (hφi.norm.const_mul (D : ℝ))).mono'
      hmV.aestronglyMeasurable ?_
    exact Eventually.of_forall fun q => by
      change ‖φ q.2 * A g q.1.toNNReal q.2‖ ≤ 1 * ((D : ℝ) * ‖φ q.2‖)
      rw [norm_mul,one_mul,mul_comm (D : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_subprobability_le (K (q.2,q.1.toNNReal))
          (hMass (q.2,q.1.toNNReal)) D.coe_nonneg hD) (norm_nonneg _)
  have hTime :
      w 1 * pair f - pair f = (∫ r in Ioc (0 : ℝ) 1, w r) * pair g := by
    calc
      _ = (∫ x, φ x * A f 1 x ∂μ) - ∫ x, φ x * f x ∂μ := by
        rw [hSwap f hf C hC 1,NNReal.coe_one]
      _ = ∫ x, φ x * (A f 1 x - f x) ∂μ := by
        rw [← integral_sub hFa hF]
        simp only [mul_sub]
      _ = ∫ x, (∫ r, V r x ∂ρ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hDynkin] with x hx
        change A f 1 x - f x = ∫ r, A g r.toNNReal x ∂ρ at hx
        rw [hx]
        simp only [V, integral_const_mul]
      _ = ∫ r in Ioc (0 : ℝ) 1, ∫ x, V r x ∂μ := (integral_integral_swap hiV).symm
      _ = ∫ r in Ioc (0 : ℝ) 1, w r * pair g := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        change (∫ x, φ x * A g r.toNNReal x ∂μ) = _
        rw [hSwap g hg D hD, Real.coe_toNNReal r hr.1.le]
      _ = _ := integral_mul_const _ _
  let J := ∫ r in Ioc (0 : ℝ) 1, w r
  have hContinuous : Continuous w := by unfold w; fun_prop
  have hPos : 0 < J := by
    change 0 < ∫ r in Ioc (0 : ℝ) 1, w r
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_pos zero_lt_one hContinuous.continuousOn
      (fun x _ => (Real.exp_pos (-rate*x)).le) ⟨1,⟨zero_le_one,le_rfl⟩,Real.exp_pos _⟩
  have hExp : -rate * J = w 1 - 1 := by
    have hDeriv (r : ℝ) : HasDerivAt w (-rate * w r) r := by
      have h := ((hasDerivAt_id r).const_mul (-rate)).exp
      simpa only [w, id_eq, mul_one, mul_comm] using h
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hDeriv r)
      ((continuous_const.mul hContinuous).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul] at h
    change -rate * J = w 1 - w 0 at h
    simpa [w] using h
  have hEq : J * (-rate * pair f) = J * pair g := calc
    _ = (-rate * J) * pair f := by ring
    _ = J * pair g := by rw [hExp]; linarith only [hTime]
  exact (mul_left_cancel₀ hPos.ne' hEq).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
