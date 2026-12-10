module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The weak generator identity for a positive eigenfunction of an
actual reversible kernel. Local test integrability suffices even when
the eigenfunction is unbounded globally. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Interval

namespace InterlacingDiffusions.Stochastic

variable {S : Type*} [MeasurableSpace S]

private theorem integrable_and_integral_of_positive_kernel_eigen
    (Q : Measure S) (h : S → ℝ) (hm : Measurable h) (hp : ∀ x, 0 ≤ h x)
    {e v : ℝ} (he0 : 0 ≤ e) (hv : 0 ≤ v)
    (he : ∫⁻ y, ENNReal.ofReal (h y) ∂Q = ENNReal.ofReal (e*v)) :
    Integrable h Q ∧ (∫ y, h y ∂Q) = e*v := by
  refine ⟨?_,?_⟩
  · have hi := integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp hm).aemeasurable (he.trans_ne ENNReal.ofReal_ne_top)
    exact hi.congr (ae_of_all _ fun y => ENNReal.toReal_ofReal (hp y))
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hm.aestronglyMeasurable,
      he,ENNReal.toReal_ofReal (mul_nonneg he0 hv)]

/-- The weighted action on a locally integrable test, by reversibility
and the literal positive eigenrelation. The companion absolute norm
bound permits time integration on finite intervals. -/
theorem reversibleKernel_weighted_test
    (m : Measure S) [SFinite m] (K : Kernel S S) [IsSFiniteKernel K]
    (rev : Measure.map Prod.swap (m ⊗ₘ K) = m ⊗ₘ K)
    (h g : S → ℝ) (hm : Measurable h) (hp : ∀ x, 0 ≤ h x) (gm : Measurable g)
    (hg : Integrable (fun x => h x*g x) m) (e : ℝ) (he0 : 0 ≤ e)
    (he : ∀ x, ∫⁻ y, ENNReal.ofReal (h y) ∂K x = ENNReal.ofReal (e*h x)) :
    Integrable (fun x => h x * ∫ y, g y ∂K x) m ∧
    (∫ x, h x * (∫ y, g y ∂K x) ∂m) = e * ∫ x, h x*g x ∂m ∧
    (∫ x, ‖h x * (∫ y, g y ∂K x)‖ ∂m) ≤ e * ∫ x, ‖h x*g x‖ ∂m := by
  let W (z : S × S) := g z.1*h z.2
  have hWm : Measurable W := (gm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hEig (x : S) := integrable_and_integral_of_positive_kernel_eigen
    (K x) h hm hp he0 (hp x) (he x)
  have hNorm (x : S) : (∫ y, ‖W (x,y)‖ ∂K x) = e*‖h x*g x‖ := by
    simp only [W,norm_mul,Real.norm_of_nonneg (hp _),integral_const_mul,(hEig x).2]
    ring
  have hW : Integrable W (m ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hWm.aestronglyMeasurable).mpr
    exact ⟨ae_of_all _ fun x => ((hEig x).1).const_mul (g x),
      (hg.norm.const_mul e).congr (ae_of_all _ fun x => (hNorm x).symm)⟩
  have hSwapW : Integrable (W ∘ Prod.swap) (m ⊗ₘ K) := by
    apply (integrable_map_measure hWm.aestronglyMeasurable measurable_swap.aemeasurable).mp
    rw [rev]
    exact hW
  have hBoundInt : Integrable (fun x => ∫ y, ‖(W ∘ Prod.swap) (x,y)‖ ∂K x) m :=
    ((Measure.integrable_compProd_iff (hWm.comp measurable_swap).aestronglyMeasurable).mp hSwapW).2
  have hRead (x y : S) : (W ∘ Prod.swap) (x,y) = h x*g y := mul_comm _ _
  have hBound (x : S) : ‖h x * ∫ y, g y ∂K x‖ ≤ ∫ y, ‖(W ∘ Prod.swap) (x,y)‖ ∂K x := by
    simp_rw [hRead,← integral_const_mul]
    exact norm_integral_le_integral_norm (μ := K x) _
  have hF : Integrable (fun x => h x * ∫ y, g y ∂K x) m :=
    hBoundInt.mono' (hm.mul gm.stronglyMeasurable.integral_kernel.measurable).aestronglyMeasurable
      (ae_of_all _ hBound)
  refine ⟨hF,?_,?_⟩
  · have hs : (∫ z, W z ∂m ⊗ₘ K) = ∫ z, W (Prod.swap z) ∂m ⊗ₘ K := by
      rw [← integral_map measurable_swap.aemeasurable hWm.aestronglyMeasurable,rev]
    change (∫ z, W z ∂m ⊗ₘ K) = ∫ z, (W ∘ Prod.swap) z ∂m ⊗ₘ K at hs
    rw [Measure.integral_compProd hW,Measure.integral_compProd hSwapW] at hs
    calc
      _ = ∫ x, (∫ y, (W ∘ Prod.swap) (x,y) ∂K x) ∂m := by
        simp_rw [hRead,integral_const_mul]
      _ = ∫ x, (∫ y, W (x,y) ∂K x) ∂m := hs.symm
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [W,integral_const_mul,(hEig x).2]
        ring
  · calc
      _ ≤ ∫ x, (∫ y, ‖(W ∘ Prod.swap) (x,y)‖ ∂K x) ∂m :=
        integral_mono hF.norm hBoundInt hBound
      _ = ∫ z, ‖(W ∘ Prod.swap) z‖ ∂m ⊗ₘ K := (Measure.integral_compProd hSwapW.norm).symm
      _ = ∫ z, ‖W z‖ ∂m ⊗ₘ K := by
        change (∫ z, ‖W (Prod.swap z)‖ ∂m ⊗ₘ K) = _
        rw [← integral_map measurable_swap.aemeasurable hWm.norm.aestronglyMeasurable,rev]
      _ = ∫ x, (∫ y, ‖W (x,y)‖ ∂K x) ∂m := Measure.integral_compProd hW.norm
      _ = _ := by simp only [hNorm,integral_const_mul]

/-- Finite-time Dynkin for a compact test and detailed balance of a
positive kernel eigenfunction give the weak generator identity. -/
theorem weak_generator_identity_of_reversible_eigen
    (m : Measure S) [SFinite m] (K : ℝ≥0 → Kernel S S) [∀ t, IsSFiniteKernel (K t)]
    (hRev : ∀ t, Measure.map Prod.swap (m ⊗ₘ K t) = m ⊗ₘ K t)
    (h f g : S → ℝ) (hHm : Measurable h) (hHp : ∀ x, 0 ≤ h x)
    (hFm : Measurable f) (hGm : Measurable g)
    (hF : Integrable (fun x => h x*f x) m) (hG : Integrable (fun x => h x*g x) m)
    (rate : ℝ)
    (hEigen : ∀ t x, ∫⁻ y, ENNReal.ofReal (h y) ∂K t x =
      ENNReal.ofReal (Real.exp (rate*(t : ℝ))*h x))
    (hAction : Measurable (fun p : ℝ × S => ∫ y, g y ∂K p.1.toNNReal p.2))
    (hDynkin : ∀ x, (∫ y, f y ∂K 1 x)-f x =
      ∫ t in Ioc (0 : ℝ) 1, ∫ y, g y ∂K t.toNNReal x) :
    (∫ x, h x*g x ∂m) = rate * (∫ x, h x*f x ∂m) := by
  let V (t : ℝ) (x : S) := h x * ∫ y, g y ∂K t.toNNReal x
  let ρ := volume.restrict (Ioc (0 : ℝ) 1)
  let : IsFiniteMeasure ρ := ⟨by rw [show ρ = _ from rfl,Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hT (t : ℝ≥0) (u : S → ℝ) (hum : Measurable u) (hui : Integrable (fun x => h x*u x) m) :=
    reversibleKernel_weighted_test m (K t) (hRev t) h u hHm hHp hum hui
      (Real.exp (rate*(t:ℝ))) (Real.exp_pos _).le (hEigen t)
  have hVm : Measurable (Function.uncurry V) := (hHm.comp measurable_snd).mul hAction
  have hVi : Integrable (Function.uncurry V) (ρ.prod m) := by
    apply (integrable_prod_iff hVm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => (hT t.toNNReal g hGm hG).1,?_⟩
    apply (integrable_const (Real.exp (|rate|) * (∫ x, ‖h x*g x‖ ∂m))).mono'
      hVm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    apply (hT t.toNNReal g hGm hG).2.2.trans
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => norm_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [Real.coe_toNNReal _ ht.1.le]
    exact (mul_le_mul_of_nonneg_right (le_abs_self rate) ht.1.le).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 (abs_nonneg rate))
  have hVint : (∫ x, h x*((∫ y, f y ∂K 1 x)-f x) ∂m) = ∫ x, (∫ t, V t x ∂ρ) ∂m := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [hDynkin,← integral_const_mul]
  let A := ∫ x, h x*f x ∂m
  let B := ∫ x, h x*g x ∂m
  let C := ∫ t, Real.exp (rate*t) ∂ρ
  have hEq : (Real.exp rate-1)*A = B*C := by
    have hLeft : (∫ x, h x*((∫ y, f y ∂K 1 x)-f x) ∂m) = (Real.exp rate-1)*A := by
      simp only [mul_sub]
      rw [integral_sub (hT 1 f hFm hF).1 hF,(hT 1 f hFm hF).2.1]
      simp only [NNReal.coe_one,mul_one,A,sub_mul,one_mul]
    rw [hLeft,← integral_integral_swap hVi] at hVint
    rw [hVint,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have he := (hT t.toNNReal g hGm hG).2.1
    simpa only [V,B,Real.coe_toNNReal _ ht.1.le] using he.trans (mul_comm _ _)
  have hCint : Integrable (fun t => Real.exp (rate*t)) ρ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1).1
  have hC : 0 < C := by
    apply (integral_pos_iff_support_of_nonneg (fun t => (Real.exp_pos _).le) hCint).2
    rw [show Function.support (fun t : ℝ => Real.exp (rate*t)) = univ from
      Set.eq_univ_of_forall fun t => (Real.exp_pos _).ne',
      show ρ = _ from rfl,Measure.restrict_apply_univ,Real.volume_Ioc]
    simp
  have hD : (∫ t in 0..1, rate * Real.exp (rate*t)) = Real.exp rate-1 := by
    have ht (t : ℝ) : HasDerivAt (fun s => Real.exp (rate*s)) (rate * Real.exp (rate*t)) t := by
      simpa [mul_comm] using ((hasDerivAt_const t rate).mul (hasDerivAt_id t)).exp
    simpa only [mul_zero,mul_one,Real.exp_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t)
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_const_mul] at hD
  change rate*C = _ at hD
  exact (mul_right_cancel₀ hC.ne' (show B*C = (rate*A)*C by rw [← hEq,← hD]; ring))

end InterlacingDiffusions.Stochastic
