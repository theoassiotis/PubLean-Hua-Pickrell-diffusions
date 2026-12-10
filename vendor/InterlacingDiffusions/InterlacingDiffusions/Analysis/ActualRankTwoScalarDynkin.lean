module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeHeatAverage

/-! The actual scalar killed Dynkin formula differentiates both columns
of the rank-two time-evolved determinant. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Interval NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- The actual action of a scalar killed lifetime kernel on a test, viewed
on the real time line by reading the time-zero row at negative arguments. -/
def actualScalarTestAction (f : ℝ → ℝ) (t : ℝ) (x : I) : ℝ :=
  ∫ y, f y ∂F.kernel R (x,t.toNNReal)

local notation "A" => actualScalarTestAction F R
local notation "L" => scalarDiffusionGenerator a b

private theorem actualScalarTestAction_measurable {f : ℝ → ℝ} (hf : Measurable f) (x : I) :
    Measurable (fun t : ℝ => A f t x) :=
  (hf.stronglyMeasurable.integral_kernel (κ := F.kernel R)).measurable.comp
    (measurable_const.prodMk measurable_real_toNNReal)

private theorem actualScalarTestAction_norm_le {f : ℝ → ℝ} {C : ℝ≥0}
    (hC : ∀ y, ‖f y‖ ≤ (C : ℝ)) (t : ℝ) (x : I) : ‖A f t x‖ ≤ (C : ℝ) := by
  let μ := F.kernel R (x,t.toNNReal)
  have hμ : μ univ ≤ 1 := F.kernel_mass_le_one R _
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  exact norm_integral_subprobability_le μ hμ C.coe_nonneg hC

private theorem intervalIntegrable_of_measurable_uniform_bound {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (s t : ℝ) :
    IntervalIntegrable f volume s t := by
  apply IntegrableOn.intervalIntegrable
  exact (integrableOn_const (C := C) isCompact_uIcc.measure_ne_top).mono'
    hf.aestronglyMeasurable (ae_of_all _ hC)

/-- The actual scalar action is continuous through its strict initial
value and has the positive-time derivative given by the killed action
of the generator of the compact test. -/
theorem actualScalarTestAction_continuous_and_hasDerivAt
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I)
    (x : I) :
    Continuous (fun t => A f t x) ∧
      (∀ t > 0, HasDerivAt (fun s => A f s x) (A (L f) t x) t) := by
  obtain ⟨hLc,hLK,_⟩ := scalarGenerator_continuous_compactSupport R hf hK hKI
  obtain ⟨C,hC⟩ := exists_nnreal_bound_of_compactSupport hLc hLK
  let G (t : ℝ) := A (L f) t x
  have hGm : Measurable G := actualScalarTestAction_measurable F R hLc.measurable x
  have hGb (t : ℝ) : ‖G t‖ ≤ C := actualScalarTestAction_norm_le F R hC t x
  have hGi (s t : ℝ) : IntervalIntegrable G volume s t :=
    intervalIntegrable_of_measurable_uniform_bound hGm hGb s t
  have hPrim (t : ℝ) : A f t x = f x + ∫ r in (0 : ℝ)..(t.toNNReal : ℝ), G r := by
    rw [intervalIntegral.integral_of_le t.toNNReal.coe_nonneg]
    have h := F.integral_kernel_dynkin R x f hf hK hKI t.toNNReal
    change A f t x - f x = ∫ r in Ioc (0 : ℝ) (t.toNNReal : ℝ), G r at h
    linarith only [h]
  constructor
  · simp_rw [hPrim]
    exact continuous_const.add ((intervalIntegral.continuous_primitive hGi 0).comp
      (NNReal.continuous_coe.comp continuous_real_toNNReal))
  · intro t ht
    have hAt : ContinuousAt G t := by
      have h := F.continuousAt_integral_kernel_bounded R hNull x (Real.toNNReal_pos.mpr ht)
        (L f) hLc.measurable C hC
      exact h.comp (f := fun s : ℝ => (x,s.toNNReal))
        (continuous_const.prodMk continuous_real_toNNReal).continuousAt
    have hd := (intervalIntegral.integral_hasDerivAt_right (hGi 0 t)
      hGm.aestronglyMeasurable.stronglyMeasurableAtFilter hAt).const_add (f x)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hPrim,Real.coe_toNNReal s hs.le]

private theorem actualScalarTestAction_zero (f : ℝ → ℝ) (x : I) :
    A f 0 x = f x := by
  rw [actualScalarTestAction,Real.toNNReal_zero,F.kernel_zero R,integral_dirac]

/-- Actual elapsed-time Dynkin for the two-column determinant. The two
time-integrated terms are obtained by applying the generator to each
test column in turn. -/
theorem actualScalarTestAction_rankTwo_dynkin
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g)
    (hfI : tsupport f ⊆ I) (hgI : tsupport g ⊆ I)
    (x₀ x₁ : I) (T : ℝ≥0) :
    (A f T x₀ * A g T x₁ - A g T x₀ * A f T x₁) - (f x₀*g x₁ - g x₀*f x₁) =
      ∫ t in Ioc (0 : ℝ) (T : ℝ),
        (A (L f) t x₀ * A g t x₁ - A g t x₀ * A (L f) t x₁) +
        (A f t x₀ * A (L g) t x₁ - A (L g) t x₀ * A f t x₁) := by
  let D (t : ℝ) := A f t x₀ * A g t x₁ - A g t x₀ * A f t x₁
  let H (t : ℝ) := (A (L f) t x₀ * A g t x₁ - A g t x₀ * A (L f) t x₁) +
    (A f t x₀ * A (L g) t x₁ - A (L g) t x₀ * A f t x₁)
  have hF (x : I) := actualScalarTestAction_continuous_and_hasDerivAt F R hNull f hf hfK hfI x
  have hG (x : I) := actualScalarTestAction_continuous_and_hasDerivAt F R hNull g hg hgK hgI x
  have hDc : Continuous D := ((hF x₀).1.mul (hG x₁).1).sub ((hG x₀).1.mul (hF x₁).1)
  have hDd (t : ℝ) (ht : 0 < t) : HasDerivAt D (H t) t := by
    have h := (((hF x₀).2 t ht).mul ((hG x₁).2 t ht)).sub (((hG x₀).2 t ht).mul ((hF x₁).2 t ht))
    convert h using 1
    unfold H
    ring
  obtain ⟨hLf,hLfK,_⟩ := scalarGenerator_continuous_compactSupport R hf hfK hfI
  obtain ⟨hLg,hLgK,_⟩ := scalarGenerator_continuous_compactSupport R hg hgK hgI
  obtain ⟨C₀,hC₀⟩ := exists_nnreal_bound_of_compactSupport hf.continuous hfK
  obtain ⟨C₁,hC₁⟩ := exists_nnreal_bound_of_compactSupport hg.continuous hgK
  obtain ⟨C₂,hC₂⟩ := exists_nnreal_bound_of_compactSupport hLf hLfK
  obtain ⟨C₃,hC₃⟩ := exists_nnreal_bound_of_compactSupport hLg hLgK
  have hM (q : ℝ → ℝ) (hq : Measurable q) (x : I) := actualScalarTestAction_measurable F R hq x
  have hHm : Measurable H :=
    (((hM _ hLf.measurable x₀).mul (hM _ hg.continuous.measurable x₁)).sub
      ((hM _ hg.continuous.measurable x₀).mul (hM _ hLf.measurable x₁))).add
    (((hM _ hf.continuous.measurable x₀).mul (hM _ hLg.measurable x₁)).sub
      ((hM _ hLg.measurable x₀).mul (hM _ hf.continuous.measurable x₁)))
  have hB {q : ℝ → ℝ} {C : ℝ≥0} (hC : ∀ y, ‖q y‖ ≤ (C : ℝ)) (t : ℝ) (x : I) :=
    actualScalarTestAction_norm_le F R hC t x
  have hBound (t : ℝ) : ‖H t‖ ≤ (C₂ : ℝ)*C₁ + (C₁ : ℝ)*C₂ + ((C₀ : ℝ)*C₃+(C₃ : ℝ)*C₀) := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul (hB hC₂ t x₀) (hB hC₁ t x₁)
        (norm_nonneg _) C₂.coe_nonneg) (mul_le_mul (hB hC₁ t x₀) (hB hC₂ t x₁)
        (norm_nonneg _) C₁.coe_nonneg)
    · apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul (hB hC₀ t x₀) (hB hC₃ t x₁)
        (norm_nonneg _) C₀.coe_nonneg) (mul_le_mul (hB hC₃ t x₀) (hB hC₀ t x₁)
        (norm_nonneg _) C₃.coe_nonneg)
  have hHi := intervalIntegrable_of_measurable_uniform_bound hHm hBound 0 (T : ℝ)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.coe_nonneg hDc.continuousOn
    (fun t ht => hDd t ht.1) hHi
  rw [intervalIntegral.integral_of_le T.coe_nonneg] at hFTC
  simpa only [D,H,actualScalarTestAction_zero F R] using hFTC.symm

end InterlacingDiffusions.Analysis
