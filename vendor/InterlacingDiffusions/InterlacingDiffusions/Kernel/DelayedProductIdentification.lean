module

public import InterlacingDiffusions.Kernel.ConditionalProductMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A positive remaining time in the backward identity can be removed
after composing the expected transition with that short kernel. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace InterlacingDiffusions

private theorem bounded_product_inside_box {ι : Type*} [Fintype ι]
    (lo hi : ι → ℝ) (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hfS : ∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ι → ℝ, ‖∏ i, f i (z i)‖ ≤ c := by
  let g (z : ι → ℝ) := ∏ i, f i (z i)
  have hg : Continuous g := continuous_finsetProd _ fun i _ =>
    (hf i).comp (continuous_apply i)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun z => ?_⟩
  by_cases hz : z ∈ Icc lo hi
  · exact (hM z hz).trans (le_max_left _ _)
  · obtain ⟨i,hi'⟩ : ∃ i, z i ∉ Icc (lo i) (hi i) := by
      by_contra! h
      exact hz ⟨fun i => (h i).1,fun i => (h i).2⟩
    have h₀ : f i (z i) = 0 := by
      by_contra h
      exact hi' (hfS i (subset_tsupport _ h))
    rw [Finset.prod_eq_zero (f := fun j => f j (z j)) (Finset.mem_univ i) h₀,norm_zero]
    exact le_max_right _ _

/-- Short-time tests determine the original measures when both are
supported by the open chamber and the delayed kernels are subprobability. -/
theorem measure_eq_of_delayed_smooth_products {ι : Type*} [Fintype ι]
    (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : ℕ → Kernel (ι → ℝ) (ι → ℝ))
    (hMass : ∀ j w, D j w univ ≤ 1)
    {O : Set (ι → ℝ)} (hO : IsOpen O)
    (hμ : ∀ᵐ w ∂μ, w ∈ O) (hν : ∀ᵐ w ∂ν, w ∈ O)
    (hTest : ∀ lo hi : ι → ℝ, (∀ i, lo i < hi i) → Icc lo hi ⊆ O →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i)) →
        let g (z : ι → ℝ) := ∏ i, f i (z i)
        (∀ w ∈ O, Tendsto (fun j => ∫ z, g z ∂D j w) atTop (𝓝 (g w))) ∧
        ∀ j, (∫ w, (∫ z, g z ∂D j w) ∂μ) = ∫ w, (∫ z, g z ∂D j w) ∂ν) :
    μ = ν := by
  apply measure_eq_of_smooth_products_inside_open μ ν hO hμ hν
  intro lo hi hlt hBox f hf hfS
  let g (z : ι → ℝ) := ∏ i, f i (z i)
  have hg : Continuous g := continuous_finsetProd _ fun i _ =>
    (hf i).continuous.comp (continuous_apply i)
  obtain ⟨c,hc,hgBound⟩ := bounded_product_inside_box lo hi f
    (fun i => (hf i).continuous) hfS
  have hBound (j : ℕ) (w : ι → ℝ) : ‖∫ z, g z ∂D j w‖ ≤ c := by
    let _ : IsFiniteMeasure (D j w) := ⟨(hMass j w).trans_lt ENNReal.one_lt_top⟩
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hgBound)).trans ?_
    exact mul_le_of_le_one_right hc (by
      simpa only [measureReal_def,ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (hMass j w))
  obtain ⟨hTrace,hDelay⟩ := hTest lo hi hlt hBox f hf hfS
  have hLimit (ξ : Measure (ι → ℝ)) [IsFiniteMeasure ξ] (hξ : ∀ᵐ w ∂ξ, w ∈ O) :
      Tendsto (fun j => ∫ w, (∫ z, g z ∂D j w) ∂ξ) atTop (𝓝 (∫ w, g w ∂ξ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => c)
      (fun j => (hg.stronglyMeasurable.integral_kernel (κ := D j)).aestronglyMeasurable)
      (integrable_const c) (fun j => Eventually.of_forall (hBound j)) (hξ.mono hTrace)
  exact tendsto_nhds_unique (hLimit μ hμ)
    ((hLimit ν hν).congr' (Eventually.of_forall fun j => (hDelay j).symm))

/-- A positive-delay backward identity on compact product tests gives the
exact transition by Chapman–Kolmogorov and the short-time limit on the
terminal chamber. -/
theorem measure_eq_bind_of_delayed_smooth_products {ι : Type*} [Fintype ι]
    (μs μt : Measure (ι → ℝ)) [IsFiniteMeasure μs] [IsFiniteMeasure μt]
    (K : ℝ≥0 → Kernel (ι → ℝ) (ι → ℝ)) [∀ d, IsFiniteKernel (K d)]
    (hAdd : ∀ s t, K (s+t) = K t ∘ₖ K s) (δ : ℝ≥0) (ε : ℕ → ℝ≥0)
    (hMass : ∀ j w, K (ε j) w univ ≤ 1)
    {O : Set (ι → ℝ)} (hO : IsOpen O)
    (hObs : ∀ᵐ w ∂μt, w ∈ O) (hRow : ∀ w, K δ w Oᶜ = 0)
    (hTest : ∀ lo hi : ι → ℝ, (∀ i, lo i < hi i) → Icc lo hi ⊆ O →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i)) →
        let g (z : ι → ℝ) := ∏ i, f i (z i)
        (∀ w ∈ O, Tendsto (fun j => ∫ z, g z ∂K (ε j) w) atTop (𝓝 (g w))) ∧
        ∀ j, (∫ w, (∫ z, g z ∂K (ε j) w) ∂μt) =
          ∫ w, (∫ z, g z ∂K (δ+ε j) w) ∂μs) :
    μt = μs.bind (K δ) := by
  let base := Kernel.const Unit μs
  let D := K δ ∘ₖ base
  let ν := D ()
  have hSupp : ∀ᵐ w ∂ν, w ∈ O := by
    apply ae_iff.mpr
    change ν Oᶜ = 0
    rw [show ν Oᶜ = ∫⁻ z, K δ z Oᶜ ∂μs from Kernel.comp_apply' _ _ _ hO.measurableSet.compl]
    simp only [hRow,lintegral_zero]
  change μt = ν
  apply measure_eq_of_delayed_smooth_products μt ν (fun j => K (ε j)) hMass hO hObs hSupp
  intro lo hi hlt hBox f hf hfS
  let g (z : ι → ℝ) := ∏ i, f i (z i)
  have hg : Continuous g := continuous_finsetProd _ fun i _ =>
    (hf i).continuous.comp (continuous_apply i)
  obtain ⟨c,_,hB⟩ := bounded_product_inside_box lo hi f (fun i => (hf i).continuous) hfS
  have hIntegrable (ξ : Measure (ι → ℝ)) [IsFiniteMeasure ξ] : Integrable g ξ :=
    (integrable_const c).mono' hg.aestronglyMeasurable (Eventually.of_forall hB)
  obtain ⟨hLimit,hDelay⟩ := hTest lo hi hlt hBox f hf hfS
  refine ⟨hLimit,fun j => (hDelay j).trans ?_⟩
  have hComp : K (ε j) ∘ₖ D = K (δ+ε j) ∘ₖ base := by
    rw [show D = K δ ∘ₖ base from rfl,← Kernel.comp_assoc,hAdd]
  calc
    _ = ∫ z, g z ∂(K (δ+ε j) ∘ₖ base) () := (Kernel.integral_comp (hIntegrable _)).symm
    _ = ∫ z, g z ∂(K (ε j) ∘ₖ D) () := by rw [hComp]
    _ = _ := Kernel.integral_comp (hIntegrable _)

/-- Apply the delayed identification to observations restricted by the
same earlier event and their respective strict survival events. -/
theorem measure_map_restrict_bind_of_delayed_product_increments
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A S T : Set Ω)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (Zs Zt : Ω → (ι → ℝ)) (hZs : Measurable Zs) (hZt : Measurable Zt)
    (K : ℝ≥0 → Kernel (ι → ℝ) (ι → ℝ)) [∀ d, IsFiniteKernel (K d)]
    (hAdd : ∀ s t, K (s+t) = K t ∘ₖ K s) (δ : ℝ≥0) (ε : ℕ → ℝ≥0)
    (hMass : ∀ r w, K r w univ ≤ 1)
    {O : Set (ι → ℝ)} (hO : IsOpen O)
    (hObs : ∀ᵐ ω ∂P.restrict (A ∩ T), Zt ω ∈ O) (hRow : ∀ w, K δ w Oᶜ = 0)
    (hTest : ∀ lo hi : ι → ℝ, (∀ i, lo i < hi i) → Icc lo hi ⊆ O →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i)) →
        let g (z : ι → ℝ) := ∏ i, f i (z i)
        let kt (j : ℕ) (ω : Ω) := ∫ z, g z ∂K (ε j) (Zt ω)
        let ks (j : ℕ) (ω : Ω) := ∫ z, g z ∂K (δ+ε j) (Zs ω)
        (∀ w ∈ O, Tendsto (fun j => ∫ z, g z ∂K (ε j) w) atTop (𝓝 (g w))) ∧
        ∀ j, (∫ ω in A, T.indicator (kt j) ω - S.indicator (ks j) ω ∂P) = 0) :
    (P.restrict (A ∩ T)).map Zt = ((P.restrict (A ∩ S)).map Zs).bind (K δ) := by
  apply measure_eq_bind_of_delayed_smooth_products _ _ K hAdd δ ε (fun j => hMass (ε j)) hO
    ((ae_map_iff hZt.aemeasurable hO.measurableSet).mpr hObs) hRow
  intro lo hi hlt hBox f hf hfS
  let g (z : ι → ℝ) := ∏ i, f i (z i)
  have hg : Continuous g := continuous_finsetProd _ fun i _ =>
    (hf i).continuous.comp (continuous_apply i)
  obtain ⟨c,hc,hB⟩ := bounded_product_inside_box lo hi f (fun i => (hf i).continuous) hfS
  obtain ⟨hLimit,hDelay⟩ := hTest lo hi hlt hBox f hf hfS
  refine ⟨hLimit,fun j => ?_⟩
  have hm (r : ℝ≥0) : StronglyMeasurable (fun w => ∫ z, g z ∂K r w) :=
    hg.stronglyMeasurable.integral_kernel (κ := K r)
  have hi (r : ℝ≥0) (Z : Ω → (ι → ℝ)) (hZ : Measurable Z) :
      Integrable (fun ω => ∫ z, g z ∂K r (Z ω)) (P.restrict A) := by
    refine (integrable_const c).mono' ((hm r).comp_measurable hZ).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hB)).trans ?_
    exact mul_le_of_le_one_right hc (by
      simpa only [measureReal_def,ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (hMass r (Z ω)))
  have h := hDelay j
  rw [integral_sub ((hi _ Zt hZt).indicator hT) ((hi _ Zs hZs).indicator hS),
    integral_indicator hT,integral_indicator hS,
    Measure.restrict_restrict hT,Measure.restrict_restrict hS,
    inter_comm T A,inter_comm S A,sub_eq_zero] at h
  rw [integral_map hZt.aemeasurable (hm _).aestronglyMeasurable,
    integral_map hZs.aemeasurable (hm _).aestronglyMeasurable]
  exact h

end InterlacingDiffusions
