module

public import InterlacingDiffusions.Kernel.SmoothProductBoxIdentification
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Conditional product-test identities on a common open terminal
carrier determine the corresponding restricted measure identity. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InterlacingDiffusions

theorem measure_map_restrict_eq_kernelComp_of_smooth_products
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Zs Zt : Ω → (ι → ℝ)) (hZs : Measurable Zs) (hZt : Measurable Zt)
    (A B : Set Ω) (μ : Measure (ι → ℝ)) (hμ : μ = (P.restrict A).map Zs)
    (K : Kernel (ι → ℝ) (ι → ℝ)) [IsFiniteKernel K]
    {O : Set (ι → ℝ)} (hO : IsOpen O)
    (hObs : ∀ᵐ ω ∂P.restrict B, Zt ω ∈ O)
    (hRow : ∀ w, K w Oᶜ = 0)
    (hTest : ∀ lo hi : ι → ℝ, (∀ i, lo i < hi i) → Icc lo hi ⊆ O →
      ∀ f : ι → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i)) →
        let g (z : ι → ℝ) := ∏ i, f i (z i)
        (∫ ω in B, g (Zt ω) ∂P) = ∫ ω in A, (∫ z, g z ∂K (Zs ω)) ∂P) :
    (P.restrict B).map Zt = (K ∘ₖ Kernel.const Unit μ) () := by
  let ν := (P.restrict B).map Zt
  let η := (K ∘ₖ Kernel.const Unit μ) ()
  let _ : IsFiniteMeasure μ := hμ ▸ inferInstanceAs (IsFiniteMeasure ((P.restrict A).map Zs))
  have hν : ∀ᵐ z ∂ν, z ∈ O := (ae_map_iff hZt.aemeasurable hO.measurableSet).mpr hObs
  have hη : ∀ᵐ z ∂η, z ∈ O := by
    apply ae_iff.mpr
    change η Oᶜ = 0
    rw [show η Oᶜ = ∫⁻ z, K z Oᶜ ∂μ from Kernel.comp_apply' _ _ _ hO.measurableSet.compl]
    simp only [hRow,lintegral_zero]
  apply measure_eq_of_smooth_products_inside_open ν η hO hν hη
  intro lo hi hlt hBox f hf hfS
  let g (z : ι → ℝ) := ∏ i, f i (z i)
  have hg : Continuous g := continuous_finsetProd _ fun i _ => (hf i).continuous.comp (continuous_apply i)
  have hvan (z : ι → ℝ) (hz : z ∉ Icc lo hi) : g z = 0 := by
    obtain ⟨i,hi'⟩ : ∃ i, z i ∉ Icc (lo i) (hi i) := by
      by_contra! h
      exact hz ⟨fun i => (h i).1,fun i => (h i).2⟩
    have h₀ : f i (z i) = 0 := by
      by_contra h
      exact hi' (hfS i (subset_tsupport _ h))
    exact Finset.prod_eq_zero (f := fun j => f j (z j)) (Finset.mem_univ i) h₀
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hint : Integrable g η := (integrable_const (max M 0)).mono'
    hg.aestronglyMeasurable (Eventually.of_forall fun z => by
      by_cases hz : z ∈ Icc lo hi
      · exact (hM z hz).trans (le_max_left _ _)
      · rw [hvan z hz,norm_zero]; exact le_max_right _ _)
  calc
    _ = ∫ ω in B, g (Zt ω) ∂P := integral_map hZt.aemeasurable hg.aestronglyMeasurable
    _ = ∫ ω in A, (∫ z, g z ∂K (Zs ω)) ∂P := hTest lo hi hlt hBox f hf hfS
    _ = ∫ w, (∫ z, g z ∂K w) ∂μ := by
      rw [hμ,integral_map hZs.aemeasurable
        (hg.stronglyMeasurable.integral_kernel (κ := K)).aestronglyMeasurable]
    _ = _ := (Kernel.integral_comp hint).symm

end InterlacingDiffusions
