module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Independence.Basic

/-! Stochastic equations may be mixed when their deterministic approximants
and the limits are common path readouts. An increment with one fixed law
also remains independent of each mixed past. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  (ξ : Measure A) [IsProbabilityMeasure ξ] (K : Kernel A Ω) [IsMarkovKernel K]

/-- The same measurable approximants converge in probability under the
mixture if they do so on each row. -/
theorem tendstoInMeasure_mixture_of_rows
    {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (F : ℕ → Ω → E) (G : Ω → E) (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (h : ∀ x, TendstoInMeasure (K x) F atTop G) :
    TendstoInMeasure (K ∘ₘ ξ) F atTop G := by
  intro ε hε
  let S (n : ℕ) := {ω | ε ≤ edist (F n ω) (G ω)}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const ((hF n).edist hG)
  change Tendsto (fun n => (ξ.bind K) (S n)) atTop (𝓝 0)
  have he : (fun n => (ξ.bind K) (S n)) = fun n => ∫⁻ x, K x (S n) ∂ξ :=
    funext fun n => Measure.bind_apply (hS n) K.measurable.aemeasurable
  rw [he]
  have hFin : (∫⁻ _ : A, (1 : ℝ≥0∞) ∂ξ) ≠ ∞ := by
    rw [lintegral_const,measure_univ,one_mul]
    exact ENNReal.one_ne_top
  have q := tendsto_lintegral_of_dominated_convergence (μ := ξ) (f := fun _ => 0) (fun _ => 1)
    (fun n => K.measurable_coe (hS n))
    (fun n => Eventually.of_forall fun x => (prob_le_one : K x (S n) ≤ 1)) hFin
    (Eventually.of_forall fun x => h x ε hε)
  simpa only [lintegral_zero] using q

omit [IsMarkovKernel K] in
/-- A common measurable quantity with one fixed law in every row has
that same law after a probability mixture. -/
theorem map_mixture_eq_of_fixed_row_law
    {E : Type*} [MeasurableSpace E] (f : Ω → E) (hf : Measurable f) (ρ : Measure E)
    (hρ : ∀ x, (K x).map f = ρ) :
    (K ∘ₘ ξ).map f = ρ := by
  ext S hS
  rw [Measure.map_apply hf hS]
  rw [Measure.bind_apply (hf hS) K.measurable.aemeasurable]
  have he (x : A) : K x (f ⁻¹' S) = ρ S := by
    rw [← Measure.map_apply hf hS,hρ]
  simp only [he,lintegral_const,measure_univ,mul_one]

/-- When a common measurable readout has the same marginal in each
row, its independence from another observation survives mixing. -/
theorem indepFun_mixture_of_fixed_row_law
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (f : Ω → E) (g : Ω → F) (hf : Measurable f) (hg : Measurable g)
    (ρ : Measure E) [IsProbabilityMeasure ρ]
    (hρ : ∀ x, (K x).map f = ρ)
    (hInd : ∀ x, IndepFun f g (K x)) : IndepFun f g (K ∘ₘ ξ) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).2
  rw [map_mixture_eq_of_fixed_row_law ξ K f hf ρ hρ]
  symm
  have hm : Measurable (fun ω => (f ω,g ω)) := hf.prodMk hg
  have hMap : IsProbabilityMeasure ((K ∘ₘ ξ).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  apply Measure.prod_eq
  intro S U hS hU
  rw [Measure.map_apply hm (hS.prod hU),Measure.map_apply hg hU]
  change (ξ.bind K) ((fun ω => (f ω,g ω)) ⁻¹' (S ×ˢ U)) =
    ρ S * (ξ.bind K) (g ⁻¹' U)
  rw [Measure.bind_apply (hm (hS.prod hU)) K.measurable.aemeasurable,
    Measure.bind_apply (hg hU) K.measurable.aemeasurable]
  have he (x : A) : K x ((fun ω => (f ω,g ω)) ⁻¹' (S ×ˢ U)) =
      ρ S * K x (g ⁻¹' U) := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 (hInd x)
    rw [← Measure.map_apply hm (hS.prod hU),h,hρ,Measure.prod_prod,Measure.map_apply hg hU]
  simp_rw [he]
  exact lintegral_const_mul _ (K.measurable_coe (hg hU))

end InterlacingDiffusions.Stochastic
