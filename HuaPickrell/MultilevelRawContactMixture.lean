module

public import HuaPickrell.MultilevelContactLaw
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Mixing the deterministic initial-state contact limits using the actual
Markov kernel of canonical two-level path laws. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open InterlacingDiffusions.Stochastic

namespace HuaPickrell.Multilevel

/-- Limits of the same measurable observable under almost every row of a
Markov kernel pass to the mixture under any finite initial law. -/
theorem tendstoInMeasure_markovKernel_comp
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure A) [IsFiniteMeasure μ] (K : Kernel A Ω) [IsMarkovKernel K]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n)) (g : Ω → ℝ) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, TendstoInMeasure (K x) f atTop g) :
    TendstoInMeasure (K ∘ₘ μ) f atTop g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let bad (n : ℕ) := {ω | ε ≤ dist (f n ω) (g ω)}
  have hbad (n : ℕ) : MeasurableSet (bad n) :=
    measurableSet_le measurable_const ((hf n).dist hg)
  have hm (n : ℕ) : (K ∘ₘ μ) (bad n) = ∫⁻ x, K x (bad n) ∂μ :=
    Measure.bind_apply (hbad n) K.aemeasurable
  change Tendsto (fun n => (K ∘ₘ μ) (bad n)) atTop (𝓝 0)
  simp only [hm]
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => K x (bad n)) atTop (𝓝 0) :=
    h.mono fun _ hx => (tendstoInMeasure_iff_dist.mp hx) ε hε
  simpa only [lintegral_zero] using
    (tendsto_lintegral_of_dominated_convergence (μ := μ) (F := fun n x => K x (bad n))
      (f := fun _ => 0) (fun _ => 1) (fun n => K.measurable_coe (hbad n))
      (fun _ => Eventually.of_forall fun _ => prob_le_one)
      (by simp [measure_ne_top]) hconv)

/-- Canonical contact occupation passes from deterministic-start path
laws to the same canonical path kernel mixed at the actual initial law. -/
theorem canonicalContactOccupation_limit_of_markovKernel_comp
    {A ι κ : Type*} [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (μ : Measure A) [IsFiniteMeasure μ]
    (K : Kernel A C(Time, ReflectedPathValues ι κ)) [IsMarkovKernel K]
    (a₀ : ℝ → ℝ) (ha : Continuous a₀)
    (q : C(Time, ReflectedPathValues ι κ) → Time) (hq : Measurable q)
    (i : ι) (k : κ) (lower : Bool)
    (h : ∀ᵐ z ∂μ,
      TendstoInMeasure (K z) (canonicalContactOccupation a₀ q i k) atTop
        (fun p => 2 * canonicalContactPush lower q i p)) :
    TendstoInMeasure (K ∘ₘ μ) (canonicalContactOccupation a₀ q i k) atTop
      (fun p => 2 * canonicalContactPush lower q i p) :=
  tendstoInMeasure_markovKernel_comp μ K _ (measurable_canonicalContactOccupation a₀ ha q hq i k)
    _ (measurable_const.mul (measurable_canonicalContactPush lower q hq i)) h

end HuaPickrell.Multilevel
