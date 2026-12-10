module

public import HuaPickrell.MultilevelGibbsLawProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceAssembly
import Mathlib.Tactic

/-! Internal consumers of the actual Proposition 3.1 source conclusion:
finite HP natural Markov rows, simultaneous strict order, and the exact
ordered Gibbs product after rowwise transport. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace HuaPickrell.Multilevel

universe u

variable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : ∀ n, GTInteriorRow (univ : Set ℝ) n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow (univ : Set ℝ) n))
    (link : ∀ n, Kernel (GTInteriorRow (univ : Set ℝ) (n + 1))
      (GTInteriorRow (univ : Set ℝ) n))
    (N : ℕ) (ν : Measure (GTInteriorRow (univ : Set ℝ) N))
    (X : ∀ n, Time → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))

theorem sourceConclusion_row_naturalMarkov
    (h : GTProposition31Conclusion (μ := μ) z K link N ν X hX)
    (P : FiniteFamily) (n : ℕ) (hn : n ≤ N)
    (hKernel : ∀ r t, r ≤ t → ∀ x,
      Measure.map (closedRowReadout (n + 1)) ((K n).kernel r t x) =
        (P n).kernel (t - r) (closedRowReadout (n + 1) x)) :
    HasNaturalMarkovProperty μ (closedObservedRow (z n) (X n))
      (closedObservedRow_stronglyMeasurable (z n) (X n) (hX n)) (P n).transitionFamily := by
  apply physicalRow_naturalMarkov μ (z n) (X n) (hX n) (K n) (P n) hKernel
  · intro t
    exact h.2.1 n hn t
  · exact h.2.2.1 n hn

/-- Actual HP row kernels upgrade the deterministic-time strict readouts
to one simultaneous strict-order event for every row and every time. -/
theorem sourceConclusion_simultaneous_strict
    (h : GTProposition31Conclusion (μ := μ) z K link N ν X hX)
    (s : ℂ) (P : FiniteFamily)
    (hP : ∀ n ≤ N, IsFiniteHPSemigroup.{u} s (n + 1) (P n))
    (hKernel : ∀ n ≤ N, ∀ r t, r ≤ t → ∀ x,
      Measure.map (closedRowReadout (n + 1)) ((K n).kernel r t x) =
        (P n).kernel (t - r) (closedRowReadout (n + 1) x))
    (hCont : ∀ n ≤ N, ∀ᵐ ω ∂μ, Continuous (fun t => X n t ω)) :
    ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ t, StrictMono (X n t ω) := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro hn
  exact physicalRow_simultaneous_strict μ (z n) (X n) (hX n) (K n) (P n) (hP n hn)
    (hKernel n hn) (h.2.1 n hn) (h.2.2.1 n hn) (hCont n hn)

omit [IsProbabilityMeasure μ] in
/-- The full joint Gibbs law read in the source's closed chambers.
The adjacent link compatibility is separated from the row transition
compatibility, so each is discharged at its actual point of use. -/
theorem sourceConclusion_closed_gibbs
    [∀ n, IsMarkovKernel (link n)]
    (h : GTProposition31Conclusion (μ := μ) z K link N ν X hX)
    [IsProbabilityMeasure ν]
    (P : FiniteFamily) (adj : AdjacentLinks) (hadj : ∀ n, IsSpectralLink (adj n))
    (hlink : ∀ n x, Measure.map (closedRowReadout (n + 1)) (link n x) =
      adj n (closedRowReadout (n + 2) x))
    (hKernel : ∀ t x,
      Measure.map (closedRowReadout (N + 1)) ((K N).kernel 0 t x) =
        (P N).kernel t (closedRowReadout (N + 1) x)) (t : Time) :
    μ.map (fun ω =>
      (closedRowReadout (N + 1) (gtObserve z X N t ω),
        lowerRowsAt (fun n r ω => closedRowReadout (n + 1) (gtObserve z X n r ω)) t N ω)) =
      (((P N).kernel t) ∘ₘ (ν.map (closedRowReadout (N + 1)))) ⊗ₘ
        lowerRowsLink (Row := fun n => Chamber (n + 1)) adj N := by
  let : ∀ n, IsMarkovKernel (adj n) := fun n => (hadj n).1
  have hTyped (n : ℕ) (r : Time) : Measurable (gtObserve z X n r) :=
    (gtObserve_stronglyMeasurable isOpen_univ z (fun n r => (hX n r).measurable) n r).measurable
  have hRead := map_physical_array_eq_of_row_readouts μ N t (gtObserve z X) hTyped
    (fun n r ω => closedRowReadout (n + 1) (gtObserve z X n r ω))
    (fun n => closedRowReadout (n + 1)) (fun n => measurable_closedRowReadout (n + 1))
    (fun _ _ => EventuallyEq.rfl) (h.2.2.2.1 t)
  rw [hRead, map_gibbs_readouts link adj (fun n => closedRowReadout (n + 1))
    (fun n => measurable_closedRowReadout (n + 1)) hlink]
  rw [map_kernel_comp_readout ν ((K N).kernel 0 t) ((P N).kernel t)
    (closedRowReadout (N + 1)) (measurable_closedRowReadout (N + 1)) (hKernel t)]

omit [IsProbabilityMeasure μ] in
/-- The original physical array has the canonical HP top marginal and the
actual spectral Gibbs product, read as its coordinate arrays. -/
theorem sourceConclusion_physical_gibbs
    [∀ n, IsMarkovKernel (link n)]
    (h : GTProposition31Conclusion (μ := μ) z K link N ν X hX)
    [IsProbabilityMeasure ν]
    (P : FiniteFamily) (adj : AdjacentLinks) (hadj : ∀ n, IsSpectralLink (adj n))
    (hlink : ∀ n x, Measure.map (closedRowReadout (n + 1)) (link n x) =
      adj n (closedRowReadout (n + 2) x))
    (hKernel : ∀ t x,
      Measure.map (closedRowReadout (N + 1)) ((K N).kernel 0 t x) =
        (P N).kernel t (closedRowReadout (N + 1) x)) (t : Time) :
    μ.map (fun ω => (X N t ω, lowerRowsAt X t N ω)) =
      ((((P N).kernel t) ∘ₘ (ν.map (closedRowReadout (N + 1)))) ⊗ₘ
        lowerRowsLink (Row := fun n => Chamber (n + 1)) adj N).map
          (mapRowArray (Row := fun n => Chamber (n + 1)) (Physical := GTPhysicalRow)
            (fun _ => Subtype.val) N) := by
  let Y (n : ℕ) (r : Time) (ω : Ω) := closedRowReadout (n + 1) (gtObserve z X n r ω)
  have hY (n : ℕ) (r : Time) : Measurable (Y n r) :=
    (measurable_closedRowReadout (n + 1)).comp
      (gtObserve_stronglyMeasurable isOpen_univ z (fun n r => (hX n r).measurable) n r).measurable
  have hRead (n : ℕ) (hn : n ≤ N) : Subtype.val ∘ Y n t =ᵐ[μ] X n t := h.2.1 n hn t
  exact map_physical_array_eq_of_row_readouts μ N t Y hY X
    (fun _ => Subtype.val) (fun _ => measurable_subtype_coe) hRead
    (sourceConclusion_closed_gibbs μ z K link N ν X hX h P adj hadj hlink hKernel t)

omit μ z K link N ν X hX in
/-- The checked physical HP lower links satisfy the adjacent compatibility
needed to turn their full ordered Gibbs product into the spectral product. -/
theorem hpLowerLink_gibbs_readouts (s : ℂ)
    (adj : AdjacentLinks) (hadj : ∀ n, IsSpectralLink (adj n))
    (N : ℕ) (ν : Measure (GTInteriorRow (univ : Set ℝ) N)) [IsProbabilityMeasure ν] :
    Measure.map (mapRowArray (fun n => closedRowReadout (n + 1)) N)
      (ν ⊗ₘ lowerRowsLink (Row := GTInteriorRow (univ : Set ℝ))
        (fun n => hpLowerLink s (n + 1)) N) =
        (ν.map (closedRowReadout (N + 1))) ⊗ₘ
          lowerRowsLink (Row := fun n => Chamber (n + 1)) adj N := by
  let : ∀ n, IsMarkovKernel (adj n) := fun n => (hadj n).1
  exact map_gibbs_readouts (fun n => hpLowerLink s (n + 1)) adj
    (fun n => closedRowReadout (n + 1)) (fun n => measurable_closedRowReadout (n + 1))
    (fun n x => hpLowerLink_toChamber s (n + 1) (adj n) (hadj n) x) N ν

end HuaPickrell.Multilevel
