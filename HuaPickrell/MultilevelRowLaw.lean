module

public import HuaPickrell.FinitePaths
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ContinuousPathSupportTransport

/-! Internal path-law adapters for arXiv:1703.01813v3, §6.1.

The full natural-filtration Markov law, rather than only one-time marginals,
transfers simultaneous strict order of continuous physical rows. The generic
finite-dimensional-law and compact-horizon support arguments are reused from
lean-interlacing-diffusions at .
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace HuaPickrell

universe u

/-- The chronological transition family of the actual finite semigroup. -/
def MarkovSemigroup.transitionFamily {E : Type*} [MeasurableSpace E]
    (P : MarkovSemigroup E) : InterlacingDiffusions.MarkovTransitionFamily E where
  kernel s t := P.kernel (t - s)
  markov _ _ := P.isMarkov _
  identity _ := by simp only [tsub_self, P.zero]
  composition s t v hst htv := by
    rw [← P.add, add_comm, tsub_add_tsub_cancel htv hst]

/-- The HP transition contract gives an actual future law on every event of
the supplied filtration. -/
theorem HasTransitionLaw.future_law {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {D : BrownianBasis n Ω μ} {X : Time → Ω → E} {P : MarkovSemigroup E}
    (h : HasTransitionLaw D P X)
    (hX : ∀ t, Measurable[D.filtration t] (X t))
    (s t : Time) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A) :
    (μ.restrict A).map (X t) =
      P.transitionFamily.kernel s t ∘ₘ (μ.restrict A).map (X s) := by
  ext U hU
  have he := h s (t - s) A hA U hU
  rw [add_tsub_cancel_of_le hst] at he
  change ((μ.restrict A).map (X t)) U =
    (P.kernel (t - s) ∘ₘ (μ.restrict A).map (X s)) U
  rw [he, Measure.bind_apply hU (P.kernel (t - s)).aemeasurable,
    lintegral_map ((P.kernel (t - s)).measurable_coe hU)
      ((hX s).mono (D.filtration.le s) le_rfl)]

/-- The finite HP transition contract implies the full natural-filtration
Markov property, including all real past observation times. -/
theorem HasTransitionLaw.natural_markov {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    [MetrizableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {D : BrownianBasis n Ω μ} {X : Time → Ω → E} {P : MarkovSemigroup E}
    (h : HasTransitionLaw D P X) (hX : StronglyAdapted D.filtration X) :
    InterlacingDiffusions.HasNaturalMarkovProperty μ X
      (fun t => (hX t).mono (D.filtration.le t)) P.transitionFamily := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((hX 0).mono (D.filtration.le 0)).measurable.aemeasurable).mpr inferInstance
  apply InterlacingDiffusions.hasNaturalMarkovProperty_of_markovFDD
    μ (μ.map (X 0)) P.transitionFamily X
    (fun t => (hX t).mono (D.filtration.le t))
  exact InterlacingDiffusions.hasMarkovFiniteDimensionalLaws_of_earlier_event
    μ (μ.map (X 0)) P.transitionFamily D.filtration X
    (fun t => (hX t).measurable) rfl (h.future_law fun t => (hX t).measurable)

/-- Strict order is an open condition on a physical row. -/
theorem isOpen_setOf_strictMono (n : ℕ) :
    IsOpen {x : Fin n → ℝ | StrictMono x} := by
  simp only [StrictMono, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simpa [hij] using isOpen_lt (continuous_apply i) (continuous_apply j)
  · simp [hij]

/-- Equal natural-filtration kernels and initial law transport simultaneous
strict order to the physical continuous row, even when the typed observation
agrees with it only at each deterministic time. Isolated contacts are covered. -/
theorem physical_row_strict_of_common_natural_markov
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {n : ℕ} (P : MarkovSemigroup (Chamber n))
    (X : Time → Ω → Chamber n) (Y : Time → Ξ → Chamber n)
    (hX : ∀ t, StronglyMeasurable (X t)) (hY : ∀ t, StronglyMeasurable (Y t))
    (hμ : InterlacingDiffusions.HasNaturalMarkovProperty μ X hX P.transitionFamily)
    (hν : InterlacingDiffusions.HasNaturalMarkovProperty ν Y hY P.transitionFamily)
    (h0 : μ.map (X 0) = ν.map (Y 0))
    (F : Time → Ω → Fin n → ℝ) (hF : ∀ t, Measurable (F t))
    (hFX : ∀ t, F t =ᵐ[μ] fun ω => (X t ω).val)
    (hFC : ∀ᵐ ω ∂μ, Continuous (fun t => F t ω))
    (hYC : ∀ᵐ ω ∂ν, Continuous (fun t => Y t ω))
    (hYS : ∀ᵐ ω ∂ν, ∀ t, Strict (Y t ω)) :
    ∀ᵐ ω ∂μ, ∀ t, StrictMono (F t ω) := by
  have hLaw := InterlacingDiffusions.Stochastic.path_map_eq_of_common_natural_markov
    μ ν X Y hX hY P.transitionFamily hμ hν h0
  let coePath (z : Time → Chamber n) (t : Time) := (z t).val
  have hcoe : Measurable coePath := Measurable.of_eval fun t =>
    measurable_subtype_coe.comp (measurable_pi_apply t)
  have hXm : Measurable (fun ω t => X t ω) :=
    Measurable.of_eval fun t => (hX t).measurable
  have hYm : Measurable (fun ω t => Y t ω) :=
    Measurable.of_eval fun t => (hY t).measurable
  have hCoLaw : μ.map (fun ω t => (X t ω).val) = ν.map (fun ω t => (Y t ω).val) := by
    change μ.map (coePath ∘ fun ω t => X t ω) = ν.map (coePath ∘ fun ω t => Y t ω)
    rw [← Measure.map_map hcoe hXm, ← Measure.map_map hcoe hYm, hLaw]
  have hFm : Measurable (fun ω t => F t ω) := Measurable.of_eval hF
  have hXcm : Measurable (fun ω t => (X t ω).val) := hcoe.comp hXm
  have hMod := map_eq_of_forall_ae_eq (P := μ) hFm.aemeasurable hXcm.aemeasurable hFX
  have hID : IdentDistrib (fun ω t => F t ω) (fun ω t => (Y t ω).val) μ ν :=
    ⟨hFm.aemeasurable, (hcoe.comp hYm).aemeasurable, hMod.trans hCoLaw⟩
  exact InterlacingDiffusions.Stochastic.ScalarStartLaw.ae_forall_mem_open_of_identDistrib
    hF (fun t => measurable_subtype_coe.comp (hY t).measurable) hFC
    (hYC.mono fun _ hc => continuous_subtype_val.comp hc) hID
    (isOpen_setOf_strictMono n) hYS

/-- A continuous physical row with the actual HP natural-filtration kernel,
started at a strictly ordered deterministic state, never has a same-row tie.
The reference process and its simultaneous noncollision are produced by the
checked HP realization theorem. -/
theorem physical_row_strict_of_realizesHPSDE
    {n : ℕ} {s : ℂ} {P : MarkovSemigroup (Chamber n)}
    (hP : RealizesHPSDE.{u} s n P)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → Chamber n) (hX : ∀ t, StronglyMeasurable (X t))
    (hμ : InterlacingDiffusions.HasNaturalMarkovProperty μ X hX P.transitionFamily)
    (x : Chamber n) (hx : Strict x) (h0 : X 0 =ᵐ[μ] fun _ => x)
    (F : Time → Ω → Fin n → ℝ) (hF : ∀ t, Measurable (F t))
    (hFX : ∀ t, F t =ᵐ[μ] fun ω => (X t ω).val)
    (hFC : ∀ᵐ ω ∂μ, Continuous (fun t => F t ω)) :
    ∀ᵐ ω ∂μ, ∀ t, StrictMono (F t ω) := by
  obtain ⟨Ξ, m, ν, hν, ⟨D⟩⟩ := exists_brownianBasis.{u} n
  let _ : MeasurableSpace Ξ := m
  have : IsProbabilityMeasure ν := hν
  obtain ⟨Y, hY, hMarkov⟩ := hP Ξ ν D x
  have hYa := hY.1.1.adapted
  have hYS : ∀ᵐ ω ∂ν, ∀ t, Strict (Y t ω) := by
    filter_upwards [hY.1.1.initial, hY.2.1] with ω hω₀ hω t
    by_cases ht : t = 0
    · simpa only [ht, hω₀] using hx
    · exact hω t (pos_iff_ne_zero.mpr ht)
  have hStart : μ.map (X 0) = ν.map (Y 0) := by
    rw [Measure.map_congr h0, Measure.map_congr hY.1.1.initial]
    simp
  exact physical_row_strict_of_common_natural_markov μ ν P X Y hX
    (fun t => (hYa t).mono (D.filtration.le t)) hμ
    (hMarkov.natural_markov hYa) hStart F hF hFX hFC hY.1.1.continuous hYS

/-- Specialization to the finite Hua–Pickrell semigroup contract. -/
theorem physical_row_strict_of_finiteHPSemigroup
    {n : ℕ} {s : ℂ} {P : MarkovSemigroup (Chamber n)}
    (hP : IsFiniteHPSemigroup.{u} s n P)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → Chamber n) (hX : ∀ t, StronglyMeasurable (X t))
    (hμ : InterlacingDiffusions.HasNaturalMarkovProperty μ X hX P.transitionFamily)
    (x : Chamber n) (hx : Strict x) (h0 : X 0 =ᵐ[μ] fun _ => x)
    (F : Time → Ω → Fin n → ℝ) (hF : ∀ t, Measurable (F t))
    (hFX : ∀ t, F t =ᵐ[μ] fun ω => (X t ω).val)
    (hFC : ∀ᵐ ω ∂μ, Continuous (fun t => F t ω)) :
    ∀ᵐ ω ∂μ, ∀ t, StrictMono (F t ω) :=
  physical_row_strict_of_realizesHPSDE hP.choose_spec.choose_spec.2.2
    μ X hX hμ x hx h0 F hF hFX hFC

end HuaPickrell
