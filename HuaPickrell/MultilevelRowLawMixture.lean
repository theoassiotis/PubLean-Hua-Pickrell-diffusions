module

public import HuaPickrell.MultilevelRowLaw
public import InterlacingDiffusions.Stochastic.ContinuousPathLawMeasurableRaw
public import InterlacingDiffusions.Kernel.MarkovInitialMixture

/-! Random-start HP reference laws for the §6.1 collision-clock argument.
The reference kernel is constructed from the existing deterministic-start
HP realizations. Measurability follows from their actual Markov FDD.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace HuaPickrell

universe u

/-- A process with measurable evaluations and almost surely continuous paths
has a measurable continuous-path version on the same probability space. -/
theorem exists_measurable_continuousPath
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) (e : E) (X : Time → Ω → E) (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) :
    ∃ F : Ω → C(Time, E), Measurable F ∧ ∀ᵐ ω ∂μ, ∀ t, F ω t = X t ω := by
  classical
  obtain ⟨N, hNsub, hNm, hNmeas⟩ :=
    exists_measurable_superset μ {ω | ¬Continuous (fun t => X t ω)}
  have hNzero : μ N = 0 := hNmeas.trans (ae_iff.mp hc)
  let W (t : Time) (ω : Ω) := if ω ∈ N then e else X t ω
  have hWc (ω : Ω) : Continuous (fun t => W t ω) := by
    by_cases hω : ω ∈ N
    · simpa only [W, ite_eq_left hω] using (continuous_const : Continuous (fun _ : Time => e))
    · have hh : Continuous (fun t => X t ω) := by
        by_contra hbad
        exact hω (hNsub hbad)
      simpa only [W, ite_eq_right hω] using hh
  let F (ω : Ω) : C(Time, E) := ⟨fun t => W t ω, hWc ω⟩
  refine ⟨F, ContinuousMap.measurable_iff_eval.mpr (fun t =>
    measurable_const.piecewise hNm (hm t)), ?_⟩
  filter_upwards [show ∀ᵐ ω ∂μ, ω ∉ N from ae_iff.mpr (by simpa using hNzero)] with ω hω t
  exact ite_eq_right hω

private theorem markovFDD_map_continuousPath
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}
    {ν : Measure E} {P : InterlacingDiffusions.MarkovTransitionFamily E}
    (X : Time → Ω → E) (hX : InterlacingDiffusions.HasMarkovFiniteDimensionalLaws μ X ν P)
    (F : Ω → C(Time, E)) (hF : Measurable F)
    (hFX : ∀ᵐ ω ∂μ, ∀ t, F ω t = X t ω) :
    InterlacingDiffusions.HasMarkovFiniteDimensionalLaws (μ.map F) (fun t p => p t) ν P := by
  have hX' : InterlacingDiffusions.HasMarkovFiniteDimensionalLaws μ (fun t ω => F ω t) ν P :=
    hX.congr_observations fun t => hFX.mono fun ω hω => (hω t).symm
  intro ts hs t ht U hU
  have hC := InterlacingDiffusions.measurableSet_markovCylinder
    (fun t (p : C(Time, E)) => p t) ContinuousMap.measurable_eval ts U hU
  rw [Measure.restrict_map hF hC, Measure.map_map (ContinuousMap.measurable_eval t) hF]
  exact hX' ts hs t ht U hU

/-- The simultaneous strict-order event is Borel in continuous path space. -/
theorem measurableSet_forall_strict_continuousPath (n : ℕ) :
    MeasurableSet {p : C(Time, Chamber n) | ∀ t, Strict (p t)} := by
  have he : {p : C(Time, Chamber n) | ∀ t, Strict (p t)} =
      ⋂ m : ℕ, {p : C(Time, Chamber n) |
        MapsTo p (Icc 0 (m : Time)) {x | Strict x}} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, MapsTo]
    constructor
    · exact fun h _ t _ => h t
    · intro h t
      obtain ⟨m, hm⟩ := exists_nat_ge t
      exact h m ⟨zero_le, hm⟩
  rw [he]
  exact MeasurableSet.iInter fun m =>
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (isOpen_setOf_strict n)).measurableSet

/-- Every deterministic HP start has an actual probability law on continuous
paths with the HP FDD; a strict start gives simultaneous strict order. -/
theorem exists_hp_continuousPath_law
    {n : ℕ} {s : ℂ} {P : MarkovSemigroup (Chamber n)}
    (hP : RealizesHPSDE.{u} s n P) (x : Chamber n) :
    ∃ Q : Measure C(Time, Chamber n), IsProbabilityMeasure Q ∧
      InterlacingDiffusions.HasMarkovFiniteDimensionalLaws Q (fun t p => p t)
        (Measure.dirac x) P.transitionFamily ∧
      (Strict x → ∀ᵐ p ∂Q, ∀ t, Strict (p t)) := by
  obtain ⟨Ω, m, μ, hμ, ⟨D⟩⟩ := exists_brownianBasis.{u} n
  let _ : MeasurableSpace Ω := m
  have : IsProbabilityMeasure μ := hμ
  obtain ⟨X, hX, hMarkov⟩ := hP Ω μ D x
  have hXm (t : Time) : Measurable (X t) :=
    ((hX.1.1.adapted t).mono (D.filtration.le t)).measurable
  obtain ⟨F, hF, hFX⟩ := exists_measurable_continuousPath μ x X hXm hX.1.1.continuous
  have hInit : μ.map (X 0) = Measure.dirac x := by
    rw [Measure.map_congr hX.1.1.initial]
    simp
  have hFDD := InterlacingDiffusions.hasMarkovFiniteDimensionalLaws_of_earlier_event
    μ (Measure.dirac x) P.transitionFamily D.filtration X
    (fun t => (hX.1.1.adapted t).measurable) hInit
    (hMarkov.future_law fun t => (hX.1.1.adapted t).measurable)
  refine ⟨μ.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance,
    markovFDD_map_continuousPath X hFDD F hF hFX, ?_⟩
  intro hx
  apply (ae_map_iff hF.aemeasurable (measurableSet_forall_strict_continuousPath n)).mpr
  filter_upwards [hFX, hX.1.1.initial, hX.2.1] with ω hω hω₀ hωS t
  rw [hω t]
  by_cases ht : t = 0
  · simpa only [ht, hω₀] using hx
  · exact hωS t (pos_iff_ne_zero.mpr ht)

/-- Deterministic HP path laws assemble into a genuine measurable Markov
kernel. Measurability is produced from FDD, not imposed on a chosen solution. -/
theorem exists_hp_continuousPath_kernel
    {n : ℕ} {s : ℂ} {P : MarkovSemigroup (Chamber n)}
    (hP : RealizesHPSDE.{u} s n P) :
    ∃ Q : Kernel (Chamber n) C(Time, Chamber n), IsMarkovKernel Q ∧
      (∀ x, InterlacingDiffusions.HasMarkovFiniteDimensionalLaws (Q x) (fun t p => p t)
        (Measure.dirac x) P.transitionFamily) ∧
      (∀ x, Strict x → ∀ᵐ p ∂Q x, ∀ t, Strict (p t)) := by
  classical
  choose Q hQprob hQFDD hQstrict using exists_hp_continuousPath_law hP
  have (x : Chamber n) : IsProbabilityMeasure (Q x) := hQprob x
  have hQm : Measurable Q :=
    InterlacingDiffusions.Stochastic.ContinuousPathHorizon.measurable_continuousPathLaw_of_markovFDD_observation_ae
      Q Kernel.id P.transitionFamily id measurable_id
      (fun _ t p => p t) (fun _ t => ContinuousMap.measurable_eval t)
      (fun _ _ => Eventually.of_forall fun _ => rfl)
      (fun x => by simpa only [Kernel.id_apply] using hQFDD x)
  let K : Kernel (Chamber n) C(Time, Chamber n) := ⟨Q, hQm⟩
  exact ⟨K, ⟨fun x => hQprob x⟩, hQFDD, hQstrict⟩

/-- Arbitrary strict initial distributions are covered. A continuous physical
row with the actual HP natural Markov kernel has no same-row collision on
one event for all times. This constructs and mixes its HP reference law. -/
theorem physical_row_strict_of_realizesHPSDE_random_initial
    {n : ℕ} {s : ℂ} {P : MarkovSemigroup (Chamber n)}
    (hP : RealizesHPSDE.{u} s n P)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → Chamber n) (hX : ∀ t, StronglyMeasurable (X t))
    (hμ : InterlacingDiffusions.HasNaturalMarkovProperty μ X hX P.transitionFamily)
    (h0 : ∀ᵐ ω ∂μ, Strict (X 0 ω))
    (F : Time → Ω → Fin n → ℝ) (hF : ∀ t, Measurable (F t))
    (hFX : ∀ t, F t =ᵐ[μ] fun ω => (X t ω).val)
    (hFC : ∀ᵐ ω ∂μ, Continuous (fun t => F t ω)) :
    ∀ᵐ ω ∂μ, ∀ t, StrictMono (F t ω) := by
  obtain ⟨Q, hQmarkov, hQFDD, hQstrict⟩ := exists_hp_continuousPath_kernel hP
  have : IsMarkovKernel Q := hQmarkov
  let init := μ.map (X 0)
  have : IsProbabilityMeasure init :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).measurable.aemeasurable).mpr inferInstance
  let ν := Q ∘ₘ init
  have hFDD : InterlacingDiffusions.HasMarkovFiniteDimensionalLaws ν
      (fun t (p : C(Time, Chamber n)) => p t) init P.transitionFamily := by
    have h := InterlacingDiffusions.hasMarkovFiniteDimensionalLaws_initialMixture
      init Q Kernel.id (fun t (p : C(Time, Chamber n)) => p t)
      ContinuousMap.measurable_eval P.transitionFamily
      (Eventually.of_forall fun x => by simpa only [Kernel.id_apply] using hQFDD x)
    simpa only [Measure.id_comp] using h
  have hY (t : Time) : StronglyMeasurable (fun p : C(Time, Chamber n) => p t) :=
    (ContinuousMap.measurable_eval t).stronglyMeasurable
  have hν := InterlacingDiffusions.hasNaturalMarkovProperty_of_markovFDD
    ν init P.transitionFamily (fun t (p : C(Time, Chamber n)) => p t) hY hFDD
  have hInit : ∀ᵐ x ∂init, Strict x :=
    (ae_map_iff (hX 0).aemeasurable (isOpen_setOf_strict n).measurableSet).mpr h0
  have hStrict : ∀ᵐ p ∂ν, ∀ t, Strict (p t) :=
    Measure.ae_comp_of_ae_ae (measurableSet_forall_strict_continuousPath n)
      (hInit.mono fun x hx => hQstrict x hx)
  exact physical_row_strict_of_common_natural_markov μ ν P X
    (fun t (p : C(Time, Chamber n)) => p t) hX hY hμ hν hFDD.initial.symm
    F hF hFX hFC (Eventually.of_forall fun p => p.continuous) hStrict

/-- The random-start noncollision transport for the actual finite HP kernel. -/
theorem physical_row_strict_of_finiteHPSemigroup_random_initial
    {n : ℕ} {s : ℂ} {P : MarkovSemigroup (Chamber n)}
    (hP : IsFiniteHPSemigroup.{u} s n P)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → Chamber n) (hX : ∀ t, StronglyMeasurable (X t))
    (hμ : InterlacingDiffusions.HasNaturalMarkovProperty μ X hX P.transitionFamily)
    (h0 : ∀ᵐ ω ∂μ, Strict (X 0 ω))
    (F : Time → Ω → Fin n → ℝ) (hF : ∀ t, Measurable (F t))
    (hFX : ∀ t, F t =ᵐ[μ] fun ω => (X t ω).val)
    (hFC : ∀ᵐ ω ∂μ, Continuous (fun t => F t ω)) :
    ∀ᵐ ω ∂μ, ∀ t, StrictMono (F t ω) :=
  physical_row_strict_of_realizesHPSDE_random_initial hP.choose_spec.choose_spec.2.2
    μ X hX hμ h0 F hF hFX hFC

end HuaPickrell
