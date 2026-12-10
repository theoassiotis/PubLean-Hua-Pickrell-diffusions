module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Projective
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw

/-! Pointwise weak limits of probability rows preserve measurability
of their measure-valued family. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace InterlacingDiffusions.Stochastic

variable {A E Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [MeasurableSpace E]

/-- A Borel sequence of probability rows remains Borel at its pointwise
weak limit. Closed-set approximations avoid any extra assumption on the
topology of the entire space of measures. -/
theorem measurable_probabilityMeasure_limit_of_weak
    [TopologicalSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    (F : ℕ → A → ProbabilityMeasure E) (G : A → ProbabilityMeasure E)
    (hF : ∀ n, Measurable (fun x => (F n x : Measure E)))
    (hG : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Measurable (fun x => (G x : Measure E)) := by
  have hb : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom {s | IsClosed s} := by
    exact (BorelSpace.measurable_eq (α := E)).trans borel_eq_generateFrom_isClosed
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hb isPiSystem_isClosed
  intro D hD
  have hD' : IsClosed D := hD
  apply measurable_of_tendsto_metrizable
    (f := fun k x => ∫⁻ y, hD'.apprSeq k y ∂(G x : Measure E))
  · intro k
    apply measurable_of_tendsto_metrizable
      (f := fun n x => ∫⁻ y, hD'.apprSeq k y ∂(F n x : Measure E))
    · intro n
      exact (Measure.measurable_lintegral (ENNReal.continuous_coe.measurable.comp (hD'.apprSeq k).continuous.measurable)).comp (hF n)
    · exact tendsto_pi_nhds.mpr fun x =>
        (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (hD'.apprSeq k)).continuousAt.tendsto.comp
          (hG x)
  · exact tendsto_pi_nhds.mpr fun x => HasOuterApproxClosed.tendsto_lintegral_apprSeq hD' (G x : Measure E)

/-- The law of a per-row probability limit is measurable if the laws
of the approximating readouts are measurable. -/
theorem measurable_readout_law_of_tendstoInMeasure [PseudoEMetricSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    (ν : A → Measure Ω) [∀ x, IsProbabilityMeasure (ν x)]
    (F : ℕ → A → Ω → E) (G : A → Ω → E)
    (hFm : ∀ n x, AEMeasurable (F n x) (ν x))
    (hF : ∀ n, Measurable (fun x => (ν x).map (F n x)))
    (hG : ∀ x, TendstoInMeasure (ν x) (fun n => F n x) atTop (G x)) :
    Measurable (fun x => (ν x).map (G x)) := by
  let P (n : ℕ) (x : A) : ProbabilityMeasure E :=
    ⟨(ν x).map (F n x),(Measure.isProbabilityMeasure_map_iff (hFm n x)).2 inferInstance⟩
  let Q (x : A) : ProbabilityMeasure E :=
    ⟨(ν x).map (G x),(Measure.isProbabilityMeasure_map_iff ((hG x).aemeasurable (fun n => hFm n x))).2 inferInstance⟩
  exact measurable_probabilityMeasure_limit_of_weak P Q hF fun x =>
    ((hG x).tendstoInDistribution (fun n => hFm n x)).tendsto

/-- Borel measurability of every finite evaluation law yields Borel
measurability of the law on the continuous path space. -/
theorem measurable_continuousPathLaw_of_finite_evaluations
    {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [BorelSpace E]
    (ν : A → Measure C(T,E)) [∀ x, IsProbabilityMeasure (ν x)]
    (h : ∀ S : Finset T,
      Measurable (fun x => (ν x).map (fun p (j : S) => p j.val))) :
    Measurable ν := by
  let ev (p : C(T,E)) (t : T) := p t
  have hev : Measurable ev := Measurable.of_eval ContinuousMap.measurable_eval
  have hPath : Measurable (fun x => (ν x).map ev) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_measurableCylinders (α := fun _ : T => E)).symm isPiSystem_measurableCylinders
    intro B hB
    obtain ⟨S,U,hU,rfl⟩ := (mem_measurableCylinders B).mp hB
    have he (x : A) : (ν x).map ev (cylinder S U) = (ν x).map (fun p (j : S) => p j.val) U := by
      rw [Measure.map_apply hev hU.cylinder,
        Measure.map_apply (Measurable.of_eval fun j => ContinuousMap.measurable_eval j.val) hU]
      rfl
    simp_rw [he]
    exact (Measure.measurable_coe hU).comp (h S)
  apply Measure.measurable_of_measurable_coe
  intro D hD
  have he : (inferInstance : MeasurableSpace C(T,E)) = MeasurableSpace.comap ev inferInstance := by
    simpa only [MeasurableSpace.comap_id,id_eq,ev] using
      ContinuousPathHorizon.comap_continuousMap_eq_comap_evaluations (id : C(T,E) → C(T,E))
  have hm : MeasurableSet[MeasurableSpace.comap ev inferInstance] D := he ▸ hD
  obtain ⟨U,hU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hm
  simp_rw [← Measure.map_apply hev hU]
  exact (Measure.measurable_coe hU).comp hPath

end InterlacingDiffusions.Stochastic
