module

public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import InterlacingDiffusions.Stochastic.StoppedConditionalMean

/-! The strict alive event of a raw closed exit has an earlier-filtration
representative. A conditional stopped increment can be written on this
event with the original value at the deterministic earlier time. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The strict survival event has an original-past representative even
when the sensor's paths are continuous only almost surely. -/
theorem exists_past_event_ae_eq_strict_closedExit_survival
    (ℱ : Filtration ℝ≥0 mΩ) (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun r => q r ω)) (T s : ℝ≥0) :
    ∃ A : Set Ω, MeasurableSet[ℱ s] A ∧ A =ᵐ[P] {ω | s < boundedClosedExitTime q T ω} := by
  by_cases hs : s < T
  · refine ⟨(closedPrefixEvent q s)ᶜ, (closedPrefixEvent_measurable ℱ q hqa s).compl,?_⟩
    filter_upwards [hqc] with ω hw
    change (ω ∉ closedPrefixEvent q s) = (s < boundedClosedExitTime q T ω)
    rw [← boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous q T s hs ω hw,not_le]
  · refine ⟨∅,@MeasurableSet.empty Ω (ℱ s),Eventually.of_forall fun ω => ?_⟩
    change False = (s < boundedClosedExitTime q T ω)
    exact (propext (iff_false_intro
      (not_lt_of_ge ((boundedClosedExitTime_le q T ω).trans (le_of_not_gt hs))))).symm

/-- For a stopped increment, paths already stopped at the past time
contribute zero. Restrict to strict survival and evaluate the earlier
term at the original deterministic time. -/
theorem setIntegral_live_increment_eq_zero_of_stopped
    (κ : Ω → ℝ≥0) (U : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (hAlive : NullMeasurableSet {ω | s < κ ω} P)
    (A : Set Ω) (hA : MeasurableSet A)
    (hI : Integrable (fun ω => U (min t (κ ω)) ω-U (min s (κ ω)) ω) P)
    (hMean : (∫ ω in A, U (min t (κ ω)) ω-U (min s (κ ω)) ω ∂P) = 0) :
    let L := A ∩ {ω | s < κ ω}
    let D (ω : Ω) := U (min t (κ ω)) ω-U s ω
    IntegrableOn D L P ∧ (∫ ω in L, D ω ∂P) = 0 := by
  let L := A ∩ {ω | s < κ ω}
  let D (ω : Ω) := U (min t (κ ω)) ω-U s ω
  let E (ω : Ω) := U (min t (κ ω)) ω-U (min s (κ ω)) ω
  have hD : D =ᵐ[P.restrict L] E := by
    filter_upwards [ae_restrict_mem₀ (hA.nullMeasurableSet.inter hAlive)] with ω hω
    change U (min t (κ ω)) ω-U s ω = U (min t (κ ω)) ω-U (min s (κ ω)) ω
    have hs : s ≤ κ ω := (show s < κ ω from hω.2).le
    rw [min_eq_left hs]
  have hL : (∫ ω in A, E ω ∂P) = ∫ ω in L, E ω ∂P :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA inter_subset_left
      (fun ω hω => by
        have hs : κ ω ≤ s := le_of_not_gt (fun h => hω.2 ⟨hω.1,h⟩)
        simp only [E,min_eq_right (hs.trans hst),min_eq_right hs,sub_self])
  exact ⟨hI.integrableOn.congr hD.symm,(integral_congr_ae hD).trans (hL.symm.trans hMean)⟩

variable [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)

/-- The actual local integral evaluated from the deterministic earlier
time has zero set mean on the strict survival part of any past event. -/
theorem continuousLocalIto_closed_exit_setIntegral_live_increment_zero
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun r => K r ω))
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun r => q r ω))
    (T s t : ℝ≥0) (hst : s ≤ t) (C : ℝ≥0)
    (hBound : ∀ᵐ ω ∂P, ∀ r ≤ min t (boundedClosedExitTime q T ω), ‖K r ω‖ ≤ (C : ℝ))
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let κ := boundedClosedExitTime q T
    let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
    let L := A ∩ {ω | s < κ ω}
    let D (ω : Ω) := J (min t (κ ω)) ω-J s ω
    IntegrableOn D L P ∧ (∫ ω in L, D ω ∂P) = 0 := by
  obtain ⟨S,hS,hEq⟩ := exists_past_event_ae_eq_strict_closedExit_survival ℱ q hqa hqc T s
  have hLive := (ℱ.le s _ hS).nullMeasurableSet.congr hEq
  have h := continuousLocalIto_closed_exit_prefix_setIntegral_increment_zero hB ℱ hBa hind
    K hKa hKc q hqa hqc T s t hst C hBound A hA
  exact setIntegral_live_increment_eq_zero_of_stopped _ _ hst hLive A (ℱ.le s _ hA) h.1 h.2

end InterlacingDiffusions.Stochastic
