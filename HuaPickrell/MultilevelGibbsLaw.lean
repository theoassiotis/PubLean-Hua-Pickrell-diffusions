module

public import HuaPickrell.MultilevelRowLawMixture
public import HuaPickrell.MultilevelFibreSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueTypedLaw
import Mathlib.Tactic

/-! Internal transport of the actual physical row law to the finite HP
kernel and its simultaneous noncollision event. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace HuaPickrell.Multilevel

universe u

def closedRowReadout (n : ℕ) : interiorStrictChamber (univ : Set ℝ) n → Chamber n :=
  Interior.toChamber ∘ fullLineInteriorEquiv n

theorem measurable_closedRowReadout (n : ℕ) : Measurable (closedRowReadout n) :=
  (measurable_interiorToChamber n).comp (fullLineInteriorEquiv n).measurable

def chamberObservation {n : ℕ} (z : Chamber n) : (Fin n → ℝ) → Chamber n :=
  observationIn z id

theorem measurable_chamberObservation {n : ℕ} (z : Chamber n) :
    Measurable (chamberObservation z) :=
  measurable_observationIn (chamber_measurable n) z measurable_id

theorem chamberObservation_leftInverse {n : ℕ} (z : Chamber n) :
    Function.LeftInverse (chamberObservation z) Subtype.val := by
  intro y
  exact Subtype.ext (observationIn_coe_of_mem z id y.val y.property)

theorem chamberObservation_of_strict_read {n : ℕ} (z : Chamber n)
    (y : interiorStrictChamber (univ : Set ℝ) n) {v : Fin n → ℝ} (hy : y.val = v) :
    chamberObservation z v = closedRowReadout n y := by
  subst v
  exact chamberObservation_leftInverse z (closedRowReadout n y)

def closedObservedRow {Ω : Type*} {n : ℕ}
    (z : interiorStrictChamber (univ : Set ℝ) n) (X : Time → Ω → Fin n → ℝ) :
    Time → Ω → Chamber n :=
  fun t => chamberObservation (closedRowReadout n z) ∘ X t

theorem closedObservedRow_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (z : interiorStrictChamber (univ : Set ℝ) n) (X : Time → Ω → Fin n → ℝ)
    (hX : ∀ t, StronglyMeasurable (X t)) (t : Time) :
    StronglyMeasurable (closedObservedRow z X t) :=
  ((measurable_chamberObservation _).comp (hX t).measurable).stronglyMeasurable

theorem closedObservedRow_eq_of_read {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (z : interiorStrictChamber (univ : Set ℝ) n)
    (X : Time → Ω → Fin n → ℝ) (t : Time)
    (hRead : ∀ᵐ ω ∂μ, (observationIn z id (X t ω)).val = X t ω) :
    closedObservedRow z X t =ᵐ[μ]
      fun ω => closedRowReadout n (observationIn z id (X t ω)) :=
  hRead.mono fun _ h => chamberObservation_of_strict_read _ _ h

/-- Map the physical conditional law to the actual closed HP kernel.
The compatibility premise only concerns strict physical starting states. -/
theorem physicalRow_naturalMarkov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (z : interiorStrictChamber (univ : Set ℝ) n)
    (X : Time → Ω → Fin n → ℝ) (hX : ∀ t, StronglyMeasurable (X t))
    (K : MarkovTransitionFamily (interiorStrictChamber (univ : Set ℝ) n))
    (P : MarkovSemigroup (Chamber n))
    (hKernel : ∀ r t, r ≤ t → ∀ x,
      Measure.map (closedRowReadout n) (K.kernel r t x) =
        P.kernel (t - r) (closedRowReadout n x))
    (hRead : ∀ t, ∀ᵐ ω ∂μ, (observationIn z id (X t ω)).val = X t ω)
    (hPhysical : ∀ r t, r ≤ t → ∀ f : (Fin n → ℝ) → ℝ, Measurable f →
      ∀ C : ℝ≥0, (∀ x, ‖f x‖ ≤ (C : ℝ)) →
        μ[(fun ω => f (X t ω)) | Filtration.natural X hX r] =ᵐ[μ]
          fun ω => ∫ y, f y.val ∂K.kernel r t (observationIn z id (X r ω))) :
    HasNaturalMarkovProperty μ (closedObservedRow z X)
      (closedObservedRow_stronglyMeasurable z X hX) P.transitionFamily := by
  apply hasNaturalMarkovProperty_of_physical_observation μ X hX
    (chamberObservation (closedRowReadout n z)) (measurable_chamberObservation _)
    Subtype.val (chamberObservation_leftInverse _) _ P.transitionFamily
  intro r t hrt f hf C hBound
  filter_upwards [hPhysical r t hrt f hf C hBound, hRead r] with ω hω hr
  have he := chamberObservation_of_strict_read (closedRowReadout n z)
    (observationIn z id (X r ω)) hr
  rw [hω]
  change (∫ y, f y.val ∂K.kernel r t (observationIn z id (X r ω))) =
    ∫ y, f y.val ∂P.kernel (t - r) (chamberObservation (closedRowReadout n z) (X r ω))
  rw [he, ← hKernel r t hrt]
  exact (integral_map (measurable_closedRowReadout n).aemeasurable
    (hf.comp measurable_subtype_coe).aestronglyMeasurable).symm

/-- A continuous physical row with the source conditional transitions has
simultaneous strict order once its kernels match the actual finite HP law. -/
theorem physicalRow_simultaneous_strict {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {s : ℂ}
    (z : interiorStrictChamber (univ : Set ℝ) n)
    (X : Time → Ω → Fin n → ℝ) (hX : ∀ t, StronglyMeasurable (X t))
    (K : MarkovTransitionFamily (interiorStrictChamber (univ : Set ℝ) n))
    (P : MarkovSemigroup (Chamber n)) (hP : IsFiniteHPSemigroup.{u} s n P)
    (hKernel : ∀ r t, r ≤ t → ∀ x,
      Measure.map (closedRowReadout n) (K.kernel r t x) =
        P.kernel (t - r) (closedRowReadout n x))
    (hRead : ∀ t, ∀ᵐ ω ∂μ, (observationIn z id (X t ω)).val = X t ω)
    (hPhysical : ∀ r t, r ≤ t → ∀ f : (Fin n → ℝ) → ℝ, Measurable f →
      ∀ C : ℝ≥0, (∀ x, ‖f x‖ ≤ (C : ℝ)) →
        μ[(fun ω => f (X t ω)) | Filtration.natural X hX r] =ᵐ[μ]
          fun ω => ∫ y, f y.val ∂K.kernel r t (observationIn z id (X r ω)))
    (hCont : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂μ, ∀ t, StrictMono (X t ω) := by
  have hMarkov := physicalRow_naturalMarkov μ z X hX K P hKernel hRead hPhysical
  have h0 : ∀ᵐ ω ∂μ, Strict (closedObservedRow z X 0 ω) := by
    filter_upwards [closedObservedRow_eq_of_read μ z X 0 (hRead 0)] with ω hω
    rw [hω]
    exact (observationIn z id (X 0 ω)).property.1
  have hVal (t : Time) : X t =ᵐ[μ] fun ω => (closedObservedRow z X t ω).val := by
    filter_upwards [closedObservedRow_eq_of_read μ z X t (hRead t), hRead t] with ω hω hr
    rw [hω]
    exact hr.symm
  exact physical_row_strict_of_finiteHPSemigroup_random_initial hP μ
    (closedObservedRow z X) (closedObservedRow_stronglyMeasurable z X hX)
    hMarkov h0 X (fun t => (hX t).measurable) hVal hCont

end HuaPickrell.Multilevel
