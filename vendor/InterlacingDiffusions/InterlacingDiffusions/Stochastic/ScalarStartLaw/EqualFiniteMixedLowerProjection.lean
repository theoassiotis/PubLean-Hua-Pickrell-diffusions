module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedStageGluing
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedPhysicalLower

/-! The actual lower projection with the literal source collision
and absorbing events. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ s) P}

namespace StageSequence

variable {a b d : ℝ → ℝ} {l u c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d l u c x y)

local notation "Y" => LowerFamily.path C.lower
local notation "τ" => C.jointLifetime
local notation "Idx" => (Fin (n+1) ⊕ Fin (n+1))

/-- Projecting the actual stopped vector onto the lower row retains
exactly its own autonomous scalar and collision clocks. -/
theorem map_killedLaw_lower (t : ℝ≥0) :
    Measure.map (fun z : Idx → ℝ => fun i => z (.inr i)) (C.killedLaw t) =
      ScalarStartLaw.lifetimeCollisionKilledLaw P Y (fun i => (C.lower i).lifetime) t := by
  rw [C.killedLaw_eq_source_event t,Measure.map_map
    (Measurable.of_eval fun i => measurable_pi_apply (.inr i))
    ((C.blockPath_adapted t).mono (ℱ.le t)).measurable]
  rfl

variable (E : ScalarTwoRegularExtension a d l u)
  (Z : LowerPhysicalFamily (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (y := y) E)

local notation "physical" => lowerPhysicalPath E Z

/-- The projection is represented by the actual physical lower paths
killed at their first collision or right absorption. -/
theorem map_killedLaw_lower_eq_physical (hlu : l < u)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) (t : ℝ≥0) :
    Measure.map (fun z : Idx → ℝ => fun i => z (.inr i)) (C.killedLaw t) =
      Measure.map (physical t) (P.restrict
        ((collisionEvent physical t)ᶜ ∩ {ω | ∀ s ≤ t, ∀ i, physical s ω i < u})) := by
  have hObs := ((C.blockPath_adapted t).mono (ℱ.le t)).measurable
  have hEvent : {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[P]
      ((collisionEvent physical t)ᶜ ∩ {ω | ∀ s ≤ t, ∀ i, physical s ω i < u}) :=
    (C.lt_jointLifetime_iff_physical_lower E Z hlu hNull).mono fun _ h => propext (h t)
  have hSurv : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} := by
    rw [show {ω | (t : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (t : WithTop ℝ≥0)}ᶜ by ext ω; simp]
    exact (ℱ.le t _ (C.jointLifetime_isStoppingTime t)).compl
  have hSame : Y t =ᵐ[P.restrict {ω | (t : WithTop ℝ≥0) < τ ω}] physical t := by
    apply (ae_restrict_iff' hSurv).mpr
    filter_upwards [C.lowerPhysical_scalarLifetime E Z hlu hNull,C.lt_jointLifetime_iff_no_collision]
      with ω hZ hLive h
    funext i
    exact (hZ i).2.1 t (((hLive t).mp h).2 i)
  rw [StageSequence.killedLaw,Measure.map_map
    (Measurable.of_eval fun i => measurable_pi_apply (.inr i)) hObs,
    ← Measure.restrict_congr_set hEvent]
  exact Measure.map_congr hSame

end StageSequence
end InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
