module

public import InterlacingDiffusions.Stochastic.FellerOneWallNonarrival
public import InterlacingDiffusions.Stochastic.GreaterYRegularStageLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularWallCompactClock

/-! Continuous representatives of actual autonomous right-reflected lower rows.
Only a null event at time zero is changed. Conservativity is the explicit
opposite-end nonarrival input; it is supplied by the checked Feller theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

/-- Geometric representative of the autonomous lower row. The right wall
belongs to its state space. This carrier asserts no fictitious left reflection. -/
structure LowerRow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (I : Set ℝ) (wall : ℝ)
    (y : Ω → Fin (n+1) → ℝ) where
  path : ℝ≥0 → Ω → Fin (n+1) → ℝ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous (fun t => path t ω)
  initial : ∀ ω, path 0 ω = y ω
  domain : ∀ ω t i, path t ω i ∈ insert wall I

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ}
  {E : ScalarOneWallExhaustion I false wall} {y : Ω → Fin (n+1) → ℝ}

/-- Actual right-reflected scalar paths give an all-sample continuous row
on the same basis. The returned equality is simultaneous in time and rank. -/
theorem exists_lowerRow_of_scalarFamilies
    (F : ∀ i, ScalarOneWallFamily P (B i) (hB i) ℱ (hBa i) (hind i) σ d E (fun ω => y ω i))
    (hConservative : ∀ i, ∀ᵐ ω ∂P, (F i).lifetime ω = ⊤)
    (hy : StronglyMeasurable[ℱ 0] y) (hyI : ∀ ω i, y ω i ∈ insert wall I)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    ∃ G : LowerRow ℱ n I wall y,
      ∀ᵐ ω ∂P, ∀ t i, G.path t ω i = (F i).path t ω := by
  classical
  let X (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F i).path t ω
  have hreg (i : Fin (n+1)) : ∀ᵐ ω ∂P,
      Continuous (fun t => X t ω i) ∧ ∀ t, X t ω i ∈ insert wall I := by
    filter_upwards [hConservative i, (F i).path_push_continuousAt_before_lifetime,
      (F i).path_mem_before_lifetime] with ω hTop hc hm
    have ht (t : ℝ≥0) : (t : WithTop ℝ≥0) < (F i).lifetime ω := by
      rw [hTop]; exact WithTop.coe_lt_top t
    exact ⟨continuous_iff_continuousAt.mpr fun t => (hc t (ht t)).1, fun t => hm t (ht t)⟩
  let good : Set Ω := {ω | ∀ i, Continuous (fun t => X t ω i) ∧ ∀ t, X t ω i ∈ insert wall I}
  have hgood : ∀ᵐ ω ∂P, ω ∈ good := ae_all_iff.mpr hreg
  have hg0 : MeasurableSet[ℱ 0] good := (hNull goodᶜ (ae_iff.mp hgood)).of_compl
  let Y (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := if ω ∈ good then X t ω i else y ω i
  have hYa : StronglyAdapted ℱ Y := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((F i).path_adapted t).measurable.piecewise
      ((ℱ.mono (zero_le : 0 ≤ t)) _ hg0)
      (((continuous_apply i).comp_stronglyMeasurable hy).mono (ℱ.mono (zero_le : 0 ≤ t))).measurable
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := by
    apply continuous_pi
    intro i
    by_cases hω : ω ∈ good
    · simpa only [Y,ite_eq_left hω] using (hω i).1
    · simpa only [Y,ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => y ω i))
  have hY0 (ω : Ω) : Y 0 ω = y ω := by
    funext i
    by_cases hω : ω ∈ good
    · simpa only [Y,ite_eq_left hω,X] using (F i).path_initial ω
    · exact ite_eq_right hω
  have hYD (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) : Y t ω i ∈ insert wall I := by
    by_cases hω : ω ∈ good
    · simpa only [Y,ite_eq_left hω] using (hω i).2 t
    · simpa only [Y,ite_eq_right hω] using hyI ω i
  exact ⟨⟨Y,hYa,hYc,hY0,hYD⟩,hgood.mono fun ω hω t i => ite_eq_left hω⟩

/-- The lower first collision includes equality at the observation time. -/
def LowerRow.collisionTime (G : LowerRow ℱ n I wall y) : Ω → WithTop ℝ≥0 :=
  ScalarStartLaw.reflectedFirstCollisionTime G.path

theorem LowerRow.lt_collisionTime_iff (G : LowerRow ℱ n I wall y) (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < G.collisionTime ω ↔ ω ∉ collisionEvent G.path t :=
  ScalarStartLaw.lt_reflectedFirstCollisionTime_iff_of_continuous G.path t ω (G.continuous ω)

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
