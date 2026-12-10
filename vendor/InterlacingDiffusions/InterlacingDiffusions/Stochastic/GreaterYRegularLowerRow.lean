module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperClock
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency

/-! Autonomous physical reflected rows for the greater-Y orientation.
The regular scalar construction supplies the original Brownian equations.
Only an initial null event is changed to obtain continuous compact walls
on every sample. The physical endpoints belong to the state carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- An autonomous lower row reflected at both physical endpoints, with
actual equations on every finite horizon on the given Brownian drivers. -/
structure PhysicalReflectedLowerRow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a d : ℝ → ℝ) (l u : ℝ) (y : Fin (n+1) → ℝ) where
  path : ℝ≥0 → Ω → Fin (n+1) → ℝ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous (fun t => path t ω)
  initial : ∀ ω, path 0 ω = y
  domain : ∀ ω t i, path t ω i ∈ Icc l u
  equation : ∀ (T : ℝ≥0) (i : Fin (n+1)),
    ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) d
      (scalarConstantWall l) (scalarConstantWall u) (fun _ => T)
  equation_path : ∀ T i, (equation T i).path = fun t ω => path t ω i

namespace PhysicalReflectedLowerRow

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}

/-- Construct the actual row from the scalar regular reflecting family;
no regularity of the drift beyond that in the scalar family is added. -/
theorem exists_of_scalarFamilies {E : ScalarTwoRegularExtension a d l u}
    (F : ∀ i, ScalarTwoRegularSiegmundFamily P (B i) (hB i) ℱ (hBa i) (hind i) E)
    (hlu : l < u) (hy : ∀ i, y i ∈ Icc l u)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    ∃ G : PhysicalReflectedLowerRow P n B hB ℱ hBa hind a d l u y,
      ∀ᵐ ω ∂P, ∀ t i, G.path t ω i = ((F i).reflected ⟨y i,hy i⟩).path t ω := by
  classical
  let X (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) :=
    ((F i).reflected ⟨y i,hy i⟩).path t ω
  have hreg (i : Fin (n+1)) : ∀ᵐ ω ∂P,
      Continuous (fun t => X t ω i) ∧ ∀ t, X t ω i ∈ Icc l u :=
    ((F i).reflected ⟨y i,hy i⟩).path_regular E.regular (mem_univ _)
      (by linarith) hlu (by linarith) (subset_univ _)
  let good : Set Ω := {ω | ∀ i, Continuous (fun t => X t ω i) ∧ ∀ t, X t ω i ∈ Icc l u}
  have hgood : ∀ᵐ ω ∂P, ω ∈ good := ae_all_iff.mpr hreg
  have hgood0 : MeasurableSet[ℱ 0] good := (hNull goodᶜ (ae_iff.mp hgood)).of_compl
  let Y (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := if ω ∈ good then X t ω i else y i
  have hYeq : ∀ᵐ ω ∂P, ∀ t i, Y t ω i = X t ω i :=
    hgood.mono fun ω hω _ _ => ite_eq_left hω
  have hYa : StronglyAdapted ℱ Y := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact (((F i).reflected ⟨y i,hy i⟩).path_adapted t).measurable.piecewise
      ((ℱ.mono (zero_le : 0 ≤ t)) _ hgood0) measurable_const
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := by
    apply continuous_pi
    intro i
    by_cases hω : ω ∈ good
    · simpa only [Y,ite_eq_left hω] using (hω i).1
    · simpa only [Y,ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => y i))
  have hY0 (ω : Ω) : Y 0 ω = y := by
    funext i
    by_cases hω : ω ∈ good
    · simp only [Y,ite_eq_left hω,X]
      exact ((F i).reflected ⟨y i,hy i⟩).path_initial E.regular (mem_univ _) (subset_univ _)
        ⟨by linarith [(hy i).1],by linarith [(hy i).2]⟩ ω
    · exact ite_eq_right hω
  have hYD (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) : Y t ω i ∈ Icc l u := by
    by_cases hω : ω ∈ good
    · simpa only [Y,ite_eq_left hω] using (hω i).2 t
    · simpa only [Y,ite_eq_right hω] using hy i
  have hEq (T : ℝ≥0) (i : Fin (n+1)) :
      ∃ S : ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
        (fun z => Real.sqrt (2*a z)) d
        (scalarConstantWall l) (scalarConstantWall u) (fun _ => T),
        S.path = fun t ω => Y t ω i := by
    obtain ⟨S,hS,_,_,_,_⟩ := (F i).exists_sourceReflectedPrefix hlu
      (fun N _ hN => hNull N hN) ⟨y i,hy i⟩ T
    have he : ∀ᵐ ω ∂P, ∀ t, Y t ω i = S.path t ω :=
      hYeq.mono fun ω hω t => (hω t i).trans (congrFun (congrFun hS t) ω).symm
    let Q : ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
        (fun z => Real.sqrt (2*a z)) d
        (scalarConstantWall l) (scalarConstantWall u) (fun _ => T) :=
      { S with
        path := fun t ω => Y t ω i
        adapted := fun t => (continuous_apply i).comp_stronglyMeasurable (hYa t)
        continuous_path := Eventually.of_forall fun ω => (continuous_apply i).comp (hYc ω)
        lower_bound := by
          filter_upwards [he,S.lower_bound] with ω he h t ht
          rw [he t]; exact h t ht
        upper_bound := by
          filter_upwards [he,S.upper_bound] with ω he h t ht
          rw [he t]; exact h t ht
        lower_contact := by
          filter_upwards [he,S.lower_contact] with ω he h
          exact h.mono fun t ht => (he t).trans ht
        upper_contact := by
          filter_upwards [he,S.upper_contact] with ω he h
          exact h.mono fun t ht => (he t).trans ht
        noise_prefix := by
          filter_upwards [he,S.noise_prefix] with ω he h t ht
          rw [he t]; exact h t ht
        drift_prefix := by
          filter_upwards [he,S.drift_prefix] with ω he h t ht
          rw [he t]; exact h t ht
        integral_equation := by
          filter_upwards [he,S.integral_equation] with ω he h t ht
          rw [he t,he 0]; exact h t ht }
    exact ⟨Q,rfl⟩
  choose S hS using hEq
  exact ⟨⟨Y,hYa,hYc,hY0,hYD,S,hS⟩,hYeq⟩

/-- Two regular absorbing primal endpoints give a genuinely reflecting
autonomous dual row. The boundary drift values are the canonical finite
traces, and the interior drift is exactly `deriv a - b`. -/
theorem exists_dual_of_bcPlus {b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hy : ∀ i, y i ∈ Icc l u)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    ∃ E : ScalarTwoRegularExtension a b l u,
      Nonempty (PhysicalReflectedLowerRow P n B hB ℱ hBa hind a E.dualDrift l u y) := by
  obtain ⟨E⟩ := exists_scalarTwoRegularExtension_of_bcPlus R hlu Dₗ Dᵤ
  have hF (i : Fin (n+1)) := exists_scalarTwoRegularSiegmundFamily (hB i) ℱ (hBa i) (hind i)
    (fun N _ hN => hNull N hN) (E.swap Dₗ Dᵤ hlu) hlu
  let F (i : Fin (n+1)) := (hF i).some
  obtain ⟨G,_⟩ := exists_of_scalarFamilies F hlu hy hNull
  exact ⟨E,⟨G⟩⟩

variable (G : PhysicalReflectedLowerRow P n B hB ℱ hBa hind a d l u y)

/-- With conservative scalar reflection the lower death is exactly the
first collision. Physical wall contacts are retained by this clock. -/
def collisionTime : Ω → WithTop ℝ≥0 := ScalarStartLaw.reflectedFirstCollisionTime G.path

theorem lt_collisionTime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < G.collisionTime ω ↔ ω ∉ collisionEvent G.path t :=
  ScalarStartLaw.lt_reflectedFirstCollisionTime_iff_of_continuous G.path t ω (G.continuous ω)

theorem collisionTime_isStoppingTime
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    IsStoppingTime ℱ G.collisionTime :=
  ScalarStartLaw.reflectedFirstCollisionTime_isStoppingTime G.path G.adapted
    (Eventually.of_forall G.continuous) hNull

end PhysicalReflectedLowerRow
end InterlacingDiffusions.Stochastic
