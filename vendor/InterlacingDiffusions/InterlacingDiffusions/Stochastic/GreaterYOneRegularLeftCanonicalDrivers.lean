module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftCanonicalReflection
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalCouplingLaw

/-! Independence of the original reflected drivers after spatial reflection
of the complete continuous trajectory law. -/
@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace InterlacingDiffusions.Stochastic
open ContinuousPathHorizon

theorem reverseGreaterY_canonicalDrivers_of_horizon_laws
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
    (ν : Measure C(ℝ≥0,ReflectedPathValues (Fin n) (Fin (n+1)))) [IsProbabilityMeasure ν]
    (Q : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (Q j)]
    (F : ∀ j : ℕ, Ω → Segment (ReflectedPathValues (Fin n) (Fin (n+1))) j)
    (hF : ∀ j, Measurable (F j))
    (hν : ∀ j, ν.map (ContinuousPathHorizon.restrict j) = (Q j).map (F j))
    (Z : ℝ≥0 → Ω → (Fin n → ℝ) × (Fin (n+1) → ℝ))
    (L U : ℝ≥0 → Ω → Fin n → ℝ) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hEq : ∀ j : ℕ, ∀ᵐ ω ∂Q j, ∀ t : Iic (j : ℝ≥0),
      F j ω t = reflectedPathValues Z L U B t ω)
    (hZ : StronglyAdapted ℱ Z) (hL : StronglyAdapted ℱ L) (hU : StronglyAdapted ℱ U)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hVec : ∀ (j : ℕ) (s t : ℝ≥0), s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (fun i => B i t ω)-(fun i => B i s ω)) inferInstance)
      (ℱ s) (Q j))
    (hDrivers : ∀ j : ℕ, iIndepFun (fun i ω t => B i t ω) (Q j))
    (hLower : ∀ j : ℕ, IndepFun (fun ω t i => B i t ω) (fun ω t => (Z t ω).2) (Q j)) :
    let μ := ν.map (greaterYReverseReflectedPath n)
    (∀ s t : ℝ≥0, s ≤ t → Indep
      (MeasurableSpace.comap (fun f : C(ℝ≥0,ReflectedPathValues (Fin n) (Fin (n+1))) =>
        canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
      (canonicalFiltration s) μ) ∧
    iIndepFun (fun i (f : C(ℝ≥0,ReflectedPathValues (Fin n) (Fin (n+1)))) =>
      (canonicalReflectedDriver i).comp f) μ ∧
    IndepFun (fun f : C(ℝ≥0,ReflectedPathValues (Fin n) (Fin (n+1))) =>
      canonicalReflectedDriverVector.comp f) (fun f => canonicalReflectedLowerRow.comp f) μ := by
  intro μ
  let e := greaterYReverseReflectedValue n
  let ec : C(ReflectedPathValues (Fin n) (Fin (n+1)),
      ReflectedPathValues (Fin n) (Fin (n+1))) := ⟨e,e.continuous⟩
  let Fr (j : ℕ) (ω : Ω) : Segment (ReflectedPathValues (Fin n) (Fin (n+1))) j :=
    ec.comp (F j ω)
  have hFr (j : ℕ) : Measurable (Fr j) :=
    (ContinuousMap.continuous_postcomp ec).measurable.comp (hF j)
  have hLaw (j : ℕ) :
      (ν.map (greaterYReverseReflectedPath n)).map (ContinuousPathHorizon.restrict j) =
        (Q j).map (Fr j) := by
    rw [Measure.map_map (measurable_restrict j) (greaterYReverseReflectedPath n).measurable]
    have hComp : (ContinuousPathHorizon.restrict j) ∘ greaterYReverseReflectedPath n =
        (fun f : Segment (ReflectedPathValues (Fin n) (Fin (n+1))) j => ec.comp f) ∘
          ContinuousPathHorizon.restrict j := rfl
    rw [hComp,← Measure.map_map (ContinuousMap.continuous_postcomp ec).measurable
      (measurable_restrict j),hν j,
      Measure.map_map (ContinuousMap.continuous_postcomp ec).measurable (hF j)]
    rfl
  let Wr := fun t ω => e (reflectedPathValues Z L U B t ω)
  have hEqr (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t : Iic (j : ℝ≥0), Fr j ω t = Wr t ω :=
    (hEq j).mono fun _ h t => congrArg e (h t)
  have hDist (j : ℕ) : IdentDistrib (Fr j) (ContinuousPathHorizon.restrict j) (Q j) μ :=
    ⟨(hFr j).aemeasurable,(measurable_restrict j).aemeasurable,(hLaw j).symm⟩
  have hWr : StronglyAdapted ℱ Wr := fun t =>
    e.continuous.comp_stronglyMeasurable (reflectedPathValues_adapted hZ hL hU hBa t)
  have hVr (j : ℕ) (s t : ℝ≥0) (hst : s ≤ t) : Indep
      (MeasurableSpace.comap (fun ω => canonicalReflectedDriverVector (Wr t ω)-
        canonicalReflectedDriverVector (Wr s ω)) inferInstance) (ℱ s) (Q j) := by
    let r (x : Fin n → ℝ) := fun (i : Fin n) => -x i.rev
    have hr : Measurable r := Measurable.of_eval fun i => (measurable_pi_apply i.rev).neg
    have he : (fun ω => canonicalReflectedDriverVector (Wr t ω)-
        canonicalReflectedDriverVector (Wr s ω)) =
        r ∘ (fun ω => (fun i => B i t ω)-(fun i => B i s ω)) := by
      funext ω i
      change -B i.rev t ω - -B i.rev s ω = -(B i.rev t ω-B i.rev s ω)
      ring
    rw [he,← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hVec j s t hst)
      (MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hr))
  have hDr (j : ℕ) : iIndepFun (fun i ω t => canonicalReflectedDriver i (Wr t ω)) (Q j) := by
    have hm : Measurable (fun f : ℝ≥0 → ℝ => -f) :=
      Measurable.of_eval fun t => (measurable_pi_apply t).neg
    exact (iIndepFun.precomp Fin.rev_injective (hDrivers j)).comp (fun _ f => -f) (fun _ => hm)
  have hLr (j : ℕ) : IndepFun (fun ω t => canonicalReflectedDriverVector (Wr t ω))
      (fun ω t => canonicalReflectedLowerRow (Wr t ω)) (Q j) := by
    let rd (f : ℝ≥0 → Fin n → ℝ) := fun t (i : Fin n) => -f t i.rev
    let ry (f : ℝ≥0 → Fin (n+1) → ℝ) := fun t (i : Fin (n+1)) => -f t i.rev
    have hd : Measurable rd := by
      apply Measurable.of_eval
      intro t
      apply Measurable.of_eval
      intro i
      change Measurable (fun f : ℝ≥0 → Fin n → ℝ => -f t i.rev)
      have h₁ : Measurable (fun f : ℝ≥0 → Fin n → ℝ => f t) := measurable_pi_apply t
      have h₂ : Measurable (fun x : Fin n → ℝ => x i.rev) := measurable_pi_apply i.rev
      exact (h₂.comp h₁).neg
    have hy : Measurable ry := by
      apply Measurable.of_eval
      intro t
      apply Measurable.of_eval
      intro i
      change Measurable (fun f : ℝ≥0 → Fin (n+1) → ℝ => -f t i.rev)
      have h₁ : Measurable (fun f : ℝ≥0 → Fin (n+1) → ℝ => f t) := measurable_pi_apply t
      have h₂ : Measurable (fun x : Fin (n+1) → ℝ => x i.rev) := measurable_pi_apply i.rev
      exact (h₂.comp h₁).neg
    exact (hLower j).comp hd hy
  exact ⟨vector_increment_indep_canonicalFiltration_of_windows Q Wr Fr hEqr hDist
      canonicalReflectedDriverVector ℱ hWr hVr,
    iIndepFun_components_of_horizon_laws μ Q Fr hFr hLaw Wr hEqr canonicalReflectedDriver hDr,
    indepFun_components_of_horizon_laws μ Q Fr hFr hLaw Wr hEqr
      canonicalReflectedDriverVector canonicalReflectedLowerRow hLr⟩

end InterlacingDiffusions.Stochastic
