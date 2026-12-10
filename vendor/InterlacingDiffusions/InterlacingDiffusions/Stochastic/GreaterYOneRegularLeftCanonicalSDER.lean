module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftCanonicalReflection
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftCanonicalHorizons
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalCouplingLaw

/-! The reflected full trajectory law inherits the original one-wall
SDER from the same genuine finite horizons. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic
open ContinuousPathHorizon

/-- Exact spatial reflection of the canonical law assembled from genuine
original-driver horizons. No change of the probability law on those
horizons or of either contact regulator is required. -/
theorem hasCanonicalOneWallReflectedSDER_reverseGreaterY_of_horizons
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {isLower : Bool} {wall : ℝ} (D : ScalarRegularEndpointLimits a b I wall)
    (hPhysical : IsLocallyClosed (insert wall I))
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
    (hB : ∀ (j : ℕ) i, IsBrownianReal (B i) (Q j))
    (hind : ∀ (j : ℕ) i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) (Q j))
    (C : ∀ j : ℕ, ReflectedContactHorizon (Q j) (hB j) ℱ hBa (hind j) a b
      (oneWallLowerContactGap (InterlacingWallIndices.greaterY n) isLower wall)
      (oneWallUpperContactGap (InterlacingWallIndices.greaterY n) isLower wall) Z (j : ℝ≥0))
    (hPush : ∀ j : ℕ, (C j).lowerPush = L ∧ (C j).upperPush = U)
    (hX : ∀ (j : ℕ), ∀ᵐ ω ∂Q j, ∀ t ≤ (j : ℝ≥0), ∀ i, (Z t ω).1 i ∈ insert wall I) :
    HasCanonicalOneWallReflectedSDER (ν.map (greaterYReverseReflectedPath n))
      (fun z => a (-z)) (fun z => -b (-z)) ((fun z : ℝ => -z) ⁻¹' I)
      (InterlacingWallIndices.greaterY n) (!isLower) (-wall) := by
  let e := greaterYReverseReflectedValue n
  let ec : C(ReflectedPathValues (Fin n) (Fin (n+1)),
      ReflectedPathValues (Fin n) (Fin (n+1))) := ⟨e,e.continuous⟩
  let Zr : ℝ≥0 → Ω → (Fin n → ℝ) × (Fin (n+1) → ℝ) := fun t ω => ((fun i => -(Z t ω).1 i.rev), (fun i => -(Z t ω).2 i.rev))
  let Lr : ℝ≥0 → Ω → Fin n → ℝ := fun t ω i => U t ω i.rev
  let Ur : ℝ≥0 → Ω → Fin n → ℝ := fun t ω i => L t ω i.rev
  let Br : Fin n → ℝ≥0 → Ω → ℝ := fun i => -(B i.rev)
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
  have hPhysicalr : IsLocallyClosed (insert (-wall) ((fun z : ℝ => -z) ⁻¹' I)) := by
    have hs : (fun z : ℝ => -z) ⁻¹' insert wall I =
        insert (-wall) ((fun z : ℝ => -z) ⁻¹' I) := by
      ext z
      simp only [mem_preimage,mem_insert_iff,neg_eq_iff_eq_neg]
    rw [← hs]
    exact hPhysical.preimage continuous_neg
  have hEqr (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t : Iic (j : ℝ≥0),
      Fr j ω t = reflectedPathValues Zr Lr Ur Br t ω := by
    filter_upwards [hEq j] with ω h t
    exact congrArg e (h t)
  have hZr : StronglyAdapted ℱ Zr := by
    intro t
    exact ((continuous_pi fun (i : Fin n) =>
      ((continuous_apply i.rev).comp continuous_fst).neg).prodMk
      (continuous_pi fun (i : Fin (n+1)) =>
        ((continuous_apply i.rev).comp continuous_snd).neg)).comp_stronglyMeasurable (hZ t)
  have hLr : StronglyAdapted ℱ Lr := by
    intro t
    exact (continuous_pi fun (i : Fin n) => continuous_apply i.rev).comp_stronglyMeasurable (hU t)
  have hUr : StronglyAdapted ℱ Ur := by
    intro t
    exact (continuous_pi fun (i : Fin n) => continuous_apply i.rev).comp_stronglyMeasurable (hL t)
  have hPushr (j : ℕ) :
      (C j).reverseGreaterY.lowerPush = Lr ∧ (C j).reverseGreaterY.upperPush = Ur := by
    constructor
    · ext t ω i
      exact congrFun (congrFun (congrFun (hPush j).2 t) ω) i.rev
    · ext t ω i
      exact congrFun (congrFun (congrFun (hPush j).1 t) ω) i.rev
  have hXr (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t ≤ (j : ℝ≥0), ∀ i,
      (Zr t ω).1 i ∈ insert (-wall) ((fun z : ℝ => -z) ⁻¹' I) := by
    filter_upwards [hX j] with ω h t ht i
    rcases mem_insert_iff.mp (h t ht i.rev) with hw | hi
    · exact mem_insert_iff.mpr (Or.inl (congrArg Neg.neg hw))
    · apply mem_insert_of_mem
      change - -(Z t ω).1 i.rev ∈ I
      simpa only [neg_neg] using hi
  exact hasCanonicalOneWallReflectedSDER_of_horizons R.reflectSpace
    (InterlacingWallIndices.greaterY n) (D.reflectSpace R) hPhysicalr
    (ν.map (greaterYReverseReflectedPath n)) Q Fr hFr hLaw Zr Lr Ur Br
    hEqr hZr hLr hUr (fun i t => (hBa i.rev t).neg)
    (fun j i => (hB j i.rev).neg)
    (fun j i => indep_brownianIncrement_neg ℱ (hind j i.rev))
    (fun j => (C j).reverseGreaterY) hPushr hXr

end InterlacingDiffusions.Stochastic
