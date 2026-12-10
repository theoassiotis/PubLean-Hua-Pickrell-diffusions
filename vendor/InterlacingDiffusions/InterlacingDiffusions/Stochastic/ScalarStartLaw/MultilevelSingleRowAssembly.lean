module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceAssembly
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalFamily

/-! The single-row case of (35)–(36), including a physical scalar
reflecting row when it is the top row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Set ℝ}

/-- For one row the barrier set and the lower link product are empty.
The original scalar natural-filtration law gives the stated conclusion. -/
theorem proposition31_single_row_of_scalar_law
    (z : ∀ n, GTInteriorRow I n) (hI : IsOpen I)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    (ν : Measure (GTInteriorRow I 0))
    (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (hStart : μ.map (gtObserve z X 0 0) = ν)
    (hAt : ∀ t, ∀ᵐ ω ∂μ, X 0 t ω ∈ (interiorStrictChamber I 1 : Set _))
    (hMarkov : HasNaturalMarkovProperty μ (gtObserve z X 0)
      (gtObserve_stronglyMeasurable hI z (fun n t => (hX n t).measurable) 0) (K 0)) :
    GTProposition31Conclusion (μ := μ) z K link 0 ν X hX := by
  let good := gtObserve z X
  have hM : ∀ n t, StronglyMeasurable (good n t) :=
    gtObserve_stronglyMeasurable hI z (fun n t => (hX n t).measurable)
  let _ : IsProbabilityMeasure ν := hStart ▸
    (Measure.isProbabilityMeasure_map_iff (hM 0 0).aemeasurable).mpr inferInstance
  have hPhysical (t : ℝ≥0) : (fun ω => (good 0 t ω).val) =ᵐ[μ] X 0 t :=
    (hAt t).mono fun _ h => observationIn_coe_of_mem (z 0) id _ h
  have hLaw (t : ℝ≥0) : μ.map (fun ω => (good 0 t ω,lowerRowsAt good t 0 ω)) =
      ((K 0).kernel 0 t ∘ₘ ν) ⊗ₘ lowerRowsLink link 0 := by
    have hm := natural_markov_future_law μ (K 0) (good 0) (hM 0) hMarkov 0 t bot_le
      univ MeasurableSet.univ
    rw [Measure.restrict_univ,hStart] at hm
    let read (x : GTInteriorRow I 0) : GTInteriorRow I 0 × LowerRows (GTInteriorRow I) 0 :=
      (x,PUnit.unit)
    have hMeas : Measurable read := measurable_id.prodMk measurable_const
    change μ.map (read ∘ good 0 t) = _
    rw [← Measure.map_map hMeas (hM 0 t).measurable,hm]
    change _ = ((K 0).kernel 0 t ∘ₘ ν) ⊗ₘ Kernel.const _ (Measure.dirac (PUnit.unit : LowerRows (GTInteriorRow I) 0))
    rw [Measure.compProd_const,Measure.prod_dirac]
  refine ⟨?_,?_,?_,hLaw,?_⟩
  · let _ : IsEmpty (BarrierRow 0) :=
      ⟨fun n => (Nat.not_lt_zero _ n.property.2).elim⟩
    exact Eventually.of_forall fun ω => by simp [gtFirstBarrierCollisionTime]
  · intro n hn t
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    exact hPhysical t
  · intro n hn
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    exact physical_markov_of_typed_observation μ (X 0) (hX 0) (observationIn (z 0) id)
      (measurable_observationIn (isOpen_interiorStrictChamber hI 1).measurableSet (z 0) measurable_id)
      Subtype.val measurable_subtype_coe (hM 0) hPhysical (K 0) hMarkov
  · intro t
    exact map_physical_array_eq_of_row_readouts μ 0 t good (fun n u => (hM n u).measurable) X
      (fun _ => Subtype.val) (fun _ => measurable_subtype_coe)
      (fun n hn => by obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn; exact hPhysical t) (hLaw t)

/-- Read the source scalar restart on the open one-particle carrier.
Only deterministic-time support is needed to identify the physical
top row with its observation. -/
theorem proposition31_single_row_of_physical_restart
    (z : ∀ n, GTInteriorRow I n) (hI : IsOpen I) {J : Set ℝ} (hIJ : I ⊆ J)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    (ν : Measure (GTInteriorRow I 0))
    (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (hStart : μ.map (gtObserve z X 0 0) = ν)
    (ℱ : Filtration ℝ≥0 mΩ) (hXa : StronglyAdapted ℱ (X 0))
    (S : ℝ≥0 → Ω → J) (hS : ∀ t, Measurable[ℱ t] (S t))
    (hRead : ∀ t, ∀ᵐ ω ∂μ, (S t ω).val = X 0 t ω 0)
    (hStartI : ∀ᵐ ω ∂μ, (S 0 ω).val ∈ I)
    (M : MarkovTransitionFamily J)
    (hAt : ∀ s t, s ≤ t → ∀ x : GTInteriorRow I 0,
      ∀ᵐ y ∂M.kernel s t (physicalBottomInclude hIJ x), y.val ∈ I)
    (hK : ∀ s t, s ≤ t → (K 0).kernel s t =
      (physicalBottomInteriorTransitions hI hIJ ⟨(z 0).val 0,(z 0).property.2 0⟩ M hAt).kernel s t)
    (hRestart : ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      (μ.restrict A).map (S t) = M.kernel s t ∘ₘ (μ.restrict A).map (S s)) :
    GTProposition31Conclusion (μ := μ) z K link 0 ν X hX := by
  let p₀ : I := ⟨(z 0).val 0,(z 0).property.2 0⟩
  let obs := physicalBottomObserve (J := J) p₀
  have hObs := measurable_physicalBottomObserve (J := J) hI p₀
  have hSm t : Measurable (S t) := (hS t).mono (ℱ.le t) le_rfl
  have hSet : MeasurableSet {x : J | x.val ∈ I} := hI.measurableSet.preimage measurable_subtype_coe
  have hSInterior (t : ℝ≥0) : ∀ᵐ ω ∂μ, (S t ω).val ∈ I := by
    have hStep := hRestart 0 t bot_le univ MeasurableSet.univ
    rw [Measure.restrict_univ] at hStep
    apply (ae_map_iff (hSm t).aemeasurable hSet).mp
    rw [hStep,Measure.ae_comp_iff hSet]
    filter_upwards [(ae_map_iff (hSm 0).aemeasurable hSet).mpr hStartI] with y hy
    have h := hAt 0 t bot_le (obs y)
    rw [physicalBottomInclude_observe_of_mem hIJ p₀ y hy] at h
    exact h
  have hInterior (t : ℝ≥0) : ∀ᵐ ω ∂μ, X 0 t ω ∈ (interiorStrictChamber I 1 : Set _) := by
    filter_upwards [hRead t,hSInterior t] with ω hE hIn
    refine ⟨?_,?_⟩
    · intro i j hij
      exact (ne_of_lt hij (Subsingleton.elim i j)).elim
    · intro j
      simpa only [Subsingleton.elim j (0 : Fin 1),← hE] using hIn
  have hEq (t : ℝ≥0) : (obs ∘ S t) =ᵐ[μ] gtObserve z X 0 t := by
    filter_upwards [hRead t,hSInterior t,hInterior t] with ω hE hIn hXI
    apply Subtype.ext
    funext j
    exact (physicalBottomObserve_val_of_mem p₀ (S t ω) hIn j).trans
      ((hE.trans (congrArg (X 0 t ω) (Subsingleton.elim (0 : Fin 1) j))).trans
        (congrFun (observationIn_coe_of_mem (z 0) id _ hXI) j).symm)
  have hO t : Measurable[ℱ t] (gtObserve z X 0 t) :=
    (measurable_observationIn (isOpen_interiorStrictChamber hI 1).measurableSet (z 0) measurable_id).comp
      (hXa t).measurable
  apply proposition31_single_row_of_scalar_law z hI K link ν X hX hStart hInterior
  apply hasNaturalMarkovProperty_of_earlier_event μ ℱ _ _ hO
  intro s t hst A hA
  rw [← Measure.map_congr (ae_restrict_of_ae (hEq t)),
    ← Measure.map_congr (ae_restrict_of_ae (hEq s)), hK s t hst]
  exact physicalCarrierRetract_earlier_event M (physicalBottomInclude hIJ) obs
    (measurable_physicalBottomInclude hIJ) hObs (physicalBottomObserve_include hIJ p₀)
    (fun r v hrv y => (hAt r v hrv y).mono fun u hu => physicalBottomInclude_observe_of_mem hIJ p₀ u hu)
    s t (hSm s) (hSm t) (hRestart s t hst A hA)
    (ae_restrict_of_ae ((hSInterior s).mono fun _ h => physicalBottomInclude_observe_of_mem hIJ p₀ _ h))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
