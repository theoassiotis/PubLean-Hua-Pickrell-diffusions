module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureSystem

/-! The strict-start conclusion of Proposition 3.2 for a supplied
reflected system, on its original scalar probability space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+2) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}

local notation "A" => fullLineBrownianA
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "eY" => fullLineBrownianChamberEquiv (n+1)
local notation "MP" => gaussianDysonTransitions (n+1)
local notation "HP" => gaussianDysonTransitions (n+2)

set_option maxHeartbeats 4500000 in
/-- For any actual supplied strict-start system, a lower Dyson row
with the printed Brownian fibre law makes the same physical upper
positions Dyson. The upper Markov law is in its own natural filtration. -/
theorem proposition32_of_supplied (x : StrictX (n+1))
    (U : SuppliedTransformedSystem P B hB ℱ hBa hind A fullLineBrownianB univ w x.val)
    (hY0 : P.map (eY ∘ U.lower 0) = brownianLiveKernel (n+1) x)
    (hY : HasNaturalMarkovProperty P (fun t => eY ∘ U.lower t)
      (fun t => ((eY).measurable.comp ((U.lower_adapted t).mono (ℱ.le t)).measurable).stronglyMeasurable) MP) :
    let X (t : ℝ≥0) (ω : Ω) := observationIn (x : StrictY (n+2)) id (U.upper t ω)
    ∃ hX : ∀ t, StronglyMeasurable (X t),
      (∀ᵐ ω ∂P, ∀ t, (X t ω).val = U.upper t ω) ∧
      P.map (X 0) = Measure.dirac x ∧ HasNaturalMarkovProperty P X hX HP := by
  intro X
  let Z (t : ℝ≥0) := eY ∘ U.lower t
  have hZm (t : ℝ≥0) : StronglyMeasurable (Z t) :=
    ((eY).measurable.comp ((U.lower_adapted t).mono (ℱ.le t)).measurable).stronglyMeasurable
  let W := U.complete
  let _ : IsProbabilityMeasure P.completion := completion_probability P
  let _ : P.completion.IsComplete := Measure.completion.isComplete P
  let ℱc := completedPrefixFiltration ℱ P
  let Zc (t : ℝ≥0) := eY ∘ W.lower t
  have hZcm (t : ℝ≥0) : StronglyMeasurable (Zc t) :=
    ((eY).measurable.comp ((W.lower_adapted t).mono (ℱc.le t)).measurable).stronglyMeasurable
  have hFDD : HasMarkovFiniteDimensionalLaws P Z (brownianLiveKernel (n+1) x) MP :=
    hasMarkovFiniteDimensionalLaws_of_earlier_event P _ MP (Filtration.natural Z hZm) Z
      (fun t => (Filtration.stronglyAdapted_natural hZm t).measurable) hY0
      (fun s t hst D hD => natural_markov_future_law P MP Z hZm hY s t hst D hD)
  have hFDDc : HasMarkovFiniteDimensionalLaws P.completion Zc (brownianLiveKernel (n+1) x) MP :=
    (hasMarkovFiniteDimensionalLaws_completion_iff P Z
      (fun t => (hZm t).measurable) _ MP).mpr hFDD
  have hYc := hasNaturalMarkovProperty_of_markovFDD P.completion
    (brownianLiveKernel (n+1) x) MP Zc hZcm hFDDc
  obtain ⟨ν,Xν,Yν,hν,hXνm,hYνm,hSDER,hInd,hFresh,hRead,hXinit,hYinit,_,hXN,hYN⟩ :=
    proposition32 x
  let _ := hν
  have hStartν : ∀ᵐ f ∂ν, ∀ i, (f 0).1.1 i = x.val i := by
    have h0 : HasLaw (Xν 0) (Measure.dirac (x : StrictY (n+2))) ν :=
      ⟨(hXνm 0).measurable.aemeasurable,hXinit⟩
    filter_upwards [h0.ae_eq_of_dirac,hRead] with f hz hr i
    exact congrFun ((hr 0).2.1.symm.trans (congrArg Subtype.val hz)) i
  have hGeoν : ∀ᵐ f ∂ν, ∀ t,
      StrictMono (f t).1.2 ∧ (∀ k, (f t).1.2 k ∈ (univ : Set ℝ)) ∧
      (∀ i, (f t).1.1 i ∈ (univ : Set ℝ)) ∧
      (∀ i k, (w).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (w).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k) := by
    filter_upwards [hRead] with f hf t
    exact ⟨(hf t).2.2 ▸ (Yν t f).property,fun _ => mem_univ _,fun _ => mem_univ _,
      InterlacingWallIndices.unequal_weak_incidence (hf t).1⟩
  let xx := (fullLineBrownianChamberEquiv (n+2)).symm x
  let mid := StrictUnequalInitialFibre.midpoint xx
  have hInc := mid.weak_incidence
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion isOpen_univ
    (ordConnected_univ : OrdConnected (univ : Set ℝ)) (mem_univ (0 : ℝ))
  obtain ⟨D⟩ := SuppliedLiveLowerCharts.exists_charts E xx.property.2
    (mid.mem_interval fullLineBrownianR.ordConnected) mid.strictMono hInc.1 hInc.2
  have hLip : LipschitzOnWith 0 fullLineBrownianB univ :=
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  have hNoise : ∀ s ∈ (univ : Set ℝ), ∀ r ∈ (univ : Set ℝ), s ≠ r →
      (Real.sqrt (2*A s)-Real.sqrt (2*A r))^2 ≤ (0 : ℝ) * (fun z : ℝ => z) |s-r| := by
    intros
    norm_num [fullLineBrownianA]
  have hPairC := suppliedDoobPair_identDistrib_canonical
    (fun i => completedPrefixDriver_isBrownian (hB i) (hBa i))
    (fun i => completedPrefixFiltration_adapted (P := P) (hBa i))
    (fun i => completedPrefixDriver_increment_indep (hind i))
    (fun N _ => completedPrefixFiltration_null_initial (ℱ := ℱ) N)
    fullLineBrownianR D 0 0 hLip scalarLinearYWModulus hNoise
    hSDER hStartν hGeoν hInd hFresh W.upper (fun t ω => (W.lower t ω).val)
    W.upper_adapted W.lower_real_adapted W.upper_continuous W.lower_continuous W.upper_initial
    W.actual_geometry W.upper_prefix W.drivers_independent W.lower_independent_of_drivers
    (Z := Zc) (Z' := Yν) (hZ := hZcm) (hZ' := hYνm)
    Subtype.val measurable_subtype_coe (Eventually.of_forall fun _ _ => rfl)
    (fun t => hRead.mono fun _ h => (h t).2.2) (hFDDc.initial.trans hYinit.symm)
    (fun _ _ _ => rfl) hYc hYN
  have hPairRaw := identDistrib_completeObservable P (Measurable.of_eval U.observation_measurable)
  let V (t : ℝ≥0) (f : BrownianDysonPath (n+1)) := (f t).1
  have hPair : IdentDistrib (fun ω t => U.observation t ω) (fun f t => V t f) P ν :=
    hPairRaw.symm.trans hPairC
  have hVm (t : ℝ≥0) : Measurable (V t) :=
    measurable_fst.comp (ContinuousMap.measurable_eval t)
  have hOpen := isOpen_strictChamber (n+2)
  have hStrictν : ∀ᵐ f ∂ν, ∀ t, (f t).1.1 ∈ strictChamber (n+2) := by
    filter_upwards [hRead] with f hf t
    rw [← (hf t).2.1]
    exact (Xν t f).property
  have hStrict := ae_forall_mem_open_of_identDistrib
    (fun t => measurable_fst.comp (U.observation_measurable t))
    (fun t => measurable_fst.comp (hVm t)) U.upper_continuous
    (Eventually.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous)
    (hPair.comp (u := fun f : ℝ≥0 → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) => fun t => (f t).1)
      (Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t))) hOpen hStrictν
  let φ := observationIn (x : StrictY (n+2)) (Prod.fst : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) → _)
  have hφ : Measurable φ := measurable_observationIn hOpen.measurableSet x measurable_fst
  have hXm (t : ℝ≥0) : StronglyMeasurable (X t) :=
    (hφ.comp (U.observation_measurable t)).stronglyMeasurable
  have hVeq : (fun f t => φ (V t f)) =ᵐ[ν] fun f t => Xν t f := by
    filter_upwards [hRead] with f hf
    funext t
    apply Subtype.ext
    exact (observationIn_coe_of_mem x Prod.fst _ (by
      change (f t).1.1 ∈ strictChamber (n+2)
      rw [← (hf t).2.1]
      exact (Xν t f).property)).trans (hf t).2.1.symm
  have hVmφ (t : ℝ≥0) : StronglyMeasurable (fun f => φ (V t f)) :=
    (hφ.comp (hVm t)).stronglyMeasurable
  have hId : IdentDistrib (fun f t => φ (V t f)) (fun f t => Xν t f) ν ν :=
    ⟨(Measurable.of_eval fun t => (hVmφ t).measurable).aemeasurable,
      (Measurable.of_eval fun t => (hXνm t).measurable).aemeasurable,Measure.map_congr hVeq⟩
  obtain ⟨hVMarkov,hV0⟩ := naturalMarkov_and_initialLaw_of_identDistrib hVmφ hXνm hId hXN hXinit
  obtain ⟨hResult,hResult0⟩ := suppliedPhysicalObservation_markov_and_initial_of_identDistrib
    hPair φ hφ U.observation_measurable hVm hVMarkov _ hV0
  refine ⟨hXm,?_,hResult0,hResult⟩
  filter_upwards [hStrict] with ω hω t
  exact observationIn_coe_of_mem x id _ (hω t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
