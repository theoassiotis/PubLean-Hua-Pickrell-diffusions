module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSingleRowAssembly
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalOneRegularFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneWallSuppliedRestart

/-! The single-row readout when exactly one exterior wall reflects. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Analysis OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) μ}
  {a b : ℝ → ℝ} {I : Set ℝ} {side : Bool} {wall c k v : ℝ}
  {E : ScalarOneWallExhaustion I side wall}

set_option maxHeartbeats 1800000 in
/-- Proposition 3.1 for a single row with one finite reflecting
endpoint and one inaccessible endpoint. The original scalar equation
gives the actual earlier-event restart without a YW premise. -/
theorem proposition31_single_row_oneRegular
    (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hSide : ∀ y ∈ I, if side then wall < y else y < wall)
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : if side then scalarFellerUpperSigma a b I c k v = ⊤
      else scalarFellerLowerSigma a b I c k v = ⊤)
    (z : ∀ n, GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (hK : ∀ s t, s ≤ t → (K 0).kernel s t =
      (F.physicalBottomTransitions R D hNull hc hk hv hSigma ⟨(z 0).val 0,(z 0).property.2 0⟩).kernel s t)
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    (ν : Measure (GTInteriorRow I 0))
    (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (hXa : StronglyAdapted ℱ (X 0))
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X 0 t ω))
    (hXi : ∀ᵐ ω ∂μ, X 0 0 ω 0 ∈ I)
    (hState : ∀ᵐ ω ∂μ, ∀ t, X 0 t ω 0 ∈ insert wall I)
    (hStart : μ.map (gtObserve z X 0 0) = ν)
    (hEq : ∀ T : ℝ≥0, ∃ U : OneWallPrefixEquation μ B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b
      side (scalarConstantWall wall) (fun _ => T), ∀ᵐ ω ∂μ, ∀ t ≤ T, U.path t ω = X 0 t ω 0) :
    GTProposition31Conclusion (μ := μ) z K link 0 ν X hX := by
  let p₀ : ↑(insert wall I : Set ℝ) := ⟨(z 0).val 0,subset_insert wall I ((z 0).property.2 0)⟩
  let S (t : ℝ≥0) (ω : Ω) := observationIn p₀ id (X 0 t ω 0)
  have hCarrier : MeasurableSet (insert wall I) := R.isOpen.measurableSet.insert wall
  have hS t : Measurable[ℱ t] (S t) :=
    (measurable_observationIn hCarrier p₀ measurable_id).comp
      ((measurable_pi_apply 0).comp (hXa t).measurable)
  have hRead (t : ℝ≥0) : ∀ᵐ ω ∂μ, (S t ω).val = X 0 t ω 0 :=
    hState.mono fun _ h => observationIn_coe_of_mem p₀ id _ (h t)
  have hSInit : ∀ᵐ ω ∂μ, (S 0 ω).val ∈ I := by
    filter_upwards [hXi,hRead 0] with ω h hr
    exact hr ▸ h
  obtain ⟨Z,hZa,hZc,hZX⟩ := SuppliedLiveLowerCharts.exists_continuous_adapted_version μ ℱ
    (X 0) hXa hXc (fun A _ hA => hNull A hA) (z 0).val
  let W (t : ℝ≥0) (ω : Ω) := Z t ω 0
  have hWa : StronglyAdapted ℱ W := fun t => (continuous_apply 0).comp_stronglyMeasurable (hZa t)
  have hWc (ω : Ω) : Continuous (fun t => W t ω) := (continuous_apply 0).comp (hZc ω)
  have hWX : ∀ᵐ ω ∂μ, ∀ t, W t ω = X 0 t ω 0 :=
    hZX.mono fun _ h t => congrFun (h t) 0
  have hWState : ∀ᵐ ω ∂μ, ∀ t, W t ω ∈ insert wall I := by
    filter_upwards [hState,hWX] with ω hs he t
    exact (he t).symm ▸ hs t
  have hWEq (T : ℝ≥0) : ∃ U : OneWallPrefixEquation μ B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b
      side (scalarConstantWall wall) (fun _ => T), ∀ᵐ ω ∂μ, ∀ t ≤ T, U.path t ω = W t ω := by
    obtain ⟨U,hU⟩ := hEq T
    refine ⟨U,?_⟩
    filter_upwards [hU,hWX] with ω hu he t ht
    exact (hu t ht).trans (he t).symm
  refine proposition31_single_row_of_physical_restart z R.isOpen (subset_insert wall I) K link
    ν X hX hStart ℱ hXa S hS hRead hSInit (F.originalOneRegularScalarTransitions R D hNull hc hk hv hSigma)
    (F.physicalBottomTransitions_interior_support R D hNull hc hk hv hSigma) hK ?_
  intro s t hst A hA
  let S' (r : ℝ≥0) (ω : Ω) := observationIn p₀ id (W r ω)
  have hSame (r : ℝ≥0) : S' r =ᵐ[μ.restrict A] S r :=
    ae_restrict_of_ae (hWX.mono fun _ h => congrArg (observationIn p₀ id) (h r))
  rw [← Measure.map_congr (hSame t),← Measure.map_congr (hSame s)]
  exact F.supplied_observation_restart_of_oneRegular R D hNull hSide W hWa hWc hWState hWEq
    hc hk hv hSigma p₀ s t hst hA

end InterlacingDiffusions.Stochastic.ScalarStartLaw
