module

public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockYDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularNormalizedIntertwining
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! Corollary 2.20 on the actual continuous two-wall position carrier.
A probability entrance for the upper Doob kernels gives the literal
joint positive-time restart laws after mixing each actual position row. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

open ScalarStartLaw ScalarTwoRegularSiegmundFamily ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {W : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind W) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily W.diffusion W.dualDrift E hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {n : ℕ}

local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := W)) hNull hc
  (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos))
local notation "J" => F.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull L hb R G hc
local notation "U" => F.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull L hb R
local notation "UFin" => F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull L hb R

include Dₗ Dᵤ in
/-- The continuous positive-time position process has the actual joint
Doob transitions, the prescribed normalized entrance marginals and the
actual continuous restart law at every strictly positive time. -/
theorem exists_twoRegularUnequalDoob_positiveTime_positions_with_restarts
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    (z₀ : Live) (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hEnt : letI (t : ℝ≥0) := UFin t
      IsKernelEntranceLaw (fun t => hTransform (U t) (fellerDoobEigenvalue rate t) (H h)) μ) :
    let ν (t : ℝ≥0) := Λ h ∘ₘ μ t
    ∃ (Ppath : Kernel Live C(ℝ≥0,Pair)) (M : MarkovTransitionFamily Live)
      (joint : Measure C(PositiveTime,Pair)), IsMarkovKernel Ppath ∧ IsProbabilityMeasure joint ∧
      (∀ s t, M.kernel s t = J (t-s) (fellerDoobEigenvalue rate (t-s)) h) ∧
      (∀ᵐ p ∂joint, ∀ t : PositiveTime, p t ∈ Live) ∧
      (∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = Ppath ∘ₘ ν t.val) ∧
      HasEntranceFiniteDimensionalLaws joint (observe (observationIn z₀ id) z₀) ν M ∧
      ∀ z : Live, (∀ᵐ p ∂Ppath z, ∀ t : ℝ≥0, p t ∈ Live) ∧
        HasMarkovFiniteDimensionalLaws (Ppath z) (fun t p => observationIn z₀ id (p t))
          (Measure.dirac z) M := by
  intro ν
  let (t : ℝ≥0) := UFin t
  let Upper (t : ℝ≥0) := hTransform (U t) (fellerDoobEigenvalue rate t) (H h)
  let Joint (t : ℝ≥0) := J t (fellerDoobEigenvalue rate t) h
  have hInt (t : ℝ≥0) := F.actualTwoRegularUnequalWeightedDoob_intertwining hlu hNull L hb R G hc
    rate h hh hPosFin hEigen hH t
  let : IsMarkovKernel (Λ h) := (hInt 0).1
  let (t : ℝ≥0) : IsMarkovKernel (Upper t) := (hInt t).2.1
  let (t : ℝ≥0) : IsMarkovKernel (Joint t) := (hInt t).2.2.1
  have hN (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (ν t) := by
    let : IsProbabilityMeasure (μ t) := hμ t ht
    exact inferInstanceAs (IsProbabilityMeasure (Λ h ∘ₘ μ t))
  have hJoint : IsKernelEntranceLaw Joint ν :=
    hEnt.comp_intertwining (Λ h) (fun t _ => (hInt t).2.2.2)
  obtain ⟨Ppath,M,hPath,hM,hFDD⟩ := exists_actualTwoRegularUnequalDoobPositionKernel
    F hlu hNull L hb R Dₗ Dᵤ G hc z₀ h hh hPosFin (fellerDoobEigenvalue rate)
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hEigen
  let : IsMarkovKernel Ppath := hPath
  have hShift (t : ℝ≥0) : entranceShiftTransitions M t = M :=
    entranceShiftTransitions_eq_of_elapsed_family M Joint hM t
  have hCons (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t) : M.kernel s t ∘ₘ ν s = ν t :=
    hJoint.consistency_of_elapsed_family M (fun r q _ => hM r q) hs hst
  obtain ⟨joint,hjoint,hPhys,hTails,hLaw⟩ := exists_entrance_of_continuous_positionKernel
    (isLocallyClosed_twoRegularUnequalBlockLiveSet l u (n+1)) z₀ Ppath M hShift hFDD ν hN hCons
    initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
  exact ⟨Ppath,M,joint,hPath,hjoint,hM,hPhys,hTails,hLaw,hFDD⟩

include Dₗ Dᵤ in
/-- Continuous positive-time positions for the actual two-wall joint Doob
kernels and the prescribed upper entrance. -/
theorem exists_twoRegularUnequalDoob_positiveTime_positions
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    (z₀ : Live) (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hEnt : letI (t : ℝ≥0) := UFin t
      IsKernelEntranceLaw (fun t => hTransform (U t) (fellerDoobEigenvalue rate t) (H h)) μ) :
    let ν (t : ℝ≥0) := Λ h ∘ₘ μ t
    ∃ (Ppath : Kernel Live C(ℝ≥0,Pair)) (M : MarkovTransitionFamily Live)
      (joint : Measure C(PositiveTime,Pair)), IsMarkovKernel Ppath ∧ IsProbabilityMeasure joint ∧
      (∀ s t, M.kernel s t = J (t-s) (fellerDoobEigenvalue rate (t-s)) h) ∧
      (∀ᵐ p ∂joint, ∀ t : PositiveTime, p t ∈ Live) ∧
      (∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = Ppath ∘ₘ ν t.val) ∧
      HasEntranceFiniteDimensionalLaws joint (observe (observationIn z₀ id) z₀) ν M := by
  obtain ⟨Ppath,M,joint,hPath,hjoint,hM,hPhys,hTails,hLaw,_⟩ :=
    exists_twoRegularUnequalDoob_positiveTime_positions_with_restarts F hlu hNull L hb R Dₗ Dᵤ G hc
      rate h hh hPosFin hEigen hH z₀ μ hμ hEnt
  exact ⟨Ppath,M,joint,hPath,hjoint,hM,hPhys,hTails,hLaw⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
