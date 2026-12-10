module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualFullRestartKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentPositivePositions

/-! The same finite mixed determinant entrance and normalized position
restarts carry a coherent original reflected path at positive times. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4700000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u}
  {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "Row" => Fin (n+1) → ℝ
local notation "Pair" => Row × Row
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "Physical" => interlacingLiveSet weak (Icc l u) (Ico l u)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1) Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Interior" => Ioo l u
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := n+1) volume Interior
local notation "η" => fellerDoobEigenvalue


local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "PositionPath" => C(ℝ≥0,Pair)
local notation "PositionTail" => C(PositiveTime,Pair)
local notation "FullTail" => C(PositiveTime,V)
local notation "read" => canonicalReflectedPositions (ι := Fin (n+1)) (κ := Fin (n+1))
local notation "view" => (fun p : FullTail => canonicalReflectedPair.comp p)

include F in
/-- The actual full restart kernel lifts the supplied coherent position
law, at exactly the same mixing distribution at every positive time. -/
theorem exists_actualFiniteMixedEqualDoobPositiveTimeFullLift_of_positionRestarts
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    (zRef : Live) (κ : Kernel Xi PositionPath) [IsMarkovKernel κ] (M : MarkovTransitionFamily Live)
    (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (hKRaw : ∀ x t, (fun p => (observationIn zRef id (p t)).val) =ᵐ[κ x] fun p => p t)
    (hKFDD : ∀ x : Xi, HasMarkovFiniteDimensionalLaws (κ x)
      (fun t p => observationIn zRef id (p t)) (Λ h x) M)
    (position : Measure PositionTail) (μ : ℝ≥0 → Measure Xi)
    (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hRestart : ∀ t : PositiveTime, position.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ μ t.val) :
    ∃ (Q : Kernel Xi Path) (N : Measure FullTail),
      IsMarkovKernel Q ∧ IsProbabilityMeasure N ∧ Q.map read = κ ∧
      (∀ x, FiniteMixedEqualRestartRow a b zRef x (Λ h) M (Q x)) ∧
      (∀ᵐ p ∂N, (p ⟨initialContactTime 0,initialContactTime_pos 0⟩).2 = 0) ∧
      (∀ t : PositiveTime, N.map (restrictCentered t) = Q ∘ₘ μ t.val) ∧
      N.map view = position := by
  obtain ⟨Q,hQ,hProjection,hRow⟩ := F.exists_actualFiniteMixedEqualDoobFullRestartKernel_of_positions
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH
    zRef κ M hM hKRaw hKFDD
  let := hQ
  obtain ⟨N,hN,hAnchor,hTail,hView⟩ :=
    exists_positiveTime_finiteMixedEqualCanonicalLaw_of_fullPathKernel A
      initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
      position Q μ hμ (fun x => (hRow x).continuation)
      (fun t => by rw [hProjection]; exact hRestart t)
  exact ⟨Q,N,hQ,hN,hProjection,hRow,hAnchor,hTail,hView⟩

include F in
/-- The literal finite mixed confluent determinant entrance has a coherent
original upper SDER at every strictly positive restart. Its projected
positions are exactly the previously constructed entrance positions. -/
theorem exists_finiteMixedEqualDoob_positiveTime_full_anchored
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) Interior)
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior) (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ Interior, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => scalarP t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (xRef : Xi) (zRef : Live) :
    let μ := confluentDoobDeterminantMeasure ref density g rate x₀
    (∀ t > 0, IsProbabilityMeasure (μ t)) ∧
    ∃ (Q : Kernel Xi Path) (κ : Kernel Xi PositionPath) (N : Measure FullTail)
      (position : Measure PositionTail) (upper : Measure C(ℝ≥0,Row)) (M : MarkovTransitionFamily Live),
      IsMarkovKernel Q ∧ IsMarkovKernel κ ∧ IsProbabilityMeasure N ∧
      IsProbabilityMeasure position ∧ IsProbabilityMeasure upper ∧
      (∀ᵐ p ∂upper, p 0 = (fun _ => x₀)) ∧
      upper.map puncture = position.map (fun p => (⟨Prod.fst,continuous_fst⟩ : C(Pair,Row)).comp p) ∧
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      HasEntranceFiniteDimensionalLaws position (observe (observationIn zRef id) zRef)
        (fun t => Λ h ∘ₘ μ t) M ∧
      (∀ t : PositiveTime, (fun p => (observationIn zRef id (p t)).val) =ᵐ[position] fun p => p t) ∧
      Q.map read = κ ∧ (∀ x, FiniteMixedEqualRestartRow a b zRef x (Λ h) M (Q x)) ∧
      (∀ᵐ p ∂N, (p ⟨initialContactTime 0,initialContactTime_pos 0⟩).2 = 0) ∧
      (∀ t : PositiveTime, N.map (restrictCentered t) = Q ∘ₘ μ t.val) ∧
      N.map view = position := by
  intro μ
  obtain ⟨hμ,κ,position,upper,M,hκ,hPosition,hUpper,hUpper₀,hUpperView,hM,hRows,hRestart,hFDD,hRaw,hRead⟩ :=
    F.exists_finiteMixedEqualDoob_continuousUpper_from_coincidence_with_readout
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      hDual rate h hh hPos hEigen hH hx₀ g hg hW hJet hDet xRef zRef
  let := hκ
  obtain ⟨Q,N,hQ,hN,hProj,hFullRows,hAnchor,hTail,hView⟩ :=
    F.exists_actualFiniteMixedEqualDoobPositiveTimeFullLift_of_positionRestarts
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH
      zRef κ M hM hRaw (fun x => (hRows x).2) position μ hμ hRestart
  exact ⟨hμ,Q,κ,N,position,upper,M,hQ,hκ,hN,hPosition,hUpper,hUpper₀,hUpperView,hM,hFDD,
    hRead,hProj,hFullRows,hAnchor,hTail,hView⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
