module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentUpperInverseGap
public import InterlacingDiffusions.Stochastic.PositiveTimeEntranceLawUniqueness
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobPuncturedChartUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PuncturedEntranceInverseGap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReflectedOneWallConfluentPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobRestartLocalization
public import InterlacingDiffusions.Stochastic.PositiveTimePositionRestartsRaw
public import InterlacingDiffusions.Stochastic.PositiveTimeRestartExit
public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! The localized upper inverse-gap estimate on any supplied actual
finite mixed joint entrance with the literal source cylinders. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw
attribute [local instance] constructedBrownianDriverMeasure_probability

open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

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
local notation "Xphysical" => interiorStrictChamber (Ioc l u) (n+1)
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1) Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "U" => actualFiniteMixedEqualUpperDoobKernel (n := n) X hlu Dᵤ hNull R L hb hρ hNoise X₀
local notation "Interior" => Ioo l u
local notation "Ki" => X.actualFiniteMixedUpperInteriorKernel (m := n+1) X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := n+1) volume Interior
local notation "η" => fellerDoobEigenvalue

private theorem suppliedTransitions_eq {S : Type*} [MeasurableSpace S]
    {M N : MarkovTransitionFamily S} (h : ∀ s t, M.kernel s t = N.kernel s t) : M = N := by
  cases M with | mk m _ _ _ =>
  cases N with | mk n _ _ _ =>
  have he : m = n := funext fun s => funext fun t => h s t
  cases he
  rfl

include F in
/-- The actual supplied joint entrance inherits the chart estimate from
its literal source entrance cylinders and deterministic-time raw readouts. -/
theorem finiteMixedEqualDoob_supplied_joint_upper_local_inverseGap_occupation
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
    (xRef : Xi) (zRef : Live)
    (joint : Measure C(PositiveTime,Pair)) [IsProbabilityMeasure joint]
    (M : MarkovTransitionFamily Live)
    (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
      (fun t => Λ h ∘ₘ confluentDoobDeterminantMeasure ref density g rate x₀ t) M)
    (hRead : ∀ t : PositiveTime,
      (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t) :
      ∃ l' u' : ℝ, x₀ ∈ Ioo l' u' ∧ Icc l' u' ⊆ Interior ∧ ∃ C Kφ : ℝ≥0,
        LipschitzOnWith Kφ (scalarLampertiPrimitive a x₀) (Icc l' u') ∧
        ∀ (T : ℝ), 0 < T → T < 1 → ∀ i j : Fin (n+1), i < j →
          let read : C(Pair,Row) := ⟨Prod.fst,continuous_fst⟩
          let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l' u') (n+1))
          let W (t : ℝ) (p : C(PositiveTime,Pair)) := (D t).indicator
            (fun q => ((q (positiveTimeOfReal t)).1 j - (q (positiveTimeOfReal t)).1 i)⁻¹) p
          Integrable (fun q : ℝ × C(PositiveTime,Pair) => W q.1 q.2)
            ((volume.restrict (Ioc 0 T)).prod joint) ∧
          Integrable (fun p => ∫ t in Ioc 0 T, W t p) joint ∧
          (∫ p, (∫ t in Ioc 0 T, W t p) ∂joint) ≤
            (Kφ : ℝ)*(C : ℝ) * ∫ t in Ioc 0 T,
              brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a x₀ x₀) t := by
  obtain ⟨hν,κ,Q,M',N,hκ,hQ,hM',hN,hRows,hTail,hLaw,hQRead,hChart⟩ :=
    F.exists_finiteMixedEqualDoob_upper_local_inverseGap_occupation
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ hDual
      rate h hh hPos hEigen hH hx₀ g hg hW hJet hDet xRef zRef
  let : IsProbabilityMeasure Q := hQ
  have hMM : M' = M := suppliedTransitions_eq fun s t => (hM' s t).trans (hM s t).symm
  rw [hMM] at hLaw
  have hLive : MeasurableSet (Live : Set Pair) := interlacingLiveSet_measurableSet
    (isClosed_equalInterlacing (n+1)) isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hSame : Q = joint := measure_eq_of_common_positionEntranceFDD_ae_readout hLive zRef
    initialContactTime initialContactTime_tendsto initialContactTime_pos Q joint
    (fun t => (hQRead t).mono fun p hp => by
      change (observationIn zRef id (p t)).val = p t at hp
      rw [← hp]
      exact (observationIn zRef id (p t)).property)
    (fun t => (hRead t).mono fun p hp => by
      change (observationIn zRef id (p t)).val = p t at hp
      rw [← hp]
      exact (observationIn zRef id (p t)).property)
    (fun t => Λ h ∘ₘ confluentDoobDeterminantMeasure ref density g rate x₀ t) M hLaw hFDD
  simpa only [hSame] using hChart

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
