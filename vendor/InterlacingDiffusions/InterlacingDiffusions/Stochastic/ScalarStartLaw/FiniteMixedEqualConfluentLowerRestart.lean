module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedNormalizedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentLowerWindow
public import InterlacingDiffusions.Stochastic.ContinuousPathProjectedWindow

/-! The actual lower-row window law for a finite mixed equal-size restart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon

attribute [local instance] constructedBrownianDriverMeasure_probability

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

local notation "I" => Ioo l u
local notation "Row" => Fin (n+1) → ℝ
local notation "Pair" => Row × Row
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1)
  Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Kyh" => actualFiniteMixedEqualLowerDoobKernel (n := n)
  Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise
local notation "Ids" => Fin (n+1)
local notation "Ωdrv" => ConstructedBrownianDriverSpace Ids
local notation "Pdrv" => constructedBrownianDriverMeasure Ids
local notation "LowerRead" => (⟨Prod.snd,continuous_snd⟩ : C(Pair,Row))

include F in
/-- On every deterministic finite window, the lower path of each actual
normalized joint restart is a mixture, by its initial normalized speed
fibre, of the terminally tilted independent killed scalar paths. -/
theorem exists_finiteMixedEqual_lowerWindowKernel
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (yRef : Xi) (zRef : Live) (T : ℝ≥0) :
    let V := constructedOneWallUpperFamilies (W := E₂) (n := n) RY DY LY hbY hρ hNoise
    let z (y : Xi) (i : Ids) : ↑(insert l I : Set ℝ) :=
      let yw := regularInteriorUpperInclusion (wall := l) y
      ⟨yw.val i,yw.property.2 i⟩
    let raw (y : Xi) := oneWallUpperVectorPath V (z y)
    let τ (y : Xi) := oneWallUpperJointClock V (z y)
    let Q (y : Xi) := nnrealKilledDoobMeasure Pdrv y (raw y) (τ y) h
      (fellerDoobEigenvalue rate) T
    ∃ κ : Kernel Xi C(ℝ≥0,Row), IsMarkovKernel κ ∧
      (∀ y, IsProbabilityMeasure (Q y) ∧
        MeasurableSet {ω | (T : WithTop ℝ≥0) < τ y ω} ∧
        Measurable (liveCarrierPath y (raw y) (T : ℝ)) ∧
        ∃ A : Ωdrv → C(ℝ≥0,Row), Measurable A ∧ κ y = (Q y).map A ∧
          ∀ᵐ ω ∂(Pdrv).restrict {ω | (T : WithTop ℝ≥0) < τ y ω},
            ∀ t : ℝ≥0, A ω t = raw y (min t T) ω) ∧
      ∀ (μ : Measure C(ℝ≥0,Pair)) [IsProbabilityMeasure μ] (x : Xi) (M : MarkovTransitionFamily Live),
        (∀ s t, M.kernel s t = J rate h (t-s)) →
        HasMarkovFiniteDimensionalLaws μ (fun t p => observationIn zRef id (p t)) (Λ h x) M →
        (∀ t, (fun p => (observationIn zRef id (p t)).val) =ᵐ[μ] fun p => p t) →
        μ.map (observeThrough LowerRead T) = κ ∘ₘ (Λ h x).map liveYProjection := by
  intro V z raw τ Q
  obtain ⟨κ,N,hκ,hN,hRows,hRaw⟩ := Y.exists_finiteMixedDoobWindowKernel Y₀ rfl hlu hNull
    RY DY LY hbY hρ hNoise rate h hh hPos hEigen yRef T
  refine ⟨κ,hκ,hRaw,?_⟩
  intro μ hμ x M hM hFDD hRead
  let O (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn zRef id (p t)
  have hLive : MeasurableSet (Live : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
      isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hO (t : ℝ≥0) : StronglyMeasurable (O t) :=
    ((measurable_observationIn hLive zRef measurable_id).comp
      (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have : IsProbabilityMeasure (Λ h x) := hFDD.initial ▸
    (Measure.isProbabilityMeasure_map_iff (hO 0).measurable.aemeasurable).2 hμ
  have hY (t : ℝ≥0) : (fun p => (liveYProjection (O t p)).val) =ᵐ[μ] fun p => LowerRead (p t) :=
    (hRead t).mono fun _ hp => congrArg Prod.snd hp
  have hWindow (s t : ℝ≥0) : N.kernel s t = Kyh rate h (min t T-min s T) := hN s t
  have hProj (s t : ℝ≥0) (_hst : s ≤ t) :
      liveYProjectionKernel weak I I ∘ₖ M.kernel (min s T) (min t T) =
        N.kernel s t ∘ₖ liveYProjectionKernel weak I I := by
    rw [hM,hWindow]
    exact (actualFiniteMixedEqualLowerDoob_projection F X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen (min t T-min s T)).2.2
  exact observeThrough_law_eq_projected_pathMixture
    (isOpen_interiorStrictChamber isOpen_Ioo (n+1)).measurableSet yRef μ (Λ h x)
    O hO M hFDD liveYProjection measurable_liveYProjection LowerRead hY T κ N hProj hRows

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
