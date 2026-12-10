module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedUpperDoobPaths
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobUniformLocalization
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonRawObservation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel

/-! Actual finite-window one-wall determinant Doob paths, used for the
lower row of the finite mixed equal-size entrance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

open ContinuousPathHorizon PositiveTimePathLaw

attribute [local instance] constructedBrownianDriverMeasure_probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)



variable {n : ℕ}
local notation "I" => Ioo l u
local notation "Row" => Fin (n+1) → ℝ
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Ki" => actualFiniteMixedUpperInteriorKernel (m := n+1)
  F G hWall hlu hNull R D L hb hρ hNoise


local notation "Ids" => Fin (n+1)
local notation "Ωdrv" => ConstructedBrownianDriverSpace Ids
local notation "Pdrv" => constructedBrownianDriverMeasure Ids
local notation "Fdrv" => constructedBrownianDriverFiltration Ids
local notation "Cdrv" => constructedBrownianDrivers_contract Ids
local notation "Path" => C(ℝ≥0,Row)

/-- Up to an arbitrary deterministic horizon the actual determinant Doob
law is the literal survival tilt of independent scalar paths. The
continuous capped records form a Borel kernel in the strict start. -/
theorem exists_finiteMixedDoobWindowKernel
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂Ki t y = fellerDoobEigenvalue rate t * h y)
    (yRef : Xi) (T : ℝ≥0) :
    let V := constructedOneWallUpperFamilies (W := W) (n := n) R D L hb hρ hNoise
    let z (y : Xi) (i : Ids) : ↑(insert wall I : Set ℝ) :=
      let yw := regularInteriorUpperInclusion (wall := wall) y
      ⟨yw.val i,yw.property.2 i⟩
    let raw (y : Xi) := oneWallUpperVectorPath V (z y)
    let τ (y : Xi) := oneWallUpperJointClock V (z y)
    let Q (y : Xi) := nnrealKilledDoobMeasure Pdrv y (raw y) (τ y) h
      (fellerDoobEigenvalue rate) T
    ∃ (κ : Kernel Xi Path) (M : MarkovTransitionFamily Xi),
      IsMarkovKernel κ ∧
      (∀ s t,
        letI := actualFiniteMixedUpperInteriorKernel_isSFinite (m := n+1)
          F G hWall hlu hNull R D L hb hρ hNoise (min t T-min s T)
        M.kernel s t = hTransform (Ki (min t T-min s T))
          (fellerDoobEigenvalue rate (min t T-min s T)) h) ∧
      (∀ y, (∀ t, ∀ᵐ p ∂κ y, p t ∈ Xi) ∧
        HasMarkovFiniteDimensionalLaws (κ y) (fun t p => observationIn yRef id (p t))
          (Measure.dirac y) M) ∧
      ∀ y, IsProbabilityMeasure (Q y) ∧
        MeasurableSet {ω | (T : WithTop ℝ≥0) < τ y ω} ∧
        Measurable (liveCarrierPath y (raw y) (T : ℝ)) ∧
        ∃ A : Ωdrv → Path, Measurable A ∧ κ y = (Q y).map A ∧
          ∀ᵐ ω ∂(Pdrv).restrict {ω | (T : WithTop ℝ≥0) < τ y ω},
            ∀ t : ℝ≥0, A ω t = raw y (min t T) ω := by
  intro V z raw τ Q
  let (t : ℝ≥0) : IsSFiniteKernel (Ki t) :=
    actualFiniteMixedUpperInteriorKernel_isSFinite F G hWall hlu hNull R D L hb hρ hNoise t
  let η := fellerDoobEigenvalue rate
  let KL (t : ℝ≥0) := hTransform (Ki t) (η t) h
  have hNullA (N : Set Ωdrv) (hN : Pdrv N = 0) : MeasurableSet[Fdrv 0] N := Cdrv.2.2.2.2.2 N hN
  have hPaths := constructedBrownianDrivers_iIndepFun_paths Ids
  have hVector := constructedBrownianDrivers_vector_increment_indep Ids
  have hK₀ := actualFiniteMixedUpperInteriorKernel_zero (m := n+1) F G hWall hlu hNull R D L hb hρ hNoise
  have hKadd := actualFiniteMixedUpperInteriorKernel_add F G hWall hlu hNull R D L hb hρ hNoise
    hNullA hPaths hVector V
  have semigroup := hTransform_semigroup Ki η hh hPos
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate) hK₀ hKadd hEigen
  let M := MarkovTransitionFamily.ofStoppedSemigroup KL semigroup.2.1 semigroup.1 semigroup.2.2 T
  let O (t : ℝ≥0) (p : Path) := observationIn yRef id (p t)
  have hS : MeasurableSet (Xi : Set Row) := (isOpen_interiorStrictChamber R.isOpen _).measurableSet
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS yRef measurable_id).comp (ContinuousMap.measurable_eval t)
  have hRows (y : Xi) : ∃ (A : Ωdrv → Path), Measurable A ∧ IsProbabilityMeasure (Q y) ∧
      MeasurableSet {ω | (T : WithTop ℝ≥0) < τ y ω} ∧
      Measurable (liveCarrierPath y (raw y) (T : ℝ)) ∧
      (∀ᵐ ω ∂(Pdrv).restrict {ω | (T : WithTop ℝ≥0) < τ y ω},
        ∀ t : ℝ≥0, A ω t = raw y (min t T) ω) ∧
      (∀ t, ∀ᵐ p ∂(Q y).map A, p t ∈ Xi) ∧
      HasMarkovFiniteDimensionalLaws ((Q y).map A) O (Measure.dirac y) M := by
    have C : OneWallUpperKilledCarrierReference Pdrv Fdrv wall y Ki (raw y) (τ y) :=
      finiteMixedUpperKilledCarrierReference F G hWall hlu hNull R D L hb hρ hNoise hNullA hPaths hVector V y
    let observeRaw (t : ℝ≥0) := liveCarrierPath y (raw y) (min t T : ℝ≥0)
    have hStart : nnrealKilledCarrierMeasure Pdrv y (raw y) (τ y) 0 = Measure.dirac y := by
      simpa only [NNReal.coe_zero,hK₀,Kernel.id_apply] using C.rows 0
    obtain ⟨hQp,hFDD⟩ := nnrealKilledDoobMeasure_finite_laws Pdrv y (raw y) (τ y) Fdrv
      C.survival_measurable C.observation_adapted Ki hK₀ hKadd h hh hPos η
      (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
      (fellerDoobEigenvalue_add rate) hEigen C.transitions hStart T
    let : IsProbabilityMeasure (Q y) := hQp
    have hAbs : Q y ≪ Pdrv := withDensity_absolutelyContinuous _ _
    have hAlive : ∀ᵐ ω ∂Q y, (T : WithTop ℝ≥0) < τ y ω :=
      ae_survives_under_nnrealKilledDoobMeasure Pdrv y (raw y) (τ y) h η T (C.survival_measurable T)
    let alive := {ω | (T : WithTop ℝ≥0) < τ y ω}
    have hSurv : MeasurableSet alive := C.survival_measurable T
    have hLive : Q y ≪ (Pdrv).restrict alive := by
      change (Pdrv).withDensity (alive.indicator _) ≪ (Pdrv).restrict alive
      rw [withDensity_indicator hSurv]
      exact withDensity_absolutelyContinuous _ _
    have hCont : ∀ᵐ ω ∂(Pdrv).restrict alive, Continuous (fun t => raw y (min t T) ω) :=
      (ae_restrict_iff' hSurv).2 ((C.continuous_physical T).mono fun _ hC hA => (hC hA).1)
    obtain ⟨A,hA,hReadLive⟩ := exists_measurable_lowerContinuousPath ((Pdrv).restrict alive)
      (fun t => raw y (min t T)) (fun t => C.path_measurable (min t T)) hCont
    have hRead := hLive.ae_le hReadLive
    have hInside (t : ℝ≥0) : ∀ᵐ ω ∂Q y, raw y (min t T) ω ∈ Xi := by
      filter_upwards [hAlive,hAbs.ae_le (C.fixedTime_interior (min t T))] with ω hA hC
      exact hC ((WithTop.coe_le_coe.mpr (min_le_right t T)).trans_lt hA)
    have hPhysical (t : ℝ≥0) : ∀ᵐ p ∂(Q y).map A, p t ∈ Xi := by
      apply (ae_map_iff hA.aemeasurable ((ContinuousMap.measurable_eval t) hS)).2
      filter_upwards [hInside t,hRead] with ω hI hR
      exact (hR t).symm ▸ hI
    have hObs (t : ℝ≥0) : observeRaw t =ᵐ[Q y] O t ∘ A := by
      filter_upwards [hInside t,hRead] with ω hI hR
      apply Subtype.ext
      have hEval : A ω t ∈ Xi := (hR t).symm ▸ hI
      change (liveCarrierPath y (raw y) (min t T : ℝ≥0) ω).val =
        (observationIn yRef id (A ω t)).val
      rw [observationIn_coe_of_mem yRef id _ hEval,hR t]
      simpa only [Real.toNNReal_coe,id_eq] using (liveCarrierPath_coe_of_mem y (raw y)
        (min t T : ℝ≥0) ω (by simpa only [Real.toNNReal_coe] using hI))
    have hMFDD : HasMarkovFiniteDimensionalLaws (Q y) observeRaw (Measure.dirac y) M := hFDD
    exact ⟨A,hA,hQp,hSurv,(C.observation_adapted T).mono ((Fdrv).le T) le_rfl,hReadLive,hPhysical,
      (hMFDD.congr_observations hObs).map_base
      A hA (fun t => (hO t).comp hA) hO (fun _ _ => rfl)⟩
  choose A hA hQp hSurv hTerminal hRead hPhys hFDD using hRows
  let μ (y : Xi) := (Q y).map (A y)
  let (y : Xi) : IsProbabilityMeasure (Q y) := hQp y
  let (y : Xi) : IsProbabilityMeasure (μ y) := (Measure.isProbabilityMeasure_map_iff (hA y).aemeasurable).2
    inferInstance
  let init : Kernel Xi Xi := Kernel.deterministic id measurable_id
  have hFDD' (y : Xi) : HasMarkovFiniteDimensionalLaws (μ y) O (init y) M := by
    simpa only [init,Kernel.deterministic_apply,id_eq] using hFDD y
  have hμ := measurable_continuousPathLaw_of_initialKernel hS yRef μ init M hPhys hFDD'
  let κ : Kernel Xi Path := ⟨μ,hμ⟩
  exact ⟨κ,M,⟨fun _ => inferInstanceAs (IsProbabilityMeasure (μ _))⟩,fun _ _ => rfl,
    fun y => ⟨hPhys y,hFDD y⟩,fun y => ⟨hQp y,hSurv y,hTerminal y,A y,hA y,rfl,hRead y⟩⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
