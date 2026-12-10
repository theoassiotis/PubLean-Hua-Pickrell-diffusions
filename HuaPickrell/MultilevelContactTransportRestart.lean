module

public import HuaPickrell.MultilevelContactTransportPrefix
public import HuaPickrell.MultilevelContactTransportJoint

/-! The literal contact limit on the exact strict joint-start restart law. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open LaguerreGeneral.Internal
open HuaPickrell.ContactLocalTime

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time m}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B r ω) inferInstance) (ℱ r) P}
  {E : ScalarInteriorExhaustion whole 0}

/-- Construct a strict joint-start law on which every incident moving-wall
push is one half of the limit of the actual bracket-weighted curvature. -/
theorem exists_hpJointRestart_contactLimits
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (s : ℂ) (n : ℕ)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB ℱ hBa hind)
    (z₀ : UnequalInitialLive whole (n+1)) (z : NonregularUnequalStrictState whole (n+1)) :
    ∃ ν : Measure C(Time, ReflectedPathValues (Fin (n+2)) (Fin (n+1))),
      NonregularJointRestartRow a (drift s (n+2)) z₀ z.val (hpJointTransitions hNull s n F G) ν ∧
      ∀ (T : Time) (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool),
        (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
          else (InterlacingWallIndices.unequal (n+1)).upper i) = some k →
        TendstoInMeasure ν (canonicalContactOccupation a (fun _ => T) i k) atTop
          (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) ∧
        TendstoInMeasure ν (fun m => canonicalRightOccupation a (fun _ => T) i k lower (width m)) atTop
          (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) := by
  let r := rowRegularity s n
  let C := rowCoefficients s n
  let H := hpNonregularSourceData hNull s n E F G
  let R := hp_fibre_regular s (n+2)
  let weight := physicalLowerWeight s (n+1)
  let rate := eigenvalue s (n+2)
  obtain ⟨K, ν, path, hRow, _, _, _, hFm, hFPath, hLaw, hHorizon, _, _, _, ⟨A⟩⟩ :=
    exists_actualNonregularUnequalJointStartFullLaw_withPrefixes F G R hNull r.c_mem r.k_pos
      rate weight r.v_mem (r.lower_inaccessible rfl) (r.upper_inaccessible rfl)
      C.L H.dualL C.K C.drift_lipschitz H.dual_drift_lipschitz C.modulus C.noise_le
      H.lower_weight_measurable H.lower_weight_pos_fin H.lower_eigen z₀ z
  refine ⟨ν, hRow, ?_⟩
  intro T i k lower hw
  let x : GTInteriorRow whole (n+1) := ⟨z.val.val.1, z.property.1, z.val.property.2.2.1⟩
  let y : StrictUnequalInitialFibre x := ⟨z.val.val.2, z.property.2⟩
  let μ := Measure.dirac y
  let _ : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let Ix := Fin (n+2) ⊕ Fin (n+1)
  let P₁ := constructedBrownianDriverMeasure Ix
  let D := constructedBrownianDriver Ix
  let _ : IsProbabilityMeasure P₁ := constructedBrownianDriverMeasure_probability Ix
  let Ξ := InitialProductSpace μ P₁
  let Pj := (μ.prod P₁).completion
  let _ : IsProbabilityMeasure Pj := completion_probability _
  let ℱj := initialProductCompleteFiltration μ P₁
    (driverVectorNaturalFiltration D (constructedCouplingDriver_measurable Ix))
  let M := ⌈T⌉₊
  have hTM : T ≤ (M : Time) := Nat.le_ceil _
  let Q := nnrealKilledRandomInitialDoobMeasure Pj z₀ K.observation K.lifetime
    (weight ∘ liveYProjection) (fellerDoobEigenvalue rate) (M : Time)
  let _ : IsProbabilityMeasure Q := (hHorizon M).1
  have hAC : Q ≪ Pj := (hHorizon M).2.1.absolutelyContinuous
  have hAlive := (hHorizon M).2.2
  have hRead := Filter.Eventually.mono (Filter.Eventually.and (hAC.ae_le hFPath) hAlive)
    fun _ hw => hw.1 M hw.2
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P₁ _ N hN
  have hb : Continuous (drift s (n+2)) := by
    unfold drift
    fun_prop
  obtain ⟨_, _, _, hcross, hjoint⟩ := initialProductComplete_driverVector_contract μ P₁ D
    (constructedBrownianDrivers_contract Ix).1 (constructedCouplingDriver_measurable Ix)
    (constructedBrownianDrivers_iIndepFun_paths Ix)
  have hPathMeas := (hFm M).mono (ℱj.le _) le_rfl
  exact ⟨canonicalContactOccupation_limit_of_twoLevelPrefixes A hcross hjoint hNullJ hb hAC
    ν M (path M) hPathMeas (hLaw M) hRead hAlive T hTM i k lower hw,
    canonicalRightOccupation_limit_of_twoLevelPrefixes A hcross hjoint hNullJ hb hAC
      ν M (path M) hPathMeas (hLaw M) hRead hAlive T hTM i k lower hw⟩

/-- The strict joint-start law has the original smooth contact limit. -/
theorem exists_hpJointRestart_contactOccupation
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (s : ℂ) (n : ℕ)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB ℱ hBa hind)
    (z₀ : UnequalInitialLive whole (n+1)) (z : NonregularUnequalStrictState whole (n+1)) :
    ∃ ν : Measure C(Time, ReflectedPathValues (Fin (n+2)) (Fin (n+1))),
      NonregularJointRestartRow a (drift s (n+2)) z₀ z.val (hpJointTransitions hNull s n F G) ν ∧
      ∀ (T : Time) (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool),
        (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
          else (InterlacingWallIndices.unequal (n+1)).upper i) = some k →
        TendstoInMeasure ν (canonicalContactOccupation a (fun _ => T) i k) atTop
          (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) := by
  obtain ⟨ν, hRow, h⟩ := exists_hpJointRestart_contactLimits hNull s n F G z₀ z
  exact ⟨ν, hRow, fun T i k lower hw => (h T i k lower hw).1⟩

/-- The strict joint-start occupation limit belongs to any exact restart row,
by the checked canonical uniqueness of that full reflected law. -/
theorem hpJointRestart_contactOccupation
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (s : ℂ) (n : ℕ)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB ℱ hBa hind)
    (z₀ : UnequalInitialLive whole (n+1)) (z : NonregularUnequalStrictState whole (n+1))
    (ν : Measure C(Time, ReflectedPathValues (Fin (n+2)) (Fin (n+1))))
    (hRow : NonregularJointRestartRow a (drift s (n+2)) z₀ z.val (hpJointTransitions hNull s n F G) ν)
    (T : Time) (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = some k) :
    TendstoInMeasure ν (canonicalContactOccupation a (fun _ => T) i k) atTop
      (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) := by
  obtain ⟨ν', hRow', hContact⟩ := exists_hpJointRestart_contactOccupation hNull s n F G z₀ z
  rw [hRow.law_eq (hp_fibre_regular s (n+2)) hRow']
  exact hContact T i k lower hw

/-- Exact reflected-law uniqueness preserves the literal one-sided window
limit for any canonical strict joint-start row. -/
theorem hpJointRestart_rightOccupation
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (s : ℂ) (n : ℕ)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB ℱ hBa hind)
    (z₀ : UnequalInitialLive whole (n+1)) (z : NonregularUnequalStrictState whole (n+1))
    (ν : Measure C(Time, ReflectedPathValues (Fin (n+2)) (Fin (n+1))))
    (hRow : NonregularJointRestartRow a (drift s (n+2)) z₀ z.val (hpJointTransitions hNull s n F G) ν)
    (T : Time) (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = some k) :
    TendstoInMeasure ν (fun m => canonicalRightOccupation a (fun _ => T) i k lower (width m)) atTop
      (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) := by
  obtain ⟨ν', hRow', hContact⟩ := exists_hpJointRestart_contactLimits hNull s n F G z₀ z
  rw [hRow.law_eq (hp_fibre_regular s (n+2)) hRow']
  exact (hContact T i k lower hw).2

end HuaPickrell.Multilevel
