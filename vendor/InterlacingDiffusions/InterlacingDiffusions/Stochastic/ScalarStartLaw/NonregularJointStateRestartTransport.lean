module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointStateRestartEntrance
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartTransport

/-! Conditional full position and push laws at positive cuts of the nonregular entrance. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_tendsto)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Sset" => interlacingLiveSet (unequalInitialWeak (n+1)) I I
local notation "S" => UnequalInitialLive I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → ↥Y)
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xi) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair

variable {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
  (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
  (hEigen : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y = fellerDoobEigenvalue rate t * h y)
  (hNorm : ∀ x : interiorStrictChamber I (n+2),
    0 < kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x ∧
    kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x < ∞)

local notation "M" =>
  actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen


local notation "Path" => C(ℝ≥0,V)
local notation "PPath" => C(PositiveTime,Pair)
local notation "NPath" => C(PositiveTime,V)

include hNorm in
/-- Restrict to any event in the observed positive joint past. The
continuation of the positions and both individual push increments is
the mixture of deterministic joint-state rows against the retained
state at the cut. -/
theorem nonregularPositiveTimeFull_map_positionPush_restart
    (z₀ : S) (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (Q : Kernel Xi Path) [IsMarkovKernel Q]
    (P : Measure PPath) (N : Measure NPath) [IsProbabilityMeasure N]
    (hQSDER : ∀ x, HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1)))
    (hTails : ∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
      Q ∘ₘ μ (initialContactTime j))
    (hProject : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (hFDD : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ μ t) M)
    (hPPhys : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Sset)
    (J : Kernel S Path) [IsMarkovKernel J]
    (hRows : ∀ z ∈ nonregularUnequalStrictStates I (n+1), NonregularJointRestartRow a b z₀ z M (J z))
    (hAllRows : ∀ z, ∃ w : NonregularUnequalStrictState I (n+1), NonregularJointRestartRow a b z₀ w.val M (J z))
    (s : PositiveTime) (D : Set NPath)
    (hD : MeasurableSet[entranceHistorySpace (nonregularPositiveTimeJointObservation z₀) s.val] D) :
    ((N.restrict D).map (restrictCentered s)).map canonicalReflectedPositionPushPaths =
      (J ∘ₘ ((N.restrict D).map (nonregularPositiveTimeJointObservation z₀ s.val))).map
        canonicalReflectedPositionPushPaths := by
  obtain ⟨hE,hZM,hMarg,hNFDD,hRec,hRead,hSDER,hPhys,hNo,hCut⟩ :=
    nonregularPositiveTimeFull_restartInputs F₀ G₀ R hNull hc hk rate h hv hLower hUpper
      Lb K hb hρ hNoise hh hPos hEigen hNorm z₀ μ hμ Q P N hQSDER hTails hProject hFDD hPPhys s
  let Z := nonregularPositiveTimeJointObservation z₀
  let F : NPath → Path := restrictCentered s
  let O (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hF : Measurable F := measurable_restrictCentered s
  let : IsProbabilityMeasure (N.map F) := hE
  have hS : MeasurableSet (Sset : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hObs (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hShift := actualNonregularJointDoobTransitionFamily_shift F₀ G₀ R hNull hc hk rate h
    hv hLower hUpper Lb K hb hρ hNoise hh hPos hEigen s.val
  have hReconstruct (t : ℝ≥0) :
      Z (s.val+t) =ᵐ[N] O t ∘ canonicalReflectedPositions ∘ F :=
    Eventually.of_forall (hRec t)
  have hReadF (t : ℝ≥0) :
      (fun p => (O t (canonicalReflectedPositions (F p))).val) =ᵐ[N] fun p => (F p t).1 :=
    hRead.mono fun p hp => hp t
  have hJointRows : ∀ᵐ z ∂N.map (Z s.val), HasMarkovFiniteDimensionalLaws (J z)
      (fun t => O t ∘ canonicalReflectedPositions) (Measure.dirac z) (entranceShiftTransitions M s.val) := by
    rw [hShift]
    exact hCut.mono fun z hz => (hRows z hz).jointFDD
  have hReadJ : ∀ᵐ z ∂N.map (Z s.val), ∀ t,
      (fun p => (O t (canonicalReflectedPositions p)).val) =ᵐ[J z] fun p => (p t).1 :=
    hCut.mono fun z hz t => (hRows z hz).physical.mono fun p hp =>
      observationIn_coe_of_mem z₀ id _ (hp t)
  have hSDERJ (z : S) : HasCanonicalReflectedSDER (J z) a b I (InterlacingWallIndices.unequal (n+1)) := by
    obtain ⟨w,hw⟩ := hAllRows z
    exact hw.sder
  let : IsProbabilityMeasure (N.map (Z s.val)) :=
    (Measure.isProbabilityMeasure_map_iff (hZM s.val).aemeasurable).2 inferInstance
  have hMixture := hasCanonicalReflectedSDER_mixture R (InterlacingWallIndices.unequal (n+1))
    (N.map (Z s.val)) J hSDERJ
  exact map_canonicalReflectedPositionPushPaths_restrict_of_entranceFDD R
    (InterlacingWallIndices.unequal (n+1)) N Z hZM _ hMarg M hNFDD s.val s.property D hD
    F hF J O hObs Subtype.val measurable_subtype_coe hReconstruct hReadF hJointRows hReadJ hSDER
    hMixture (hPhys.mono fun p hp t => (hp t).2.1) (fun t _ i j => hNo t i j)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
