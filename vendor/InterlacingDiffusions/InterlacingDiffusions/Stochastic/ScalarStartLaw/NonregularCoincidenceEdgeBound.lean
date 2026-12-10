module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CoincidenceStoppedRestartActual
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointRestartEdgePush

/-! Uniform stopped physical edge bounds on the anchored determinant entrance. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos)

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

include hNorm hyb in
/-- An outer coordinate of the nonregular unequal determinant entrance
has a uniform bound on each delayed individual regulator increment.
The bound uses the same fixed chart exit for every delay. -/
theorem nonregularPositiveTimeFull_chartTerminal_edgePushBound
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
    (l u : ℝ) (hSeg : Icc l u ⊆ I)
    (D : ℝ≥0) (hD : ∀ z ∈ Icc l u, ‖b z‖ ≤ (D : ℝ))
    (T : ℝ≥0) (hT : 0 < T) (F : NPath → C(ℝ≥0,Pair)) (hF : Measurable F)
    (hInit : ∀ p, 0 < jointIntervalChartSensor l u (F p 0))
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (s : PositiveTime) (lower : Bool) (i : Fin (n+2))
    (hWall : (InterlacingWallIndices.unequal (n+1)).lower i = none ∨
      (InterlacingWallIndices.unequal (n+1)).upper i = none) :
    let terminal := coincidenceChartTerminalTime (jointIntervalChartSensor l u) T hT F hInit
    (∫⁻ p, ENNReal.ofReal (physicalPushValue lower i (p (terminal p)) - physicalPushValue lower i (p s)) ∂N) ≤
      ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ)) := by
  intro terminal
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor l u
  let Bnd := ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ))
  let cost : Pair → ℝ≥0∞ := fun _ => 0
  let G : ℝ × NPath → ℝ≥0∞ := fun _ => 0
  have hRowsBound (z : S) (hz : z ∈ nonregularUnequalStrictStates I (n+1)) (hInside : 0 < sensor z.val) :
      (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-s.val) lower i (canonicalReflectedPositionPushPaths p)
        ∂J z) ≤ Bnd + ∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-s.val) cost
          (canonicalReflectedPositionPushPaths p) ∂J z := by
    have hEdge := nonregularJointRestartRow_lintegral_stoppedEdgePush_le
      F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen
      z₀ ⟨z,hz⟩ (J z) (hRows z hz) (T-s.val) l u hSeg D hD hInside.le i hWall lower
    have hTle : ((T-s.val : ℝ≥0) : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr tsub_le_self
    have hCap : ENNReal.ofReal (u-l+((T-s.val : ℝ≥0) : ℝ)*(D : ℝ)) ≤ Bnd :=
      ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right hTle D.coe_nonneg))
    exact hEdge.trans (hCap.trans (le_add_of_nonneg_right zero_le))
  have h := nonregularPositiveTimeFull_chartTerminal_pushBound
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb K hb hρ hNoise hh hPos hEigen hNorm
    z₀ μ hμ Q P N hQSDER hTails hProject hFDD hPPhys J hRows hAllRows
    sensor T hT F hF hInit hPhysical s lower i Bnd cost measurable_const G measurable_const.aemeasurable
    (Eventually.of_forall fun _ _ => zero_le) hRowsBound
  simpa only [terminal,G,lintegral_zero,add_zero] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
