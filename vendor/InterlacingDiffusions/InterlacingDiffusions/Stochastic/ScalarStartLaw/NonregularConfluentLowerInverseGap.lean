module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularConfluentLowerMarginal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentObservedLowerInverseGap

/-! The actual lower wall gaps of the continuous nonregular coincident
pair have a finite expected reciprocal integral through time zero. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open PositiveTimePathLaw ContinuousPathHorizon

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
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → ↥Y)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xi) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair

/-- The genuine lower walls of the source nonregular pair have
integrable chart-surviving reciprocal gaps. The sole additional source
identification is the specified determinant representation of the
supplied positive lower eigenfunction. -/
theorem nonregularUnequal_lower_inverseGap_timeIntegral_bound
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {Lb Ly : ℝ≥0} (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun z => deriv a z-b z) I)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂yKilled t y = η t * h y)
    (hNorm : ∀ x : Xi, 0 < H x ∧ H x < ∞)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ)
      (fun z => actualLifetimeRegularDensity G₀ R.dual hNull hc
        (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t z y) x₀)
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (hEnt : IsKernelEntranceLaw
      (fun t => actualFellerKMDoobKernel F₀ R hNull hc hk t (η t) H) ν)
    (z₀ : S) (Q : Measure C(ℝ≥0,Pair)) [IsProbabilityMeasure Q]
    (hInit : ∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀)))
    (hPhys : ∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Sset)
    (M : MarkovTransitionFamily S)
    (hMK : ∀ s t, M.kernel s t =
      actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper (t-s) (η (t-s)) h)
    (hLaw : HasEntranceFiniteDimensionalLaws (Q.map puncture)
      (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ ν t) M) :
    ∃ l u : ℝ, x₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧ ∃ K C : ℝ≥0,
      LipschitzOnWith K (scalarLampertiPrimitive a c) (Icc l u) ∧
      ∀ (T : ℝ), 0 < T → T < 1 → ∀ i j : Fin (n+1), i < j →
        let P := Q.map puncture
        let read : C(Pair,Fin (n+1) → ℝ) := ⟨Prod.snd,continuous_snd⟩
        let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) (n+1))
        let W (t : ℝ) (p : C(PositiveTime,Pair)) := (D t).indicator (fun q =>
          ((q (positiveTimeOfReal t)).2 j - (q (positiveTimeOfReal t)).2 i)⁻¹) p
        Integrable (fun q : ℝ × C(PositiveTime,Pair) => W q.1 q.2) ((volume.restrict (Ioc 0 T)).prod P) ∧
          Integrable (fun p => ∫ t in Ioc 0 T, W t p) P ∧
          (∫ p, (∫ t in Ioc 0 T, W t p) ∂P) ≤
            (K : ℝ)*(C : ℝ) * ∫ t in Ioc 0 T,
              brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a c x₀) t := by
  let P := Q.map puncture
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_puncture.aemeasurable).2 inferInstance
  let kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hSm : MeasurableSet Sset := interlacingLiveSet_measurableSet
    (isClosed_unequalInterlacing (n+1)) R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  obtain ⟨_,_,V,hV,hVlaw⟩ := nonregularUnequal_lowerMarginal_eq_confluent F₀ G₀ R hNull hc hk
    rate h hv hLower hUpper hb hyb hh hPos hEigen hNorm hx₀ g hg hW hDet hJet ν hν hEnt z₀ Q
    hInit hPhys M hMK hLaw
  have hDual : LipschitzOnWith Lb (fun z => deriv a z - (deriv a z - b z)) I := by
    rw [show (fun z => deriv a z - (deriv a z - b z)) = b from funext fun z => by ring]
    exact hb
  exact confluentObservedLower_inverseGap_timeIntegral_bound G₀ R.dual hNull hc kd
    hyb hDual hx₀ g rate hg hW hJet h hh (fun y => (hPos y).1) hDet hEigen
    hSm z₀ liveYProjection measurable_liveYProjection (fun _ => rfl) P hPhys V hV hVlaw

end InterlacingDiffusions.Stochastic.ScalarStartLaw
