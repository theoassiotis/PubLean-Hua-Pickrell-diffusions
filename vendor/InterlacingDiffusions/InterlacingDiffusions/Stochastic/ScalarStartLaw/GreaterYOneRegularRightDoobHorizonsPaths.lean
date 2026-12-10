module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightDoobHorizons
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture
public import InterlacingDiffusions.Stochastic.ReflectedCouplingPathLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingFixedTimeJointLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobSourceReference

/-! A projective continuous law of the actual closed physical positions,
both original upper pushes and the original upper Brownian records. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
open ContinuousPathHorizon

section Observation
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall (fun _ => y)}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ} {a b : ℝ → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB)
    (hXBa := hXBa) (hindX := hindX) G E x)


local notation "τ" => G.collisionTime
local notation "LP" => lowerPush G E C.delta x C.prefixes
local notation "UP" => upperPush G E C.delta x C.prefixes

theorem StageConstruction.doobRegulators_continuous_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousOn (fun s => LP s ω) (Iic t) ∧ ContinuousOn (fun s => UP s ω) (Iic t) := by
  filter_upwards [C.continuousAt_before_collision] with ω hc t ht
  constructor
  · intro r hr
    exact (continuousAt_pi.mpr fun i => (hc r ((WithTop.coe_le_coe.mpr (show r ≤ t from hr)).trans_lt ht)).2 i |>.1).continuousWithinAt
  · intro r hr
    exact (continuousAt_pi.mpr fun i => (hc r ((WithTop.coe_le_coe.mpr (show r ≤ t from hr)).trans_lt ht)).2 i |>.2).continuousWithinAt

/-- The actual closed physical carrier remains valid simultaneously
through every live time, including right-wall contacts at random times. -/
theorem StageConstruction.doobPairObservation_physical_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      C.doobPairObservation t ω ∈ ScalarStartLaw.greaterYOneRegularRightPairState n I wall := by
  filter_upwards [C.interlaces_before_collision,C.eventually_observe_live] with ω hi ho t ht
  obtain ⟨j,hj,hp,_⟩ := (ho t ht).exists
  refine ⟨hi t ht,strictMono_through G (C.delta_pos j) (fun _ => C.gap j) _ ω t hj.le,?_,fun k => G.domain ω t k⟩
  intro i
  have he := (hp i).1
  change path G E C.delta x C.prefixes t ω i ∈ insert wall I
  rw [← he]
  exact E.chart_subset_state j ((C.prefixes j).domain i ω t)

end Observation

section Paths
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {a b d : ℝ → ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  (C : SourceConstruction B hB ℱ hBa hind a b d I wall x y)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
  (hSide : ∀ r ∈ I, r < wall)
  (hInd : ∀ (i : Fin n) (k : Fin (n+1)),
    IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)

local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak I I
local notation "Lower" => interiorStrictChamber I (n+1)
local notation "Z" => C.upper.doobPairObservation
local notation "τ" => C.lowerRow.collisionTime
local notation "Π" => liveYProjectionKernel weak I I


local notation "V" => ReflectedPathValues (Fin n) (Fin (n+1))
local notation "LP" => lowerPush C.lowerRow C.exhaustion C.upper.delta x C.upper.prefixes
local notation "UP" => upperPush C.lowerRow C.exhaustion C.upper.delta x C.upper.prefixes
local notation "XB" => (fun i : Fin n => B (.inl i))
local notation "Phys" => ScalarStartLaw.greaterYOneRegularRightPairState n I wall

include R D Rd Dd hSide hInd hNull in
/-- The consistent fixed-start tilts lift jointly to continuous upper and
lower paths, individual contact pushes, and original driver records. Only
deterministic observations are read through the interior carrier. -/
theorem SourceConstruction.fixedStartDoob_continuousPaths_of_projection
    (Q : ℝ≥0 → Kernel Pair Pair) [∀ t, IsSFiniteKernel (Q t)]
    (hQ₀ : Q 0 = Kernel.id) (hQadd : ∀ s t, Q (s+t) = Q t ∘ₖ Q s)
    (KY : ℝ≥0 → Kernel Lower Lower)
    (hProj : ∀ t, Π ∘ₖ Q t = KY t ∘ₖ Π)
    (hStart : (x,y) ∈ Pair)
    (hKilled : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) (⟨(x,y),hStart⟩ : Pair) Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) (⟨(x,y),hStart⟩ : Pair) Z τ s).bind (Q (t-s)))
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = ScalarStartLaw.fellerDoobEigenvalue rate t * h y) :
    let z₀ : Pair := ⟨(x,y),hStart⟩
    let η := ScalarStartLaw.fellerDoobEigenvalue rate
    let W := reflectedPathValues Z LP UP XB
    let μ (T : ℝ≥0) := nnrealKilledDoobMeasure P z₀ Z τ (h ∘ liveYProjection) η T
    ∃ (ν : Measure C(ℝ≥0,V)) (F : ∀ k : ℕ, Ω → Segment V k),
      IsProbabilityMeasure ν ∧ (∀ k : ℕ, Measurable[ℱ (k : ℝ≥0)] (F k)) ∧
      (∀ k : ℕ, ∀ᵐ ω ∂μ k, ∀ t : Iic (k : ℝ≥0), F k ω t = W t ω) ∧
      (∀ k : ℕ, ν.map (ContinuousPathHorizon.restrict k) = (μ k).map (F k)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys) ∧
      (∀ t : ℝ≥0, ∀ᵐ f ∂ν, (observationIn z₀ (fun z : V => z.1) (f t)).val = (f t).1) ∧
      ∃ M : MarkovTransitionFamily Pair,
        (∀ s t, M.kernel s t = hTransform (Q (t-s)) (η (t-s)) (h ∘ liveYProjection)) ∧
        HasMarkovFiniteDimensionalLaws ν (fun t f => observationIn z₀ (fun z : V => z.1) (f t))
          (Measure.dirac z₀) M := by
  intro z₀ η W μ
  let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hfm : Measurable hf := hh.comp measurable_liveYProjection
  have hfp (z : Pair) : 0 < hf z ∧ hf z < ∞ := hPosFin _
  obtain ⟨hProb,hCons,hAlive,_,_⟩ := C.fixedStartDoob_finiteHorizons_of_projection R D Rd Dd hSide hInd hNull
    Q hQ₀ hQadd KY hProj hStart hKilled rate h hh hPosFin hEigen
  let _ (k : ℕ) : IsProbabilityMeasure (μ k) := hProb k
  have hAC (k : ℕ) : μ k ≪ P := withDensity_absolutelyContinuous _ _
  have hSurv (k : ℕ) : ∀ᵐ ω ∂μ k, ((k : ℝ≥0) : WithTop ℝ≥0) < τ ω := (hAlive k).1
  have hτ : IsStoppingTime ℱ τ :=
    ScalarStartLaw.reflectedFirstCollisionTime_isStoppingTime C.lowerRow.path C.lowerRow.adapted
      (Eventually.of_forall C.lowerRow.continuous) hNull
  have hLU := C.upper.individual_pushes_adapted
  obtain ⟨ν,F,hν,hF,hWindow,hLaw⟩ := exists_reflectedPathMeasure_of_coherent_horizons
    P ℱ Z LP UP XB τ hτ (fun A _ hA => hNull A hA) C.upper.doobPairObservation_adapted hLU.1 hLU.2
    (fun i => hBa (.inl i)) C.upper.doobPairObservation_continuous_live C.upper.doobRegulators_continuous_live
    (fun i => (hB (.inl i)).cont) (fun k => μ k) hAC hSurv
    (fun j k hj => hCons j k (Nat.cast_le.mpr hj))
  let _ : IsProbabilityMeasure ν := hν
  have hFm (k : ℕ) : Measurable (F k) := (hF k).mono (ℱ.le _) le_rfl
  have hEq (k : ℕ) : ∀ᵐ ω ∂μ k, ∀ t : Iic (k : ℝ≥0), F k ω t = W t ω := by
    filter_upwards [(hAC k).ae_le hWindow,hSurv k] with ω hw hs t
    exact hw k hs t
  have hDist (k : ℕ) : IdentDistrib (F k) (ContinuousPathHorizon.restrict k) (μ k) ν :=
    ⟨(hFm k).aemeasurable,(measurable_restrict k).aemeasurable,(hLaw k).symm⟩
  have hLoc : IsLocallyClosed (insert wall I) :=
    OneWallRegularTwoLevelStage.isLocallyClosed_oneWall_physicalSpace C.exhaustion hSide
  have hPhys : IsLocallyClosed Phys :=
    interlacingLiveSet_isLocallyClosed (isClosed_greaterYInterlacing n) hLoc hLoc
  have hLive : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys := by
    apply ae_all_time_mem_locallyClosed_of_windows (fun k => μ k) W F hEq hDist
      (hPhys.preimage (continuous_fst : Continuous fun p : V => p.1))
    intro k
    filter_upwards [(hAC k).ae_le C.upper.doobPairObservation_physical_live,hSurv k] with ω hw hs t ht
    exact hw t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)
  have hS : MeasurableSet Pair := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hInitial (ω : Ω) : liveCarrierPath z₀ Z 0 ω = z₀ := by
    apply Subtype.ext
    exact (liveCarrierPath_coe_of_mem z₀ Z 0 ω (by
      rw [Real.toNNReal_zero,C.upper.doobPairObservation_initial]
      exact hStart)).trans (by simpa only [Real.toNNReal_zero] using C.upper.doobPairObservation_initial ω)
  have hTilt (T : ℝ≥0) : nnrealKilledRandomInitialDoobMeasure P z₀ Z τ hf η T = μ T := by
    change nnrealKilledRandomInitialDoobMeasure P z₀ Z τ hf η T =
      nnrealKilledDoobMeasure P z₀ Z τ hf η T
    unfold nnrealKilledRandomInitialDoobMeasure nnrealKilledDoobMeasure
    simp_rw [hInitial]
  have he (t : ℝ≥0) (z : Pair) : ∫⁻ z', hf z' ∂Q t z = η t * hf z :=
    eigen_comp_projection measurable_liveYProjection (Q t) (KY t) (hProj t) hh (hEigen t) z
  have hFixed := C.doobPairObservation_interior_at_deterministic R D Rd Dd hSide hInd hStart
  have hAlive0 : ∀ᵐ ω ∂P, 0 < τ ω := Eventually.of_forall fun ω =>
    bot_le.trans_lt (C.upper.clock_strict_before_collision 0 ω)
  obtain ⟨hRead,hI,M,hJ,hM,hMarkov⟩ := canonicalJointDoobMarkov_of_fixedTime_horizons
    hS z₀ (fun z : V => z.1) measurable_fst P ℱ W Z (fun _ _ => rfl) τ hτ
    C.upper.doobPairObservation_adapted hFixed Q hQ₀ hQadd hf hfm hfp η
    (ScalarStartLaw.fellerDoobEigenvalue_zero rate) (ScalarStartLaw.fellerDoobEigenvalue_pos_finite rate)
    (ScalarStartLaw.fellerDoobEigenvalue_add rate) he hKilled hAlive0 ν F hFm
    (fun k => by rw [hTilt]; exact hLaw k) (fun k => by rw [hTilt]; exact hEq k)
  have hIn : P.map (liveCarrierPath z₀ Z 0) = Measure.dirac z₀ := by
    rw [show liveCarrierPath z₀ Z 0 = fun _ => z₀ from funext hInitial]
    simp
  refine ⟨ν,F,hν,hF,hEq,hLaw,hLive,hRead,M,hM,?_⟩
  have hFD := markovFDD_of_natural_markov ν _ _ M hMarkov
  rwa [hI,hIn] at hFD

end Paths
end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
