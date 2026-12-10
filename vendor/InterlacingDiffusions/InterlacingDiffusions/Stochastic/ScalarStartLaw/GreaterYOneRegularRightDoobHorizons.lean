module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageContact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Kernel.KilledDoobFiniteLaws
public import InterlacingDiffusions.Kernel.KilledDoobLowerClock

/-! Fixed-start lower-only Doob horizons of the actual right-regular
source paths. The eigenfunction is defined only on the interior lower
chamber; physical path contacts are retained at random times. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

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

/-- The unchanged actual upper and autonomous lower paths in pair order. -/
def StageConstruction.doobPairObservation (t : ℝ≥0) (ω : Ω) :
    (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  (path G E C.delta x C.prefixes t ω,G.path t ω)

theorem StageConstruction.doobPairObservation_adapted : StronglyAdapted ℱ C.doobPairObservation :=
  fun t => (path_adapted G E C.delta x C.prefixes t).prodMk (G.adapted t)

theorem StageConstruction.doobPairObservation_initial (ω : Ω) : C.doobPairObservation 0 ω = (x,y) :=
  Prod.ext (path_initial G E C.delta x C.prefixes ω) (G.initial ω)

theorem StageConstruction.doobPairObservation_continuous_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.collisionTime ω →
      ContinuousAt (fun s => C.doobPairObservation s ω) t := by
  filter_upwards [C.continuousAt_before_collision] with ω hc t ht
  exact (hc t ht).1.prodMk (G.continuous ω).continuousAt

end Observation

section Horizons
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

include R D Rd Dd hSide hInd in
/-- Interior observations are justified separately at each deterministic
time. This makes no assertion of simultaneous physical wall avoidance. -/
theorem SourceConstruction.doobPairObservation_interior_at_deterministic
    (hStart : (x,y) ∈ Pair) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ Pair := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact Eventually.of_forall fun ω _ => (C.upper.doobPairObservation_initial ω) ▸ hStart
  filter_upwards [C.ae_live_rankedInterior R D Rd Dd hSide hInd ht] with ω hs hLive
  have hz := hs hLive
  have hPhys := ScalarStartLaw.rankedInteriorTerminal_subset_greaterYOneRegularRightLiveState (wall := wall) hz
  exact ⟨hPhys.1,hPhys.2.1,
    fun i => rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hz (.inl i),
    fun i => rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hz (.inr i)⟩

include R D Rd Dd hSide hInd hNull in
/-- Typed kernel projection and the actual earlier-event killed identity
produce consistent probability tilts, joint Doob finite-dimensional laws,
and the literal lower-clock likelihood on the original source space. -/
theorem SourceConstruction.fixedStartDoob_finiteHorizons_of_projection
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
    let μ (T : ℝ≥0) := nnrealKilledDoobMeasure P z₀ Z τ (h ∘ liveYProjection) η T
    (∀ T, IsProbabilityMeasure (μ T)) ∧
    (∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A → μ t A = μ s A) ∧
    (∀ T : ℝ≥0, (∀ᵐ ω ∂μ T, (T : WithTop ℝ≥0) < τ ω) ∧
      ∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂μ T, (liveCarrierPath z₀ Z t ω).val = Z t ω) ∧
    (∀ T, ∃ M : MarkovTransitionFamily Pair,
      (∀ s t, M.kernel s t = hTransform (Q (min t T-min s T)) (η (min t T-min s T)) (h ∘ liveYProjection)) ∧
      HasMarkovFiniteDimensionalLaws (μ T) (fun t => liveCarrierPath z₀ Z (min t T : ℝ≥0))
        (Measure.dirac z₀) M) ∧
    (∀ T,
      let Yobs := lowerClockObservation (liveYProjection z₀) C.lowerRow.path τ T
      let weight (q : Bool × Lower) := if q.1 = true then ((η T)⁻¹/h (liveYProjection z₀))*h q.2 else 0
      μ T = P.withDensity (weight ∘ Yobs)) := by
  intro z₀ η μ
  let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hfm : Measurable hf := hh.comp measurable_liveYProjection
  have hfp (z : Pair) : 0 < hf z ∧ hf z < ∞ := hPosFin _
  have he (t : ℝ≥0) (z : Pair) : ∫⁻ z', hf z' ∂Q t z = η t * hf z :=
    eigen_comp_projection measurable_liveYProjection (Q t) (KY t) (hProj t) hh (hEigen t) z
  have hS : MeasurableSet Pair := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hAd (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ω _ (ℱ t) _ _ hS z₀ Z t (C.upper.doobPairObservation_adapted t).measurable
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ.le t _ (StageConstruction.measurableSet_survives (G := C.lowerRow) hNull t)
  have hAt0 : ∀ᵐ ω ∂P, Z 0 ω = z₀.val := Eventually.of_forall C.upper.doobPairObservation_initial
  have hAlive0 : ∀ᵐ ω ∂P, 0 < τ ω := Eventually.of_forall fun ω =>
    bot_le.trans_lt (C.upper.clock_strict_before_collision 0 ω)
  have hη := ScalarStartLaw.fellerDoobEigenvalue_pos_finite rate
  have hη₀ := ScalarStartLaw.fellerDoobEigenvalue_zero rate
  have hηAdd := ScalarStartLaw.fellerDoobEigenvalue_add rate
  have hData (T : ℝ≥0) := nnrealKilledDoobMeasure_finite_laws P z₀ Z τ ℱ hτ hAd Q hQ₀ hQadd
    hf hfm hfp η hη₀ hη hηAdd he hKilled
    (nnrealKilledCarrierMeasure_zero_eq_dirac P z₀ Z τ hAt0 hAlive0) T
  have hCons := nnrealKilledDoobMeasure_consistent P z₀ Z τ ℱ hτ
    (fun t => (hAd t).mono (ℱ.le t) le_rfl) Q hf hfm η hη hηAdd he hKilled
  have hFixed := C.doobPairObservation_interior_at_deterministic R D Rd Dd hSide hInd hStart
  let H := hTransform_semigroup Q η hfm hfp hη hη₀ hηAdd hQ₀ hQadd he
  refine ⟨fun T => (hData T).1,hCons,?_,?_,?_⟩
  · intro T
    have hAC : μ T ≪ P := withDensity_absolutelyContinuous _ _
    have hAlive := ae_survives_under_nnrealKilledDoobMeasure P z₀ Z τ hf η T (hτ T)
    refine ⟨hAlive,?_⟩
    intro t ht
    filter_upwards [hAlive,hAC.ae_le (hFixed t)] with ω hA hF
    have hObs := liveCarrierPath_coe_of_mem z₀ Z t ω (by
      simpa only [Real.toNNReal_coe] using hF ((WithTop.coe_le_coe.mpr ht).trans_lt hA))
    simpa only [Real.toNNReal_coe] using hObs
  · intro T
    let M := MarkovTransitionFamily.ofStoppedSemigroup
      (fun u => hTransform (Q u) (η u) hf) H.2.1 H.1 H.2.2 T
    exact ⟨M,fun _ _ => rfl,(hData T).2⟩
  · intro T
    exact nnrealKilledDoobMeasure_eq_lower_clock_tilt P z₀ Z τ τ (EventuallyEq.rfl) T (hFixed T) h η

end Horizons
end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
