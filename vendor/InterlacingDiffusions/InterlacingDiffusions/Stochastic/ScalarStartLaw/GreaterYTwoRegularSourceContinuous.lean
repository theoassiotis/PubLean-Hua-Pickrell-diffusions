module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSourceDoob
public import InterlacingDiffusions.Stochastic.ReflectedCouplingPathLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingFixedTimeJointLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture

/-! The original fixed-start reflected pair and its two moving
regulators on a single continuous law of all its finite Doob horizons. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1600000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open GreaterYRegularCompactStage ScalarTwoRegularSiegmundFamily ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ}
local notation "Idx" => Fin (m+1) ⊕ Fin (m+2)

variable (B : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {l u : ℝ} {hlu : l < u}
  {Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l}
  {Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u}
  {Ld : ℝ≥0} {x : Fin (m+1) → ℝ} {y : Fin (m+2) → ℝ}
  (S : GreaterYTwoRegularSourceSetup (P := P)
    (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
    (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) hlu Dₗ Dᵤ Ld x y)

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)

local notation "I" => Ioo l u
local notation "weak" => {z : (Fin (m+1) → ℝ) × (Fin (m+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (m+1)
local notation "Lower" => interiorStrictChamber I (m+2)
local notation "Z" => pairObservation S.stages
local notation "τ" => S.lower.collisionTime
local notation "Q" => S.scalar.actualGreaterYTwoRegularInteriorPairKernel (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "Kᵞ" => S.scalar.actualGreaterYTwoRegularInteriorLowerKernel (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "Qh" => S.scalar.actualGreaterYTwoRegularInteriorJointDoob (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "η" => fellerDoobEigenvalue

local notation "V" => ReflectedPathValues (Fin (m+1)) (Fin (m+2))
local notation "Path" => C(ℝ≥0,V)
local notation "LP" => lowerPush S.lower S.stages.delta x S.stages.prefixes
local notation "UP" => upperPush S.lower S.stages.delta x S.stages.prefixes
local notation "XB" => (fun i : Fin (m+1) => B (Sum.inl i))
local notation "Physical" => twoRegularGreaterYBlockLiveSet l u (m+1)

include hNull hcross hjoint hInd in
/-- The continuous measure realizes every original fixed-start Doob
horizon, retaining both individual pushes and the original upper driver
records. The physical pair is live simultaneously, and its interior
observation process has the actual joint Doob transitions. -/
theorem greaterYTwoRegular_source_fixedStartDoob_continuous
    (R : ScalarDiffusionRegularOn a b I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hStart : (x,y) ∈ Pair)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kᵞ t y = η rate t * h y) :
    let z₀ : Pair := ⟨(x,y),hStart⟩
    let W := reflectedPathValues Z LP UP XB
    let μ (T : ℝ≥0) := nnrealKilledDoobMeasure P z₀ Z τ (h ∘ liveYProjection) (η rate) T
    ∃ (ν : Measure Path) (F : ∀ k : ℕ, Ω → Segment V k),
      IsProbabilityMeasure ν ∧ (∀ k : ℕ, Measurable[ℱ (k : ℝ≥0)] (F k)) ∧
      (∀ k : ℕ, ∀ᵐ ω ∂μ k, ∀ t : Iic (k : ℝ≥0), F k ω t = W t ω) ∧
      (∀ k : ℕ, ν.map (ContinuousPathHorizon.restrict k) = (μ k).map (F k)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Physical) ∧
      (∀ t : ℝ≥0, ∀ᵐ f ∂ν, (observationIn z₀ (fun z : V => z.1) (f t)).val = (f t).1) ∧
      ∃ M : MarkovTransitionFamily Pair,
        (∀ s t, M.kernel s t = Qh rate h (t-s)) ∧
        HasMarkovFiniteDimensionalLaws ν (fun t f => observationIn z₀ (fun z : V => z.1) (f t))
          (Measure.dirac z₀) M := by
  intro z₀ W μ
  let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hfm : Measurable hf := hh.comp measurable_liveYProjection
  have hfp (z : Pair) : 0 < hf z ∧ hf z < ∞ := hPosFin _
  obtain ⟨hProb,hCons,hAlive,_,_⟩ := greaterYTwoRegular_source_fixedStartDoob_finiteHorizons
    B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb hStart rate h hh hPosFin hEigen
  let _ (k : ℕ) : IsProbabilityMeasure (μ k) := hProb k
  have hAC (k : ℕ) : μ k ≪ P := withDensity_absolutelyContinuous _ _
  have hSurv (k : ℕ) : ∀ᵐ ω ∂μ k, ((k : ℝ≥0) : WithTop ℝ≥0) < τ ω := (hAlive k).1
  have hτ := S.lower.collisionTime_isStoppingTime hNull
  have hZ := pairObservation_adapted S.stages
  have hZc := pairObservation_continuousAt_before_collision S.stages
  have hLU := S.stages.individual_pushes_adapted
  have hLUc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousOn (fun s => LP s ω) (Iic t) ∧ ContinuousOn (fun s => UP s ω) (Iic t) := by
    filter_upwards [S.stages.path_push_continuousAt_before_collision] with ω hP t ht
    exact ⟨fun r hr => (hP r ((WithTop.coe_le_coe.mpr (show r ≤ t from hr)).trans_lt ht)).2.1.continuousWithinAt,
      fun r hr => (hP r ((WithTop.coe_le_coe.mpr (show r ≤ t from hr)).trans_lt ht)).2.2.continuousWithinAt⟩
  obtain ⟨ν,F,hν,hF,hWindow,hLaw⟩ := exists_reflectedPathMeasure_of_coherent_horizons
    P ℱ Z LP UP XB τ hτ (fun A _ hA => hNull A hA) hZ hLU.1 hLU.2
    (fun i => hBa (.inl i)) hZc hLUc (fun i => (hB (.inl i)).cont)
    (fun k => μ k) hAC hSurv (fun j k hj => hCons j k (Nat.cast_le.mpr hj))
  let _ : IsProbabilityMeasure ν := hν
  have hFm (k : ℕ) : Measurable (F k) := (hF k).mono (ℱ.le _) le_rfl
  have hEq (k : ℕ) : ∀ᵐ ω ∂μ k, ∀ t : Iic (k : ℝ≥0), F k ω t = W t ω := by
    filter_upwards [(hAC k).ae_le hWindow,hSurv k] with ω hw hs t
    exact hw k hs t
  have hDist (k : ℕ) : IdentDistrib (F k) (ContinuousPathHorizon.restrict k) (μ k) ν :=
    ⟨(hFm k).aemeasurable,(measurable_restrict k).aemeasurable,(hLaw k).symm⟩
  have hPhys : IsLocallyClosed Physical :=
    interlacingLiveSet_isLocallyClosed (isClosed_greaterYInterlacing (m+1))
      isClosed_Icc.isLocallyClosed isClosed_Icc.isLocallyClosed
  have hy : StrictMono y := hStart.2.1
  have hP := pairObservation_mem_live S.stages hy
  have hLive : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Physical := by
    apply ae_all_time_mem_locallyClosed_of_windows (fun k => μ k) W F hEq hDist
      (hPhys.preimage (continuous_fst : Continuous fun p : V => p.1))
    intro k
    filter_upwards [(hAC k).ae_le hP,hSurv k] with ω hw hs t ht
    exact hw t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)
  have hS : MeasurableSet Pair := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing (m+1))
    isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hInitial (ω : Ω) : liveCarrierPath z₀ Z 0 ω = z₀ := by
    have hObs := pairObservation_initial S.stages ω
    apply Subtype.ext
    exact (liveCarrierPath_coe_of_mem z₀ Z 0 ω (by
      rw [Real.toNNReal_zero,hObs]
      exact hStart)).trans (by simpa only [Real.toNNReal_zero] using hObs)
  have hTilt (T : ℝ≥0) : nnrealKilledRandomInitialDoobMeasure P z₀ Z τ hf (η rate) T = μ T := by
    change nnrealKilledRandomInitialDoobMeasure P z₀ Z τ hf (η rate) T =
      nnrealKilledDoobMeasure P z₀ Z τ hf (η rate) T
    unfold nnrealKilledRandomInitialDoobMeasure nnrealKilledDoobMeasure
    simp_rw [hInitial]
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) :=
    S.scalar.actualGreaterYTwoRegularInteriorPairKernel_isSFinite hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos t
  obtain ⟨ha,hp,_⟩ := greaterYTwoRegular_source_physicalKernelAlgebra
    B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb
  have hK₀ : Q 0 = Kernel.id :=
    S.scalar.actualGreaterYTwoRegularInteriorPairKernel_zero hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
  have hKAdd := S.scalar.actualGreaterYTwoRegularInteriorPairKernel_add_of_closed hlu hNull Ld
    S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos ha
  have hProj := S.scalar.actualGreaterYTwoRegularInterior_projection_of_closed hlu hNull Ld
    S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos hp
  have hEig (t : ℝ≥0) (z : Pair) : ∫⁻ z', hf z' ∂Q t z = η rate t * hf z :=
    eigen_comp_projection measurable_liveYProjection (Q t) (Kᵞ t) (hProj t) hh (hEigen t) z
  have hT (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (Q (t-s)) :=
    S.scalar.regularInteriorPairKilledLaw_eq_bind hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos B hB ℱ hBa hind
      S.lower S.stages hNull hcross hjoint hInd S.primal_drift_eq S.dual_drift_eq hy hStart z₀ hst A hA
      (greaterYTwoRegular_source_block_rows B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb
        (tsub_pos_of_lt hst))
  have hFixed (t : ℝ≥0) := regularPairObservation_interior_at_deterministic (E := S.swapped)
    hlu B hB ℱ hBa hind S.lower S.stages hInd S.primal_drift_eq S.dual_drift_eq hy hStart t
  obtain ⟨hRead,hI,M,hJ,hM,hMarkov⟩ := canonicalJointDoobMarkov_of_fixedTime_horizons
    hS z₀ (fun z : V => z.1) measurable_fst P ℱ W Z (fun _ _ => rfl) τ hτ hZ hFixed Q hK₀ hKAdd
    hf hfm hfp (η rate) (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hEig hT (collisionTime_pos S.stages) ν F hFm
    (fun k => by rw [hTilt]; exact hLaw k) (fun k => by rw [hTilt]; exact hEq k)
  have hIn : P.map (liveCarrierPath z₀ Z 0) = Measure.dirac z₀ := by
    rw [show liveCarrierPath z₀ Z 0 = fun _ => z₀ from funext hInitial]
    simp
  refine ⟨ν,F,hν,hF,hEq,hLaw,hLive,hRead,M,hM,?_⟩
  have hFD := markovFDD_of_natural_markov ν _ _ M hMarkov
  rwa [hI,hIn] at hFD

end InterlacingDiffusions.Stochastic.ScalarStartLaw
