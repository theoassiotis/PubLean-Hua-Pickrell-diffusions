module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorKilledLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorDoobSemigroup
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Kernel.KilledDoobFiniteLaws
public import InterlacingDiffusions.Kernel.KilledDoobLowerClock

/-! Fixed-start finite-horizon Doob laws on the original physical
paths, with interior deterministic observations and the original
interior lower eigenfunction hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1100000

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
local notation "Idx" => Fin n ⊕ Fin (n+1)

variable (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {l u : ℝ} {hlu : l < u}
  {Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l}
  {Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u}
  {Ld : ℝ≥0} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (S : GreaterYTwoRegularSourceSetup (P := P)
    (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
    (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) hlu Dₗ Dᵤ Ld x y)

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)

open ScalarTwoRegularSiegmundFamily

local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "Lower" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Z" => pairObservation S.stages
local notation "τ" => S.lower.collisionTime
local notation "Q" => S.scalar.actualGreaterYTwoRegularInteriorPairKernel (n := n)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "Kᵞ" => S.scalar.actualGreaterYTwoRegularInteriorLowerKernel (n := n)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "Π" => liveYProjectionKernel weak (Ioo l u) (Ioo l u)
local notation "Qh" => S.scalar.actualGreaterYTwoRegularInteriorJointDoob (n := n)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos

include hNull hcross hjoint hInd in
/-- The lower-only tilt from an admissible deterministic start gives
consistent probability measures with the actual joint finite-dimensional
Doob laws. Projection is supplied as the actual killed lower identity. -/
theorem greaterYTwoRegular_interior_fixedStartDoob_finiteHorizons_of_projection
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hStart : (x,y) ∈ Pair)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kᵞ t y = fellerDoobEigenvalue rate t * h y)
    (hProj : ∀ t, Π ∘ₖ Q t = Kᵞ t ∘ₖ Π) :
    let z₀ : Pair := ⟨(x,y),hStart⟩
    let η := fellerDoobEigenvalue rate
    let μ (T : ℝ≥0) := nnrealKilledDoobMeasure P z₀ Z τ (h ∘ liveYProjection) η T
    (∀ T, IsProbabilityMeasure (μ T)) ∧
    (∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A → μ t A = μ s A) ∧
    (∀ T : ℝ≥0, (∀ᵐ ω ∂μ T, (T : WithTop ℝ≥0) < τ ω) ∧
      ∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂μ T, (liveCarrierPath z₀ Z t ω).val = Z t ω) ∧
    (∀ T, ∃ M : MarkovTransitionFamily Pair,
      (∀ s t, M.kernel s t = Qh rate h (min t T-min s T)) ∧
      HasMarkovFiniteDimensionalLaws (μ T) (fun t => liveCarrierPath z₀ Z (min t T : ℝ≥0))
        (Measure.dirac z₀) M) ∧
    (∀ T,
      let Yobs := lowerClockObservation (liveYProjection z₀) S.lower.path τ T
      let weight (q : Bool × Lower) := if q.1 = true then ((η T)⁻¹/h (liveYProjection z₀))*h q.2 else 0
      μ T = P.withDensity (weight ∘ Yobs)) := by
  intro z₀ η μ
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) :=
    S.scalar.actualGreaterYTwoRegularInteriorPairKernel_isSFinite hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos t
  have hK₀ : Q 0 = Kernel.id :=
    S.scalar.actualGreaterYTwoRegularInteriorPairKernel_zero hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
  have hClosedAdd := S.scalar.actualGreaterYTwoRegularPairSemigroup_add_of_ambient hlu hNull Ld
    S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
    (greaterYTwoRegular_source_ambientBlockKernel_add B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb)
  have hKadd := S.scalar.actualGreaterYTwoRegularInteriorPairKernel_add_of_closed hlu hNull Ld
    S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos hClosedAdd
  let hJ : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hJm : Measurable hJ := hh.comp measurable_liveYProjection
  have hJPos (z : Pair) : 0 < hJ z ∧ hJ z < ∞ := hPosFin _
  have hJe (t : ℝ≥0) (z : Pair) : ∫⁻ z', hJ z' ∂Q t z = η t * hJ z :=
    eigen_comp_projection measurable_liveYProjection (Q t) (Kᵞ t) (hProj t) hh (hEigen t) z
  have hS : MeasurableSet Pair := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
    isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hAd (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ω _ (ℱ t) _ _ hS z₀ Z t (pairObservation_adapted S.stages t).measurable
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ.le t _ (measurableSet_survives (G := S.lower) hNull t)
  have hy : StrictMono y := hStart.2.1
  have hT (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (Q (t-s)) :=
    S.scalar.regularInteriorPairKilledLaw_eq_bind hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos B hB ℱ hBa hind
      S.lower S.stages hNull hcross hjoint hInd S.primal_drift_eq S.dual_drift_eq hy hStart z₀ hst A hA
      (greaterYTwoRegular_source_block_rows B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb
        (tsub_pos_of_lt hst))
  have hη := fellerDoobEigenvalue_pos_finite rate
  have hη₀ := fellerDoobEigenvalue_zero rate
  have hηAdd := fellerDoobEigenvalue_add rate
  have hData (T : ℝ≥0) := nnrealKilledDoobMeasure_finite_laws P z₀ Z τ ℱ hτ hAd Q hK₀ hKadd
    hJ hJm hJPos η hη₀ hη hηAdd hJe hT (regularInteriorPairKilledLaw_zero B hB ℱ hBa hind S.lower S.stages hStart) T
  have hCons := nnrealKilledDoobMeasure_consistent P z₀ Z τ ℱ hτ
    (fun t => (hAd t).mono (ℱ.le t) le_rfl) Q hJ hJm η hη hηAdd hJe hT
  have hLive (t : ℝ≥0) := regularPairObservation_interior_at_deterministic (E := S.swapped)
    hlu B hB ℱ hBa hind S.lower S.stages hInd S.primal_drift_eq S.dual_drift_eq hy hStart t
  let H := hTransform_semigroup Q η hJm hJPos hη hη₀ hηAdd hK₀ hKadd hJe
  refine ⟨fun T => (hData T).1,hCons,?_,?_,?_⟩
  · intro T
    have hAC : μ T ≪ P := withDensity_absolutelyContinuous _ _
    have hSurvive := ae_survives_under_nnrealKilledDoobMeasure P z₀ Z τ hJ η T (hτ T)
    refine ⟨hSurvive,?_⟩
    intro t ht
    filter_upwards [hSurvive,hAC.ae_le (hLive t)] with ω hAlive hL
    have hObs := liveCarrierPath_coe_of_mem z₀ Z t ω (by
      simpa only [Real.toNNReal_coe] using hL ((WithTop.coe_le_coe.mpr ht).trans_lt hAlive))
    simpa only [Real.toNNReal_coe] using hObs
  · intro T
    let M := MarkovTransitionFamily.ofStoppedSemigroup
      (fun u => hTransform (Q u) (η u) hJ) H.2.1 H.1 H.2.2 T
    exact ⟨M,fun _ _ => rfl,(hData T).2⟩
  · intro T
    exact nnrealKilledDoobMeasure_eq_lower_clock_tilt P z₀ Z τ τ (EventuallyEq.rfl) T
      (hLive T) h η

end InterlacingDiffusions.Stochastic.ScalarStartLaw
