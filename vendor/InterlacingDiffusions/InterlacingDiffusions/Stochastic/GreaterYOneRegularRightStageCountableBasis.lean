module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageCountableJoined
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightDoobHorizonsCountableSDER
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightRandomInteriorKilledLaw
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreKilledLaw
public import InterlacingDiffusions.Stochastic.RandomInitialFixedTimeDoobHorizons

/-! Actual arbitrary-random-start reference kernel basis. The countable
initial-chart selection preserves the original Brownian basis, conditional
killed laws, autonomous lower row, and local SDER under lower-only tilts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {n : ℕ} (A : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ξ → ℝ)
  (hA : ∀ i, IsBrownianReal (A i) Q) (ℱA ℱY : Filtration ℝ≥0 mΞ)
  (hAa : ∀ i, StronglyAdapted ℱA (A i))
  (hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q)
  (hYBa : ∀ i, StronglyAdapted ℱY (A (.inr i)))
  (hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A (.inr i) t ω-A (.inr i) s ω) inferInstance) (ℱY s) Q)
  (hYJ : ℱY ≤ ℱA)
  {x : Fin n → ℝ} {y : Ξ → Fin (n+1) → ℝ}
  (C : CountableSourceConstruction A hA ℱA ℱY hAa hindA hYBa hindY hYJ a b d I wall x y)
  (hSide : ∀ z ∈ I, z < wall)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => A i t ω-A i s ω) (fun ω => A j t ω-A j s ω) Q)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (A i t ω-A i s ω,A j t ω-A j s ω)) inferInstance) (ℱA s) Q)
  (hNullY : ∀ N : Set Ξ, Q N=0 → MeasurableSet[ℱY 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => A (.inl i) t ω) (fun ω t => A (.inr j) t ω) Q)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Pair" => (Fin n → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {p : Pair | greaterYInterlaces p.1 p.2}
local notation "PairI" => interlacingLiveSet weak I I
local notation "Phys" => greaterYOneRegularRightPairState n I wall
local notation "Ki" => actualGreaterYOneRegularRightInteriorPairKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hEnd C hSide hCross hJoint hNullY hInd in
/-- The actual countable source has a deterministic-time conditional killed
kernel and the genuine local reflected SDE, retaining its original upper
Brownian drivers and both individual moving regulators. -/
theorem exists_countableSource_kernelBasis
    (hx : x ∈ interiorStrictChamber I n) (hStart : ∀ ω, (x,y ω) ∈ PairI) :
    ∃ S : ReflectedFixedTimeKernelBasis Q ℱA ℱY (fun i => A (.inl i)) a b
      (oneWallLowerContactGap (InterlacingWallIndices.greaterY n) false wall)
      (oneWallUpperContactGap (InterlacingWallIndices.greaterY n) false wall) x y Ki,
      (∀ᵐ ω ∂Q, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω → S.observation t ω ∈ Phys) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂Q, (t : WithTop ℝ≥0) < S.lifetime ω →
        (S.observation t ω).1 ∈ interiorStrictChamber I n := by
  let Z (k : ℕ) := (C.source k).toJoint.upper.pairObservation
  let τ (k : ℕ) := (C.source k).lowerRow.collisionTime
  have hi : Measurable[ℱA 0] C.localization.index :=
    C.localization.measurable_index.mono (hYJ 0) le_rfl
  have hNullA (N : Set Ξ) (hN : Q N=0) : MeasurableSet[ℱA 0] N := hYJ 0 N (hNullY N hN)
  have hStart' (k : ℕ) (ω : Ξ) : (x,C.localization.initial k ω) ∈ PairI := by
    obtain ⟨ω',he⟩ := C.localization.initial_in_range k ω
    rw [he]
    exact hStart ω'
  have hZ (k : ℕ) (t : ℝ≥0) : Measurable (Z k t) :=
    (((C.source k).toJoint.upper.pairObservation_adapted t).mono (ℱA.le t)).measurable
  have hτY : IsStoppingTime ℱY C.lowerRow.collisionTime :=
    reflectedFirstCollisionTime_isStoppingTime C.lowerRow.path C.lowerRow.adapted
      (Eventually.of_forall C.lowerRow.continuous) hNullY
  have hτ (k : ℕ) : IsStoppingTime ℱA (τ k) :=
    reflectedFirstCollisionTime_isStoppingTime ((C.source k).lowerRow.enlargeFiltration hYJ).path
      ((C.source k).lowerRow.enlargeFiltration hYJ).adapted
      (Eventually.of_forall (C.source k).lowerRow.continuous) hNullA
  have hObs : C.doobPairObservation = fun t ω => Z (C.localization.index ω) t ω := rfl
  have hLife : C.lowerRow.collisionTime = fun ω => τ (C.localization.index ω) ω := rfl
  have hFixed (t : ℝ≥0) : ∀ᵐ ω ∂Q, (t : WithTop ℝ≥0) < C.lowerRow.collisionTime ω →
      C.doobPairObservation t ω ∈ PairI := by
    have h := ae_all_iff.mpr fun k => absorbingRight_randomPairObservation_interior_at_deterministic
      R R' D D' A hA ℱA hAa hindA (C.source k).toJoint hSide hInd (hStart' k) t
    filter_upwards [h] with ω h ht
    exact h (C.localization.index ω) ht
  have hKill (z₀ : PairI) (s t : ℝ≥0) (hst : s < t) (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
      nnrealKilledCarrierMeasure (Q.restrict S) z₀ C.doobPairObservation C.lowerRow.collisionTime t =
        (nnrealKilledCarrierMeasure (Q.restrict S) z₀ C.doobPairObservation C.lowerRow.collisionTime s).bind (Ki (t-s)) := by
    rw [hObs,hLife]
    apply nnrealKilledCarrierMeasure_bind_initial_nat_select hi
      (interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n) R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
      z₀ hZ hτ hS
    intro k S' hS'
    exact absorbingRight_randomInteriorKilledLaw_eq_bind X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA (C.source k).toJoint hSide
      hCross hJoint hNullA hInd (hStart' k) z₀ hst S' hS'
  let basis : ReflectedFixedTimeKernelBasis Q ℱA ℱY (fun i => A (.inl i)) a b
      (oneWallLowerContactGap (InterlacingWallIndices.greaterY n) false wall)
      (oneWallUpperContactGap (InterlacingWallIndices.greaterY n) false wall) x y Ki := {
    observation := C.doobPairObservation
    lowerPush := C.lowerPush
    upperPush := C.upperPush
    lifetime := C.lowerRow.collisionTime
    lowerLifetime := C.lowerRow.collisionTime
    initial := C.doobPairObservation_initial
    adapted := C.doobPairObservation_adapted
    lower_adapted := C.lowerRow.adapted
    lowerPush_adapted := C.individual_pushes_adapted.1
    upperPush_adapted := C.individual_pushes_adapted.2
    lifetime_isStoppingTime := fun t => hYJ t _ (hτY t)
    lowerLifetime_isStoppingTime := hτY
    lifetime_eq_lower := Eventually.of_forall fun _ => rfl
    lifetime_pos := Eventually.of_forall fun ω => bot_le.trans_lt (C.clock_strict_before_collision 0 ω)
    continuous_live := C.doobPairObservation_continuous_live
    regulator_continuous_live := C.doobRegulators_continuous_live
    fixedTime_live := hFixed
    killed := hKill
    reflected := by
      intro Q' _ hBQ hBaQ hindQ hac T hLive
      exact C.exists_doobContactHorizon_of_absolutelyContinuous Q' hBQ hindQ hac T hLive }
  refine ⟨basis,?_,?_⟩
  · have h := ae_all_iff.mpr fun k => (C.source k).toJoint.upper.state_physical_and_interlaces_before_collision
    filter_upwards [h] with ω h t ht
    have hw := h (C.localization.index ω) t ht
    exact ⟨hw.2.1,hw.2.2,fun i => hw.1 (.inl i),fun i => hw.1 (.inr i)⟩
  · intro t
    rcases eq_zero_or_pos t with rfl | ht
    · exact Eventually.of_forall fun ω _ => by rw [show basis.observation 0 ω = (x,y ω) from C.doobPairObservation_initial ω]; exact hx
    have hRank := ae_all_iff.mpr fun k => (C.source k).toJoint.ae_live_rankedInterior R D R' D' hSide hInd ht
    filter_upwards [hRank,hFixed t] with ω hRank hFixed hAlive
    let z := C.doobPairObservation t ω
    have ho : z ∈ PairI := hFixed hAlive
    have hRank' : StrictMono (Sum.elim z.1 z.2 ∘ greaterYFlowRankEquiv n) :=
      (hRank (C.localization.index ω) hAlive).1
    have hMono : Monotone z.1 := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hij
      · exact le_rfl
      exact (ho.1 i).2.trans ((ho.2.1.monotone
        (show i.succ ≤ j.castSucc from hij)).trans (ho.1 j).1)
    have hInj : Function.Injective z.1 := by
      intro i j hij
      let r := greaterYFlowRankEquiv n
      have he : (Sum.elim z.1 z.2 ∘ r) (r.symm (.inl i)) =
          (Sum.elim z.1 z.2 ∘ r) (r.symm (.inl j)) := by
        simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using hij
      exact Sum.inl.inj (r.symm.injective (hRank'.injective he))
    exact ⟨hMono.strictMono_of_injective hInj,ho.2.2.1⟩

omit C in
include D hd q₀ huv hEnd hA hAa hindA hYBa hindY hYJ hSide hCross hJoint hNullY hInd in
/-- The actual arbitrary-random-start right-regular reference is constructed
from the original coefficients and noises; no chart bound or uniform gap
on the initial fibre is assumed. -/
theorem exists_greaterYOneRegularRight_countableKernelBasis
    (hWall : wall ∈ closure I) (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hx : x ∈ interiorStrictChamber I n) (hyM : StronglyMeasurable[ℱY 0] y)
    (hStart : ∀ ω, (x,y ω) ∈ PairI) :
    ∃ S : ReflectedFixedTimeKernelBasis Q ℱA ℱY (fun i => A (.inl i)) a b
      (oneWallLowerContactGap (InterlacingWallIndices.greaterY n) false wall)
      (oneWallUpperContactGap (InterlacingWallIndices.greaterY n) false wall) x y Ki,
      (∀ᵐ ω ∂Q, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω → S.observation t ω ∈ Phys) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂Q, (t : WithTop ℝ≥0) < S.lifetime ω →
        (S.observation t ω).1 ∈ interiorStrictChamber I n := by
  have hSigma := regularAbsorbing_oneWall_dual_oppositeSigma
    (isLower := false) R R' hd hc hk q₀ hEnd
  obtain ⟨C⟩ := exists_countableSourceConstruction A hA ℱA ℱY hAa hindA hYBa hindY hYJ a b d I wall x y
    R D R' D' hWall hSide hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) q₀.property hSigma
    Lb hb hyM (fun ω => (hStart ω).2.1) (fun ω i => mem_insert_of_mem wall ((hStart ω).2.2.2 i))
    (fun ω => (hStart ω).1) hNullY
  exact exists_countableSource_kernelBasis X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
    A hA ℱA ℱY hAa hindA hYBa hindY hYJ C hSide hCross hJoint hNullY hInd hx hStart

end InterlacingDiffusions.Stochastic.ScalarStartLaw
