module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightInteriorKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightDoobHorizons
public import InterlacingDiffusions.Kernel.FixedTimeKilledCarrierTransition

/-! Exact interior killed readouts of the physical source construction. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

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
  (hA : ∀ i, IsBrownianReal (A i) Q) (ℱA : Filtration ℝ≥0 mΞ)
  (hAa : ∀ i, StronglyAdapted ℱA (A i))
  (hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q)
  {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (C : SourceConstruction A hA ℱA hAa hindA a b d I wall x y)
  (hSide : ∀ z ∈ I, z < wall)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => A i t ω-A i s ω) (fun ω => A j t ω-A j s ω) Q)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (A i t ω-A i s ω,A j t ω-A j s ω)) inferInstance) (ℱA s) Q)

variable (hNullA : ∀ N : Set Ξ, Q N=0 → MeasurableSet[ℱA 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => A (.inl i) t ω) (fun ω t => A (.inr j) t ω) Q)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Pair" => (Fin n → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {p : Pair | greaterYInterlaces p.1 p.2}
local notation "PairI" => interlacingLiveSet weak I I
local notation "iP" => greaterYOneRegularRightInteriorPairInclusion (n := n) (I := I) (wall := wall)
local notation "hP" => measurableEmbedding_greaterYOneRegularRightInteriorPairInclusion (n := n) (wall := wall) R.isOpen
local notation "pack" => greaterYOneRegularRightPackLive (n := n) (I := I) (wall := wall)
local notation "hPack" => measurableEmbedding_greaterYOneRegularRightPackLive (n := n) (wall := wall) R.isOpen.measurableSet
local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Qi" => actualGreaterYOneRegularRightInteriorPairKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Z" => C.upper.doobPairObservation
local notation "τ" => C.lowerRow.collisionTime
local notation "merge" => fun p : Pair => Sum.elim p.1 p.2
local notation "packI" => pack ∘ iP

include R R' D D' hSide hNullA hInd in
/-- Ambient sum coordinates of the interior readout recover the true killed
physical pair on each given event and deterministic observation. -/
theorem map_pack_absorbingRightInteriorKilledLaw
    (hStart : (x,y) ∈ PairI) (z₀ : PairI) (S : Set Ξ) (t : ℝ≥0) :
    Measure.map packI (nnrealKilledCarrierMeasure (Q.restrict S) z₀ Z τ t) = C.upper.killedLawOn S t := by
  have hI := C.doobPairObservation_interior_at_deterministic R D R' D' hSide hInd hStart t
  have hS : MeasurableSet PairI := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hτ := ℱA.le t _ (StageConstruction.measurableSet_survives (G := C.lowerRow) hNullA t)
  have hm : Measurable (merge : Pair → Idx → ℝ) := Measurable.of_eval fun i => by
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  have hZ (r : ℝ≥0) : Measurable (Z r) := ((C.upper.doobPairObservation_adapted r).mono (ℱA.le r)).measurable
  have h := nnrealKilledCarrierMeasure_map_at_fixed_time (Q.restrict S) hS z₀ Z τ
    merge hm t hZ hτ (ae_restrict_of_ae hI)
  exact h

include D hd q₀ huv hEnd hSide hNullA hCross hJoint hInd in
/-- Conditional source transition on the exact interior observation carrier.
The actual physical trajectories underneath can visit the reflecting wall. -/
theorem absorbingRightInteriorKilledLaw_eq_bind
    (hStart : (x,y) ∈ PairI) (z₀ : PairI) {s t : ℝ≥0} (hst : s < t)
    (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    nnrealKilledCarrierMeasure (Q.restrict S) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (Q.restrict S) z₀ Z τ s).bind (Qi (t-s)) := by
  have hmap (v : ℝ≥0) := map_pack_absorbingRightInteriorKilledLaw R R' D D'
    A hA ℱA hAa hindA C hSide hNullA hInd hStart z₀ S v
  have hLaw := absorbingRight_source_killedLawOn_eq_bind X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd C hst S hS
  have he := (hPack).comp hP
  apply he.map_injective
  rw [hmap t,hLaw,Measure.map_bind (Qi (t-s)).measurable.aemeasurable he.measurable.aemeasurable,
    ← hmap s,Measure.bind_map he.measurable.aemeasurable (K (t-s)).measurable.aemeasurable]
  apply Measure.bind_congr_right
  exact Eventually.of_forall fun z => by
    change K (t-s) (pack (iP z)) = Measure.map (pack ∘ iP) (Qi (t-s) z)
    rw [← Measure.map_map (hPack).measurable (hP).measurable,
      map_actualGreaterYOneRegularRightInteriorPairKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
        q₀ u v huv hEnd,
      map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
        q₀ u v huv hEnd]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
