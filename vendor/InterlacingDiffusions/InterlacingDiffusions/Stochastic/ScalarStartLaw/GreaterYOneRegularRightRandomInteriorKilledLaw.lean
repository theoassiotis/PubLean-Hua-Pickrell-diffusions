module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightRandomSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightInteriorKernel
public import InterlacingDiffusions.Kernel.FixedTimeKilledCarrierTransition

/-! Exact interior fixed-time readouts of the actual compact random-start
physical source, including its original earlier-event conditional laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
section Observation
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Ω → Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall y}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ} {a b : ℝ → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : RandomStageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB)
    (hXBa := hXBa) (hindX := hindX) G E x)

/-- The unchanged actual upper and autonomous lower paths in pair order. -/
def RandomStageConstruction.pairObservation (t : ℝ≥0) (ω : Ω) :
    (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  (randomPath G E C.gaps x C.prefixes t ω,G.path t ω)

theorem RandomStageConstruction.pairObservation_adapted : StronglyAdapted ℱ C.pairObservation :=
  fun t => (randomPath_adapted G E C.gaps x C.prefixes t).prodMk (G.adapted t)

theorem RandomStageConstruction.pairObservation_initial (ω : Ω) : C.pairObservation 0 ω = (x,y ω) :=
  Prod.ext (randomPath_initial G E C.gaps x C.prefixes ω) (G.initial ω)

theorem RandomStageConstruction.pairObservation_continuous_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.collisionTime ω →
      ContinuousAt (fun s => C.pairObservation s ω) t := by
  filter_upwards [C.continuousAt_before_collision] with ω hc t ht
  exact (hc t ht).1.prodMk (G.continuous ω).continuousAt

end Observation


end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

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
  {x : Fin n → ℝ} {y : Ξ → Fin (n+1) → ℝ}
  (C : RandomSourceConstruction A hA ℱA hAa hindA a b d I wall x y)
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
local notation "Z" => C.upper.pairObservation
local notation "τ" => C.lowerRow.collisionTime
local notation "merge" => fun p : Pair => Sum.elim p.1 p.2
local notation "packI" => pack ∘ iP


include R R' D D' hSide hInd in
/-- The compact random-start source has interior observations at each
fixed time, while its actual trajectories retain physical wall contact. -/
theorem absorbingRight_randomPairObservation_interior_at_deterministic
    (hStart : ∀ ω, (x,y ω) ∈ PairI) (t : ℝ≥0) :
    ∀ᵐ ω ∂Q, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ PairI := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact Eventually.of_forall fun ω _ => (C.upper.pairObservation_initial ω) ▸ hStart ω
  filter_upwards [C.ae_live_rankedInterior R D R' D' hSide hInd ht] with ω hs hLive
  have hz := hs hLive
  have hPhys := rankedInteriorTerminal_subset_greaterYOneRegularRightLiveState (wall := wall) hz
  exact ⟨hPhys.1,hPhys.2.1,
    fun i => rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hz (.inl i),
    fun i => rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hz (.inr i)⟩

include R R' D D' hSide hNullA hInd in
/-- Ambient merging of the interior readout recovers the literal actual
collision-killed observation on every event and deterministic time. -/
theorem map_pack_absorbingRightRandomInteriorKilledLaw
    (hStart : ∀ ω, (x,y ω) ∈ PairI) (z₀ : PairI) (S : Set Ξ) (t : ℝ≥0) :
    Measure.map packI (nnrealKilledCarrierMeasure (Q.restrict S) z₀ Z τ t) = C.upper.killedLawOn S t := by
  have hI := absorbingRight_randomPairObservation_interior_at_deterministic R R' D D'
    A hA ℱA hAa hindA C hSide hInd hStart t
  have hS : MeasurableSet PairI := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hτ := ℱA.le t _ (RandomStageConstruction.measurableSet_survives (G := C.lowerRow) hNullA t)
  have hm : Measurable (merge : Pair → Idx → ℝ) := Measurable.of_eval fun i => by
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  have hZ (r : ℝ≥0) : Measurable (Z r) := ((C.upper.pairObservation_adapted r).mono (ℱA.le r)).measurable
  exact nnrealKilledCarrierMeasure_map_at_fixed_time (Q.restrict S) hS z₀ Z τ merge hm t hZ hτ
    (ae_restrict_of_ae hI)

include D hd q₀ huv hEnd hSide hNullA hCross hJoint hInd in
/-- Actual compact random-start conditional transition on the original
interior eigenfunction carrier. No boundary eigenfunction extension is used. -/
theorem absorbingRight_randomInteriorKilledLaw_eq_bind
    (hStart : ∀ ω, (x,y ω) ∈ PairI) (z₀ : PairI) {s t : ℝ≥0} (hst : s < t)
    (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    nnrealKilledCarrierMeasure (Q.restrict S) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (Q.restrict S) z₀ Z τ s).bind (Qi (t-s)) := by
  have hPair : MeasurableSet PairI := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hm : Measurable (merge : Pair → Idx → ℝ) := Measurable.of_eval fun i => by
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  apply nnrealKilledCarrierMeasure_bind_of_ambient (Q.restrict S) hPair z₀ Z τ merge hm
    ((hPack).comp hP) s t (Qi (t-s)) (K (t-s))
    (fun r => ((C.upper.pairObservation_adapted r).mono (ℱA.le r)).measurable)
    (fun r => ℱA.le r _ (RandomStageConstruction.measurableSet_survives (G := C.lowerRow) hNullA r))
    (fun r => ae_restrict_of_ae (absorbingRight_randomPairObservation_interior_at_deterministic R R' D D'
      A hA ℱA hAa hindA C hSide hInd hStart r))
  · intro z
    change Measure.map (pack ∘ iP) (Qi (t-s) z) = K (t-s) (pack (iP z))
    rw [← Measure.map_map (hPack).measurable (hP).measurable,
      map_actualGreaterYOneRegularRightInteriorPairKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
        q₀ u v huv hEnd,
      map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
        q₀ u v huv hEnd]
  · exact absorbingRight_random_source_killedLawOn_eq_bind X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA C hSide hCross hJoint hNullA hInd hst S hS

end InterlacingDiffusions.Stochastic.ScalarStartLaw
