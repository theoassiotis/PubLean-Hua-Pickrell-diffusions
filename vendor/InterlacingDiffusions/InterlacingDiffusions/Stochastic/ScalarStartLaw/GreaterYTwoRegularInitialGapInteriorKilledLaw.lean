module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInitialGapConditional
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorKilledLaw

/-! The selected-gap random reference has the actual interior kernel
at deterministic observations, with the unchanged physical clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw GreaterYRegularInitialGapStage

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ E)
  (hlu : l < u) (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (H : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hBa₀ hind₀)
  (hc : c ∈ Ioo l u) (hk : 0 < k)
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
  (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {primal dual : ℝ → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : EqualFiniteMixedRandomStage.LowerFamily P (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u y)
  (J : EqualRegularLeftStage.RandomStageGaps ℱ y) {ξ : Fin n → Ω → ℝ}
  (C : GreaterYRegularInitialGapStage.StageConstruction (b := primal) (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G J ξ)

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)
  (hPrimal : EqOn primal E.dualDrift (Icc l u))
  (hDual : EqOn dual E.drift (Icc l u))

open scoped BigOperators

local notation "I" => Ioo l u
local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak I I
local notation "Raw" => (Fin n → ℝ) × (Fin (n+1) → ℝ)
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Z" => C.pairObservation
local notation "τ" => reflectedFirstCollisionTime G.path
local notation "Q" => F.actualGreaterYTwoRegularInteriorPairKernel (n := n) hlu hNull₀ L hb R H hc hk
local notation "K" => F.actualGreaterYTwoRegularAmbientBlockKernel (n := n) hlu hNull₀ L hb R H hc hk
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "Live" => greaterYTwoRegularLiveState n l u
local notation "d" => F.reverseAbsorbedBlockDensity hlu hNull₀ L hb R H hc hk (greaterYRankStep n)
local notation "zmerge" => (fun z : Raw => Sum.elim z.1 z.2)

private theorem initialGapInteriorPair_measurableSet : MeasurableSet Pair :=
  interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
    isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed

include hlu hInd hPrimal hDual in
/-- Spatially interior observations are taken only at deterministic
times, leaving both physical reflecting endpoints available. -/
theorem initialGapPairObservation_interior_at_deterministic
    (hy : ∀ ω, StrictMono (y ω)) (h0 : ∀ ω, ((fun i => ξ i ω),y ω) ∈ Pair)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ Pair := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact Eventually.of_forall fun ω _ => (C.pairObservation_initial ω).symm ▸ h0 ω
  have hd : ContinuousOn dual (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun _ hz => hDual hz)
  have hp : ContinuousOn primal (Icc l u) :=
    (E.regular.dual.drift.mono (subset_univ _)).congr (fun _ hz => hPrimal hz)
  filter_upwards [C.ae_live_strictRank E hlu hp hd hInd ht,GreaterYRegularInitialGapStage.live_state_mem_twoRegular C hy]
    with ω ho hw hω
  have h := hw t hω
  exact ⟨h.1,h.2.1,
    (fun i => rankedInteriorTerminal_mem_coordinates _ (ho hω) (.inl i)),
    fun i => rankedInteriorTerminal_mem_coordinates _ (ho hω) (.inr i)⟩

include hNull hcross hjoint hInd hPrimal hDual in
/-- The actual random-start conditional killed law on the original
earlier events, as a transition on the interior observation carrier. -/
theorem initialGapInteriorPairKilledLaw_eq_bind
    (hy : ∀ ω, StrictMono (y ω)) (h0 : ∀ ω, ((fun i => ξ i ω),y ω) ∈ Pair)
    (z₀ : Pair) {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hRows : ∀ w ∈ Live, (∀ v ∈ O, 0 ≤ d (t-s : ℝ≥0) w v) ∧ K (t-s) w univ ≤ 1) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (Q (t-s)) := by
  let Eₐ := MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)
  have hm : Measurable zmerge := Eₐ.symm.measurable
  have hEmb : MeasurableEmbedding (zmerge ∘ (Subtype.val : Pair → Raw)) :=
    Eₐ.symm.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe initialGapInteriorPair_measurableSet)
  have hτ := reflectedFirstCollisionTime_isStoppingTime G.path G.path_adapted
    (C.lower_regular.mono fun _ h => h.1) hNull
  have hLives (v : ℝ≥0) := initialGapPairObservation_interior_at_deterministic (E := E)
    hlu B hB ℱ hBa hind G J C hInd hPrimal hDual hy h0 v
  apply nnrealKilledCarrierMeasure_bind_of_ambient (P.restrict A)
    initialGapInteriorPair_measurableSet z₀ Z τ zmerge hm hEmb s t (Q (t-s)) (K (t-s))
    (fun v => ((C.pairObservation_adapted v).mono (ℱ.le v)).measurable)
    (fun v => ℱ.le v _ (hτ.measurableSet_gt v))
    (fun v => ae_restrict_of_ae (hLives v))
  · intro z
    let i := greaterYTwoRegularInteriorPairInclusion (n := n) (l := l) (u := u)
    have hi := (measurableEmbedding_greaterYTwoRegularInteriorPairInclusion
      (n := n) (l := l) (u := u)).measurable
    let mergeC : twoRegularGreaterYBlockLiveSet l u n → Idx → ℝ := zmerge ∘ Subtype.val
    change Measure.map (mergeC ∘ i) (Q (t-s) z) = K (t-s) (mergeC (i z))
    rw [← Measure.map_map (hm.comp measurable_subtype_coe) hi,
      F.map_actualGreaterYTwoRegularInteriorPairKernel hlu hNull₀ L hb R H hc hk]
    exact F.map_merge_actualGreaterYTwoRegularPairSemigroup hlu hNull₀ L hb R H hc hk (t-s) (i z)
  · have h := F.reverseAbsorbed_initialGap_killedLawOn_eq_bind hlu hNull₀ L hb R H hc hk
      B hB ℱ hBa hind G J C hNull hcross hjoint hInd hPrimal hDual hy hst A hA hRows
    exact h

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
