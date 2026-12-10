module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularConditionalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularPairSemigroup
public import InterlacingDiffusions.Kernel.FixedTimeKilledCarrierTransition
public import InterlacingDiffusions.Kernel.KilledDoobTransition

/-! Typed conditional killed laws of the actual regular greater-Y pair.
The measurable merge embedding preserves the original pair observation,
strict lower collision clock, and earlier filtration events. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a d l u y}
  {x : Fin n → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G x)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "J" => Icc l u
local notation "τ" => G.collisionTime

/-- The actual upper and autonomous lower paths read as a pair. -/
def pairObservation (t : ℝ≥0) (ω : Ω) : (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  (path G C.delta x C.prefixes t ω,G.path t ω)

theorem pairObservation_adapted : StronglyAdapted ℱ (pairObservation C) :=
  fun t => (path_adapted G C.delta x C.prefixes t).prodMk (G.adapted t)

theorem pairObservation_measurable (t : ℝ≥0) : Measurable (pairObservation C t) :=
  ((pairObservation_adapted C t).mono (ℱ.le t)).measurable

theorem pairObservation_initial (ω : Ω) : pairObservation C 0 ω = (x,y) := by
  rw [pairObservation,path_initial,G.initial]

theorem pairObservation_continuousAt_before_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => pairObservation C s ω) t := by
  filter_upwards [C.path_push_continuousAt_before_collision] with ω h t ht
  exact (h t ht).1.prodMk (G.continuous ω).continuousAt

/-- The physical closed pair carrier is retained at all surviving times. -/
theorem pairObservation_mem_live (hy : StrictMono y) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      pairObservation C t ω ∈ ScalarTwoRegularSiegmundFamily.twoRegularGreaterYBlockLiveSet l u n := by
  filter_upwards [ScalarTwoRegularSiegmundFamily.live_state_mem_twoRegular
    (Sum.elim XB YB)
    (fun i => match i with | .inl i => hXB i | .inr i => hYB i) ℱ
    (fun i => match i with | .inl i => hXBa i | .inr i => hYBa i)
    (fun i => match i with | .inl i => hindX i | .inr i => hindY i)
    G C hy] with ω h t ht
  have hw := h t ht
  exact ⟨hw.1,hw.2.1,(fun i => hw.2.2 (.inl i)),fun j => hw.2.2 (.inr j)⟩

/-- The total typed readout is measurable; its fallback is used only
outside the physical live carrier. -/
theorem pairObservation_carrierPath_measurable
    (z₀ : ScalarTwoRegularSiegmundFamily.twoRegularGreaterYBlockLiveSet l u n) (r : ℝ) :
    Measurable (liveCarrierPath z₀ (pairObservation C) r) :=
  liveCarrierPath_measurable
    (ScalarTwoRegularSiegmundFamily.measurableSet_reverseAbsorbedBlockLiveCarrier
      {z | greaterYInterlaces z.1 z.2} (isClosed_greaterYInterlacing n))
    z₀ (pairObservation C) (pairObservation_measurable C) r

/-- At every live observation the typed readout is the original pair. -/
theorem pairObservation_carrierPath_coe_of_live (hy : StrictMono y)
    (z₀ : ScalarTwoRegularSiegmundFamily.twoRegularGreaterYBlockLiveSet l u n) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      (liveCarrierPath z₀ (pairObservation C) t ω).val = pairObservation C t ω := by
  filter_upwards [pairObservation_mem_live C hy] with ω h t ht
  simpa only [Real.toNNReal_coe] using liveCarrierPath_coe_of_mem z₀ (pairObservation C) (t : ℝ) ω
    (by simpa only [Real.toNNReal_coe] using h t ht)

/-- The typed pair trajectory is continuous throughout its actual live
time interval, including visits to a physical reflecting endpoint. -/
theorem pairObservation_carrierPath_continuousOn (hy : StrictMono y)
    (z₀ : ScalarTwoRegularSiegmundFamily.twoRegularGreaterYBlockLiveSet l u n) :
    ∀ᵐ ω ∂P, ContinuousOn (fun r => liveCarrierPath z₀ (pairObservation C) r ω)
      {r | (r : WithTop ℝ) < nnrealClockToReal (τ ω)} :=
  continuousOn_liveCarrierPath_before_killing z₀ (pairObservation C) τ
    (pairObservation_continuousAt_before_collision C) (pairObservation_mem_live C hy)

include C in
/-- Positive initial survival is the actual physical lower collision convention. -/
theorem collisionTime_pos : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω :=
  Eventually.of_forall fun ω => bot_le.trans_lt (C.clock_strict_before_collision 0 ω)

theorem pairObservation_killedLaw_zero
    (h0 : (x,y) ∈ ScalarTwoRegularSiegmundFamily.twoRegularGreaterYBlockLiveSet l u n) :
    nnrealKilledCarrierMeasure P ⟨(x,y),h0⟩ (pairObservation C) τ 0 = Measure.dirac ⟨(x,y),h0⟩ :=
  nnrealKilledCarrierMeasure_zero_eq_dirac P ⟨(x,y),h0⟩ (pairObservation C) τ
    (Eventually.of_forall (pairObservation_initial C)) (collisionTime_pos C)

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw GreaterYRegularCompactStage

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
  {primal dual : ℝ → ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u y)
  {x : Fin n → ℝ}
  (C : StageConstruction (b := primal) (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G x)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Q₀" => F.reverseAbsorbedProductBlockTest hlu hNull₀ L hb R H hc hk
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "sRank" => greaterYRankStep n
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "Live" => greaterYTwoRegularLiveState n l u
local notation "K" => F.actualGreaterYTwoRegularAmbientBlockKernel (n := n) hlu hNull₀ L hb R H hc hk
local notation "d" => F.reverseAbsorbedBlockDensity hlu hNull₀ L hb R H hc hk sRank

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

local notation "Pair" => twoRegularGreaterYBlockLiveSet l u n
local notation "Z" => pairObservation C
local notation "τ" => G.collisionTime
local notation "merge" => fun z : Pair => Sum.elim z.val.1 z.val.2
local notation "Q" => F.actualGreaterYTwoRegularPairSemigroup (n := n) hlu hNull₀ L hb R H hc hk

private theorem regularPair_measurableSet : MeasurableSet Pair :=
  measurableSet_reverseAbsorbedBlockLiveCarrier
    {z | greaterYInterlaces z.1 z.2} (isClosed_greaterYInterlacing n)

private theorem regularPair_merge_measurableEmbedding : MeasurableEmbedding merge := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)
  exact e.symm.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe regularPair_measurableSet)

include hNull in
/-- Merge of the typed killed pair law is the actual ambient killed law,
including after restriction to any original event. -/
theorem map_merge_regularPairKilledLaw (hy : StrictMono y) (z₀ : Pair)
    (A : Set Ω) (t : ℝ≥0) :
    Measure.map merge (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t) = killedLawOn C A t := by
  have hLive := ae_restrict_of_ae (pairObservation_mem_live C hy) (s := A)
  have h := nnrealKilledCarrierMeasure_map_at_fixed_time (P.restrict A)
    regularPair_measurableSet z₀ Z τ
    (fun z : (Fin n → ℝ) × (Fin (n+1) → ℝ) => Sum.elim z.1 z.2)
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)).symm.measurable t
    (pairObservation_measurable C)
    (ℱ.le t _ (measurableSet_survives (G := G) hNull t))
    (hLive.mono fun _ h => h t)
  have hMerge (v : ℝ≥0) :
      (fun ω => Sum.elim (path G C.delta x C.prefixes v ω) (G.path v ω)) = state C v := rfl
  simpa only [killedLawOn,pairObservation,Function.comp_def,hMerge] using h

include hNull hcross hjoint hInd hPrimal hDual in
/-- Full typed conditional killed transition of the actual two-regular
pair on every original earlier-filtration event. -/
theorem regularPairKilledLaw_eq_bind (hy : StrictMono y) (z₀ : Pair)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hRows : ∀ w ∈ Live, (∀ v ∈ O, 0 ≤ d (t-s : ℝ≥0) w v) ∧ K (t-s) w univ ≤ 1) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (Q (t-s)) := by
  apply nnrealKilledCarrierMeasure_bind_of_ambient (P.restrict A)
    regularPair_measurableSet z₀ Z τ
    (fun z : (Fin n → ℝ) × (Fin (n+1) → ℝ) => Sum.elim z.1 z.2)
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)).symm.measurable
    regularPair_merge_measurableEmbedding s t (Q (t-s)) (K (t-s))
    (pairObservation_measurable C)
    (fun v => ℱ.le v _ (measurableSet_survives (G := G) hNull v))
    (fun v => ae_restrict_of_ae ((pairObservation_mem_live C hy).mono fun _ h => h v))
    (F.map_merge_actualGreaterYTwoRegularPairSemigroup hlu hNull₀ L hb R H hc hk (t-s))
  have h := F.reverseAbsorbed_killedLawOn_eq_bind hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind G C hNull hcross hjoint hInd hPrimal hDual hy hst A hA hRows
  have hMerge (v : ℝ≥0) :
      (fun ω => Sum.elim (path G C.delta x C.prefixes v ω) (G.path v ω)) = state C v := rfl
  simpa only [killedLawOn,pairObservation,Function.comp_def,hMerge] using h

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
