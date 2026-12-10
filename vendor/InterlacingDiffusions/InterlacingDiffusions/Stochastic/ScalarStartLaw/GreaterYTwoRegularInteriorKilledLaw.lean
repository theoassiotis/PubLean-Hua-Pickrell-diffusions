module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularPairKilledLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorKernel

/-! Typed killed laws on the paper's spatially interior observation
carrier. The physical paths retain both closed reflecting walls;
interior membership is asserted at deterministic observation times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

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

local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "PairI" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "iP" => greaterYTwoRegularInteriorPairInclusion (l := l) (u := u) (n := n)
local notation "hP" => measurableEmbedding_greaterYTwoRegularInteriorPairInclusion (l := l) (u := u) (n := n)
local notation "Qi" => F.actualGreaterYTwoRegularInteriorPairKernel (n := n) hlu hNull₀ L hb R H hc hk

private theorem regularInteriorPair_measurableSet : MeasurableSet PairI :=
  interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
    isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed

private theorem regularClosedPair_measurableSet : MeasurableSet Pair :=
  measurableSet_reverseAbsorbedBlockLiveCarrier weak (isClosed_greaterYInterlacing n)

include hlu hInd hPrimal hDual in
/-- The actual surviving pair is interior at every prescribed deterministic
observation time, including time zero under the original interior start. -/
theorem regularPairObservation_interior_at_deterministic
    (hy : StrictMono y) (h0 : (x,y) ∈ PairI) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ PairI := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact Eventually.of_forall fun ω _ => by rw [pairObservation_initial]; exact h0
  have hd : ContinuousOn dual (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun _ hz => hDual hz)
  have hp : ContinuousOn primal (Icc l u) :=
    (E.regular.dual.drift.mono (subset_univ _)).congr (fun _ hz => hPrimal hz)
  filter_upwards [state_mem_rankedInterior C E hlu hd hp hInd ht,pairObservation_mem_live C hy]
    with ω hInterior hPhysical hLive
  have hI := rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) (hInterior hLive)
  have hPhysicalAt := hPhysical t hLive
  exact ⟨hPhysicalAt.1,hPhysicalAt.2.1,(fun i => hI (.inl i)),fun j => hI (.inr j)⟩

/-- The total typed interior observation is measurable. It need not be
an interior-valued continuous version of the physical reflected path. -/
theorem regularInteriorPairCarrierPath_measurable (z₀ : PairI) (r : ℝ) :
    Measurable (liveCarrierPath z₀ Z r) :=
  liveCarrierPath_measurable regularInteriorPair_measurableSet z₀ Z (pairObservation_measurable C) r

include hlu hNull hInd hPrimal hDual in
/-- Exact inclusion map of the actual typed interior killed law into the
closed physical carrier, at every deterministic time and original event. -/
theorem map_inclusion_regularInteriorPairKilledLaw
    (hy : StrictMono y) (h0 : (x,y) ∈ PairI) (z₀ : PairI) (A : Set Ω) (t : ℝ≥0) :
    Measure.map iP (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t) =
      nnrealKilledCarrierMeasure (P.restrict A) (iP z₀) Z τ t := by
  have hI := regularPairObservation_interior_at_deterministic hlu B hB ℱ hBa hind G C
    hInd hPrimal hDual hy h0 t
  have hTime (v : ℝ≥0) : MeasurableSet {ω | (v : WithTop ℝ≥0) < τ ω} :=
    ℱ.le v _ (measurableSet_survives (G := G) hNull v)
  have hImap := nnrealKilledCarrierMeasure_map_at_fixed_time (P.restrict A)
    regularInteriorPair_measurableSet z₀ Z τ
    (id : ((Fin n → ℝ) × (Fin (n+1) → ℝ)) → _) measurable_id t
    (pairObservation_measurable C) (hTime t) (ae_restrict_of_ae hI)
  have hCmap := nnrealKilledCarrierMeasure_map_subtypeVal regularClosedPair_measurableSet
    (iP z₀) Z τ (pairObservation_measurable C) hTime
    (ae_restrict_of_ae (pairObservation_mem_live C hy) (s := A)) (t : ℝ)
  simp only [Real.toNNReal_coe] at hCmap
  simp only [Function.comp_def,id_eq] at hImap
  apply (MeasurableEmbedding.subtype_coe regularClosedPair_measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe (hP).measurable]
  simpa only [Function.comp_def,id_eq,Real.toNNReal_coe,greaterYTwoRegularInteriorPairInclusion] using
    hImap.trans hCmap.symm

include hNull hcross hjoint hInd hPrimal hDual in
/-- The actual conditional killed law on the strict spatial observation
carrier has the restricted untransformed source transition. No endpoint
values of an eigenfunction enter this identification. -/
theorem regularInteriorPairKilledLaw_eq_bind
    (hy : StrictMono y) (h0 : (x,y) ∈ PairI) (z₀ : PairI)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hRows : ∀ w ∈ Live, (∀ v ∈ O, 0 ≤ d (t-s : ℝ≥0) w v) ∧ K (t-s) w univ ≤ 1) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (Qi (t-s)) := by
  have hMap (v : ℝ≥0) := map_inclusion_regularInteriorPairKilledLaw hlu B hB ℱ hBa hind G C
    hNull hInd hPrimal hDual hy h0 z₀ A v
  have hClosed := F.regularPairKilledLaw_eq_bind hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind G C hNull hcross hjoint hInd hPrimal hDual hy (iP z₀) hst A hA hRows
  apply (hP).map_injective
  rw [hMap t,hClosed,Measure.map_bind (Qi (t-s)).measurable.aemeasurable (hP).measurable.aemeasurable,
    ← hMap s,Measure.bind_map (hP).measurable.aemeasurable (Q (t-s)).measurable.aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall fun z =>
    (F.map_actualGreaterYTwoRegularInteriorPairKernel hlu hNull₀ L hb R H hc hk (t-s) z).symm)

/-- The initial typed interior law is the literal deterministic pair. -/
theorem regularInteriorPairKilledLaw_zero (h0 : (x,y) ∈ PairI) :
    nnrealKilledCarrierMeasure P ⟨(x,y),h0⟩ Z τ 0 = Measure.dirac ⟨(x,y),h0⟩ :=
  nnrealKilledCarrierMeasure_zero_eq_dirac P ⟨(x,y),h0⟩ Z τ
    (Eventually.of_forall (pairObservation_initial C)) (collisionTime_pos C)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
