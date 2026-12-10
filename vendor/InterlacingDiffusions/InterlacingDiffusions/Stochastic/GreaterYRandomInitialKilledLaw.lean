module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedObservation
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedConstruction
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedKillingFaces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYConditionalTransition

/-! The actual random-initial killed transitions under the interior
endpoint cases of BC. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false

section GreaterY
variable {n : ℕ}
  (B : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Ω → Fin (n+2) → ℝ} {cY : ℝ} {E : ScalarInteriorExhaustion I cY}
  (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
    (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (x : Fin (n+1) → I)
  (D : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G
    (InterlacingWallIndices.greaterY (n+1)) x)

local notation "w" => InterlacingWallIndices.greaterY (n+1)
local notation "F" => RandomInitialDualClock.prefixes G
local notation "Z" => observation B hB ℱ hBa hind G w x D.outer D.prefixes
local notation "τ" => lifetime F w x D.outer D.inner D.prefixes
local notation "live" => interlacingLiveSet {z | greaterYInterlaces z.1 z.2} I I

set_option maxHeartbeats 2000000 in
/-- Conditional killed transition of the opposite unequal general-coefficient
reflected system, with the original random lower start and any earlier
event of its full filtration. -/
theorem greaterY_random_killedLaw_eq_bind_block_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (hy : ∀ ω, StrictMono (y ω))
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (z₀ : live)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind
        (actualGreaterYFellerBlockKernel F₀ G₀ R hNull hc hk (t-s)) := by
  let r := greaterYFlowRankEquiv (n+1)
  have hX := D.patch.mono fun ω h j u hu i => (h j u hu i).1
  have hLive := observation_mem_live B hB ℱ hBa hind G w x D.outer D.inner D.prefixes
    hX hy D.x_inside D.y_inside {z | greaterYInterlaces z.1 z.2}
    (fun _ _ hl hu => InterlacingWallIndices.greaterY_weak_incidence_iff.mpr ⟨hl,hu⟩)
  have hStrict := ae_strict_sourceRank_before_lifetime B hB ℱ hBa hind G w x D.outer D.inner
    D.prefixes hX hy D.padded D.y_inside R hInd (bot_le.trans_lt hst) r
    (fun u v hl hu => strictMono_greaterYFlowRankEquiv u v
      (fun i => ⟨hl i i.castSucc rfl,hu i i.succ rfl⟩))
  have hFace (T : ℝ≥0) := capped_cutoff_death_faces G w x D.outer D.inner D.prefixes
    R hc hk hv (Or.inr hLower) (Or.inr hUpper) hy D.clock_mono D.lifetime_eq T
  exact nnrealKilledCarrierMeasure_eq_bind_actualGreaterYFellerBlock_of_conditional_mean
    F₀ G₀ R hNull hc hk z₀ Z τ
    (measurableSet_lt_lifetime B hB ℱ hBa hind G w x D.outer D.inner D.prefixes)
    (observation_measurable B hB ℱ hBa hind G w x D.outer D.prefixes)
    hLive hst A hStrict
    (rankedCompactConditionalMean_of_both_primalN B hB ℱ hBa hind G w x D.outer D.inner D.prefixes
      hX hy D.x_inside D.padded D.y_inside F₀ G₀ R hNull hc hk hv D.clock_mono
      (fun T => hFace T) hLower hUpper hcross hjoint r hst.le A hA)
    hv hLower hUpper

end GreaterY

end InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
