module

public import InterlacingDiffusions.Stochastic.GreaterYTwoRegularSuppliedComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularPairKilledLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSourceLaw
public import InterlacingDiffusions.Kernel.NNRealKilledCarrierIdentification

/-! The original two-regular SDER has the literal source transition
before its physical first lower collision. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
  (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {l u : ℝ} (hlu : l < u)
  (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Ld : ℝ≥0)

local notation "Pair" => ScalarTwoRegularSiegmundFamily.twoRegularGreaterYBlockLiveSet l u n
local notation "merge" => fun w : Pair => Sum.elim w.val.1 w.val.2
local notation "Interior" => rankedInteriorTerminal (greaterYFlowRankEquiv n) (Ioo l u)

variable (z : ScalarTwoRegularSiegmundFamily.twoRegularGreaterYBlockLiveSet l u n)
  (S : GreaterYTwoRegularSourceSetup (P := P)
    (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
    (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) hlu Dl Du Ld z.val.1 z.val.2)
  (V : SuppliedGreaterYTwoRegular P B hB ℱ hBa hind a b S.extension.dualDrift l u z.val.1 z.val.2)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hCross : ∀ i j : Fin n ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hJoint : ∀ i j : Fin n ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)

local notation "K" => S.scalar.actualGreaterYTwoRegularPairSemigroup (n := n) hlu hNull Ld
  S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "d" => S.scalar.reverseAbsorbedBlockDensity hlu hNull Ld S.reflectedLipschitz
  S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos (greaterYRankStep n)

include R hb hNull in
private theorem suppliedGreaterYTwoRegular_law_transfer (event : Set Ω) (t : ℝ≥0) :
    nnrealKilledCarrierMeasure (P.restrict event) z V.observation V.lifetime t =
      nnrealKilledCarrierMeasure (P.restrict event) z (pairObservation S.stages) S.lower.collisionTime t := by
  obtain ⟨hLife,hObs⟩ := suppliedGreaterYTwoRegular_agrees_with_construction V S.lower S.stages R hlu Dl Du
    Lb Ld hb S.reflectedLipschitz_closed hNull
  exact nnrealKilledCarrierMeasure_congr_live z hLife hObs event t
    (by simpa only [Real.toNNReal_coe] using (ℱ.le t _
      (measurableSet_survives (G := S.lower) hNull t)))

include R hb hNull hCross hJoint hInd in
/-- On every original earlier-filtration event the supplied pair has the
literal two-regular killed transition on the physical live carrier. -/
theorem greaterYTwoRegular_supplied_pairKilledLaw_eq_bind {s t : ℝ≥0} (hst : s ≤ t)
    (event : Set Ω) (hEvent : MeasurableSet[ℱ s] event) :
    nnrealKilledCarrierMeasure (P.restrict event) z V.observation V.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict event) z V.observation V.lifetime s).bind (K (t-s)) := by
  rcases hst.eq_or_lt with rfl | hst
  · have hz : K (s-s) = Kernel.id := by
      rw [tsub_self s,S.scalar.actualGreaterYTwoRegularPairSemigroup_zero]
    rw [hz,Measure.id_comp]
  rw [suppliedGreaterYTwoRegular_law_transfer B hB ℱ hBa hind hlu Dl Du Ld z S V R Lb hb hNull event t,
    suppliedGreaterYTwoRegular_law_transfer B hB ℱ hBa hind hlu Dl Du Ld z S V R Lb hb hNull event s]
  exact S.scalar.regularPairKilledLaw_eq_bind hlu hNull Ld S.reflectedLipschitz
    S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
    B hB ℱ hBa hind S.lower S.stages hNull hCross hJoint hInd S.primal_drift_eq S.dual_drift_eq
    z.property.2.1 z hst event hEvent
    (greaterYTwoRegular_source_block_rows B hB ℱ hBa hind S hNull hCross hJoint hInd
      R Lb hb (tsub_pos_of_lt hst))

include R hb hNull hCross hJoint hInd in
/-- The supplied fixed-start transition includes the original time-zero Dirac. -/
theorem greaterYTwoRegular_supplied_pairKilledLaw_eq_kernel (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z V.observation V.lifetime t = K t z := by
  have hzero : nnrealKilledCarrierMeasure P z V.observation V.lifetime 0 = Measure.dirac z := by
    have h := suppliedGreaterYTwoRegular_law_transfer B hB ℱ hBa hind hlu Dl Du Ld z S V R Lb hb hNull univ 0
    simp only [Measure.restrict_univ,NNReal.coe_zero] at h
    exact h.trans (pairObservation_killedLaw_zero S.stages z.property)
  rcases eq_zero_or_pos t with rfl | ht
  · rw [NNReal.coe_zero,hzero,S.scalar.actualGreaterYTwoRegularPairSemigroup_zero,Kernel.id_apply]
  have h := greaterYTwoRegular_supplied_pairKilledLaw_eq_bind B hB ℱ hBa hind hlu Dl Du Ld z S V R Lb hb
    hNull hCross hJoint hInd ht.le univ MeasurableSet.univ
  simp only [Measure.restrict_univ,NNReal.coe_zero,tsub_zero,hzero] at h
  rwa [Measure.dirac_bind (K t).measurable] at h

include R hb hNull hCross hJoint hInd in
/-- The supplied positive-time ambient law is the literal block determinant. -/
theorem greaterYTwoRegular_supplied_pairKilledLaw_eq_block {t : ℝ≥0} (ht : 0 < t) :
    Measure.map merge (nnrealKilledCarrierMeasure P z V.observation V.lifetime t) =
      (volume.restrict Interior).withDensity (fun w => ENNReal.ofReal (d t (merge z) w)) := by
  have hw : merge z ∈ greaterYTwoRegularLiveState n l u := by
    refine ⟨z.property.1,z.property.2.1,?_⟩
    intro i
    cases i with
    | inl i => exact z.property.2.2.1 i
    | inr i => exact z.property.2.2.2 i
  rw [greaterYTwoRegular_supplied_pairKilledLaw_eq_kernel B hB ℱ hBa hind hlu Dl Du Ld z S V R Lb hb
      hNull hCross hJoint hInd t,
    S.scalar.map_merge_actualGreaterYTwoRegularPairSemigroup hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos t z,
    S.scalar.actualGreaterYTwoRegularAmbientBlockKernel_apply hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos ht hw]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
