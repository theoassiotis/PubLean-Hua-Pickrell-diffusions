module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularAmbientBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularConditionalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSourceSetup

/-! The exact original regular absorbing source construction identifies
every legal row of the actual determinant and gives its subprobability
bound. The same scalar analytic family is fixed as the start varies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1100000

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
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

local notation "d" => S.scalar.reverseAbsorbedBlockDensity hlu hNull Ld S.reflectedLipschitz
  S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos (greaterYRankStep n)
local notation "K" => S.scalar.actualGreaterYTwoRegularAmbientBlockKernel (n := n)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) (Ioo l u)
local notation "Live" => greaterYTwoRegularLiveState n l u

include hNull hcross hjoint hInd in
/-- The constructed system on the original supplied drivers has the
literal determinant law before its physical lower collision. -/
theorem greaterYTwoRegular_source_killedLaw_eq_block {t : ℝ≥0} (ht : 0 < t) :
    (∀ z ∈ O, 0 ≤ d t (Sum.elim x y) z) ∧
      killedLawOn S.stages univ t = (volume.restrict O).withDensity
        (fun z => ENNReal.ofReal (d t (Sum.elim x y) z)) :=
  S.scalar.reverseAbsorbed_killedLaw_eq_sourceBlock hlu hNull Ld S.reflectedLipschitz
    S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
    B hB ℱ hBa hind S.lower S.stages hNull hcross hjoint hInd
    S.primal_drift_eq S.dual_drift_eq ht

include hNull hcross hjoint hInd in
/-- With the scalar family fixed, each admissible start has its own
constructed SDER on the same basis. Thus positivity and the mass bound
hold for every legal row of the actual Borel block. -/
theorem greaterYTwoRegular_source_block_rows
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    {t : ℝ≥0} (ht : 0 < t) (w : Idx → ℝ) (hw : w ∈ Live) :
    (∀ z ∈ O, 0 ≤ d t w z) ∧ K t w univ ≤ 1 := by
  let x' (i : Fin n) := w (.inl i)
  let y' (j : Fin (n+1)) := w (.inr j)
  obtain ⟨G,⟨C⟩⟩ := exists_greaterYRegularStageConstruction_of_fixed_extension
    (P := P) (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
    (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    (x := x') (y := y') S.extension R hlu Dₗ Dᵤ Lb hb hNull
    hw.2.1 (fun j => hw.2.2 (.inr j)) hw.1
  have he : Sum.elim x' y' = w := by
    funext i
    cases i <;> rfl
  have h := S.scalar.reverseAbsorbed_killedLaw_eq_sourceBlock hlu hNull Ld S.reflectedLipschitz
    S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
    B hB ℱ hBa hind G C hNull hcross hjoint hInd S.primal_drift_eq S.dual_drift_eq ht
  rw [he] at h
  refine ⟨h.1,?_⟩
  rw [S.scalar.actualGreaterYTwoRegularAmbientBlockKernel_apply hlu hNull Ld S.reflectedLipschitz
    S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos ht hw,← h.2]
  exact killedLawOn_apply_univ_le_one C univ t

include hNull hcross hjoint hInd in
/-- All original earlier-filtration events see the same literal killed
transition on the original-coefficient reflected SDER. -/
theorem greaterYTwoRegular_source_killedLawOn_eq_bind
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hy : StrictMono y) {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    killedLawOn S.stages A t = (killedLawOn S.stages A s).bind (K (t-s)) :=
  S.scalar.reverseAbsorbed_killedLawOn_eq_bind hlu hNull Ld S.reflectedLipschitz
    S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
    B hB ℱ hBa hind S.lower S.stages hNull hcross hjoint hInd
    S.primal_drift_eq S.dual_drift_eq hy hst A hA
    (greaterYTwoRegular_source_block_rows B hB ℱ hBa hind S hNull hcross hjoint hInd
      R Lb hb (tsub_pos_of_lt hst))

include hNull hcross hjoint hInd in
theorem greaterYTwoRegular_source_block_mass
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u)) (t : ℝ≥0) (w : Idx → ℝ) :
    K t w univ ≤ 1 := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [S.scalar.actualGreaterYTwoRegularAmbientBlockKernel_zero hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos,Kernel.id_apply]
    simp
  by_cases hw : w ∈ Live
  · exact (greaterYTwoRegular_source_block_rows B hB ℱ hBa hind S hNull hcross hjoint hInd
      R Lb hb ht w hw).2
  · rw [S.scalar.actualGreaterYTwoRegularAmbientBlockKernel_apply_of_notMem hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos ht hw]
    simp

include hNull hcross hjoint hInd in
/-- The literal killed Borel determinant composes in time. This uses the
constructed law for each admissible start and its conditional transition
before the actual lower collision. -/
theorem greaterYTwoRegular_source_ambientBlockKernel_add
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u)) (s t : ℝ≥0) :
    K (s+t) = K t ∘ₖ K s := by
  have hK0 : K 0 = Kernel.id :=
    S.scalar.actualGreaterYTwoRegularAmbientBlockKernel_zero hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
  rcases eq_zero_or_pos s with rfl | hs
  · rw [zero_add,hK0,Kernel.comp_id]
  rcases eq_zero_or_pos t with rfl | ht
  · rw [add_zero,hK0,Kernel.id_comp]
  ext1 w
  by_cases hw : w ∈ Live
  · let x' (i : Fin n) := w (.inl i)
    let y' (j : Fin (n+1)) := w (.inr j)
    obtain ⟨G,⟨C⟩⟩ := exists_greaterYRegularStageConstruction_of_fixed_extension
      (P := P) (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
      (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
      (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
      (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
      (x := x') (y := y') S.extension R hlu Dₗ Dᵤ Lb hb hNull
      hw.2.1 (fun j => hw.2.2 (.inr j)) hw.1
    have he : Sum.elim x' y' = w := by
      funext i
      cases i <;> rfl
    have hLaw (r : ℝ≥0) (hr : 0 < r) : killedLawOn C univ r = K r w := by
      have h := (S.scalar.reverseAbsorbed_killedLaw_eq_sourceBlock hlu hNull Ld S.reflectedLipschitz
        S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
        B hB ℱ hBa hind G C hNull hcross hjoint hInd S.primal_drift_eq S.dual_drift_eq hr).2
      rw [he] at h
      rw [S.scalar.actualGreaterYTwoRegularAmbientBlockKernel_apply hlu hNull Ld S.reflectedLipschitz
        S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos hr hw]
      exact h
    have hTime : s < s+t := lt_add_of_pos_right _ ht
    have hStep := S.scalar.reverseAbsorbed_killedLawOn_eq_bind hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
      B hB ℱ hBa hind G C hNull hcross hjoint hInd S.primal_drift_eq S.dual_drift_eq
      hw.2.1 hTime univ MeasurableSet.univ
      (greaterYTwoRegular_source_block_rows B hB ℱ hBa hind S hNull hcross hjoint hInd
        R Lb hb (tsub_pos_of_lt hTime))
    rw [hLaw _ (add_pos hs ht),hLaw _ hs,add_tsub_cancel_left] at hStep
    rw [Kernel.comp_apply]
    exact hStep
  · have hn (r : ℝ≥0) (hr : 0 < r) : K r w = 0 :=
      S.scalar.actualGreaterYTwoRegularAmbientBlockKernel_apply_of_notMem hlu hNull Ld S.reflectedLipschitz
        S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos hr hw
    rw [Kernel.comp_apply,hn (s+t) (add_pos hs ht),hn s hs,Measure.bind_zero_left]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
