module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularKernelProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularWeightedKernel

/-! The exact source construction supplies the positivity used in the
signed fibre identities. This discharges the hypotheses of the physical
semigroup, projection, and weighted intertwining simultaneously. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ}
local notation "Idx" => Fin (m+1) ⊕ Fin (m+2)

variable (B : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {l u : ℝ} {hlu : l < u}
  {Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l}
  {Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u}
  {Ld : ℝ≥0} {x : Fin (m+1) → ℝ} {y : Fin (m+2) → ℝ}
  (S : GreaterYTwoRegularSourceSetup (P := P)
    (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
    (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) hlu Dₗ Dᵤ Ld x y)

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)

local notation "J" => Icc l u
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv (m+1)) (Ioo l u)
local notation "weak" => {z : (Fin (m+1) → ℝ) × (Fin (m+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => twoRegularGreaterYBlockLiveSet l u (m+1)
local notation "d" => S.scalar.reverseAbsorbedBlockDensity hlu hNull Ld S.reflectedLipschitz
  S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos (greaterYRankStep (m+1))
local notation "Q" => S.scalar.actualGreaterYTwoRegularPairSemigroup (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "Kᵞ" => S.scalar.actualTwoRegularUpperKernel (m := m+2) hlu hNull Ld
  S.reflectedLipschitz S.reflectedRegular
local notation "Kˣ" => actualFellerKMKernel (n := m+1) S.lifetime
  (dualInteriorRegular (E := S.swapped)) hNull S.anchor_mem S.normalization_pos
local notation "Π" => liveYProjectionKernel weak J J
local notation "Λ" => actualReverseAbsorbedWeightedFibre (n := m+1) S.swapped

include hNull hcross hjoint hInd in
theorem greaterYTwoRegular_source_pair_block_nonneg
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (t : ℝ≥0) (ht : 0 < t) (w : Pair) (z : Idx → ℝ) (hz : z ∈ O) :
    0 ≤ d t (Sum.elim w.val.1 w.val.2) z := by
  have hw : Sum.elim w.val.1 w.val.2 ∈ greaterYTwoRegularLiveState (m+1) l u := by
    refine ⟨w.property.1,w.property.2.1,?_⟩
    intro i
    cases i with
    | inl i => exact w.property.2.2.1 i
    | inr i => exact w.property.2.2.2 i
  exact (greaterYTwoRegular_source_block_rows B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb
    ht (Sum.elim w.val.1 w.val.2) hw).1 z hz

include hNull hcross hjoint hInd in
/-- The physical joint and lower kernels and the literal speed-weighted
link satisfy the source identities at all times. -/
theorem greaterYTwoRegular_source_physicalKernelAlgebra
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u)) :
    (∀ s t, Q (s+t) = Q t ∘ₖ Q s) ∧
    (∀ t, Π ∘ₖ Q t = Kᵞ t ∘ₖ Π) ∧
    (∀ t, Λ ∘ₖ Kˣ t = Q t ∘ₖ Λ) := by
  have hN := greaterYTwoRegular_source_pair_block_nonneg B hB ℱ hBa hind S hNull
    hcross hjoint hInd R Lb hb
  refine ⟨S.scalar.actualGreaterYTwoRegularPairSemigroup_add_of_ambient hlu hNull Ld
    S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
    (greaterYTwoRegular_source_ambientBlockKernel_add B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb),
    S.scalar.actualGreaterYTwoRegularPairSemigroup_project_y hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos hN,?_⟩
  intro t
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualFellerKMKernel_zero,S.scalar.actualGreaterYTwoRegularPairSemigroup_zero hlu hNull Ld
      S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos,
      Kernel.comp_id,Kernel.id_comp]
  rw [actualGreaterYTwoRegularPairSemigroup,dite_eq_left ht]
  exact S.scalar.actualReverseAbsorbedWeightedKernel_intertwining_of_nonneg hlu hNull Ld
    S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem (n := m) S.normalization_pos ⟨t,ht⟩
    (fun w z hz => hN t ht w (Sum.elim z.1 z.2) hz)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
