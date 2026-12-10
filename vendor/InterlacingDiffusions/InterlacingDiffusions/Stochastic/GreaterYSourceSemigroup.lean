module

public import InterlacingDiffusions.Stochastic.GreaterYSourceKilledLaw

/-! Chapman–Kolmogorov for the opposite unequal reflected transition. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoLevelCompactStage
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
variable {n : ℕ}
  (B : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)

local notation "w" => InterlacingWallIndices.greaterY (n+1)
local notation "Q" => actualGreaterYFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk

include hB hBa hind in
set_option maxHeartbeats 1500000 in
theorem actualGreaterYFellerBlockKernel_add_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (s t : ℝ≥0) : Q (s+t) = Q t ∘ₖ Q s := by
  have hz : Q 0 = Kernel.id := by
    exact actualGreaterYFellerBlockKernel_zero F₀ G₀ R hNull hc hk
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs | hs
  · simp [← hs,hz]
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht | ht
  · simp [← ht,hz]
  ext1 z
  let x : Fin (n+1) → I := fun i => ⟨z.val.1 i,z.property.2.2.1 i⟩
  let y := z.val.2
  obtain ⟨E,⟨F⟩⟩ := exists_autonomous_dual_prefixes (YB := fun j => B (.inr j))
    (hYB := fun j => hB (.inr j)) (hYBa := fun j => hBa (.inr j)) (hindY := fun j => hind (.inr j))
    R hNullY z.property.2.2.2
  obtain ⟨hL,hU⟩ := InterlacingWallIndices.greaterY_weak_incidence_iff.mp z.property.1
  obtain ⟨D⟩ := exists_interiorStageConstruction F w x (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    R hNullY hc hk hv (Or.inl fun i => ⟨i.castSucc,rfl⟩) (Or.inl fun i => ⟨i.succ,rfl⟩) L K hb hρ hnoise z.property.2.1 hL hU
  let Z (u : ℝ≥0) (ω : Ω) :=
    (path F w x D.delta D.outer D.prefixes u ω,DualInterlacingClock.path F u ω)
  let τ := lifetime F w x D.delta D.outer D.inner D.prefixes
  have hRow (u : ℝ≥0) : nnrealKilledCarrierMeasure P z Z τ u = Q u z :=
    greaterY_killedLaw_eq_block_of_both_primalN F₀ G₀ R hNull hc hk B hB ℱ hBa hind F x D
      hv hLower hUpper hInd hcross hjoint z.property u
  have hst : s < s+t := lt_add_of_pos_right s ht
  have hTrans := greaterY_killedLaw_eq_bind_block_of_both_primalN F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind F x D hv hLower hUpper hInd hcross hjoint z.property
    hst univ MeasurableSet.univ
  rw [Measure.restrict_univ,add_tsub_cancel_left,hRow s,hRow (s+t)] at hTrans
  exact hTrans.trans (Kernel.comp_apply _ _ _).symm

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
