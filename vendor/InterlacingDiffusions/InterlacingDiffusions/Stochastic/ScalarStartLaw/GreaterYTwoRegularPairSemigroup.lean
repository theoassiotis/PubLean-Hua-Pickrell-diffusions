module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularAmbientBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularKernelCoordinates

/-! The closed physical pair kernel is the same source transition as
the merged-coordinate kernel. Its time composition transports exactly. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

variable {n : ℕ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Live" => greaterYTwoRegularLiveState n l u
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "d" => F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk (greaterYRankStep n)

local notation "Pair" => twoRegularGreaterYBlockLiveSet l u n
local notation "merge" => fun z : Pair => Sum.elim z.val.1 z.val.2

private theorem greaterY_pair_merge_measurableEmbedding :
    MeasurableEmbedding merge := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)
  have hS : MeasurableSet Pair :=
    measurableSet_reverseAbsorbedBlockLiveCarrier (l := l) (u := u)
      {z | greaterYInterlaces z.1 z.2} (isClosed_greaterYInterlacing n)
  exact e.symm.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe hS)

private theorem greaterY_pair_merge_mem (w : Pair) : merge w ∈ Live := by
  refine ⟨w.property.1,w.property.2.1,?_⟩
  intro i
  cases i with
  | inl i => exact w.property.2.2.1 i
  | inr i => exact w.property.2.2.2 i

/-- Include the identity at time zero on the physical pair carrier. -/
def actualGreaterYTwoRegularPairSemigroup (t : ℝ≥0) : Kernel Pair Pair :=
  if ht : 0 < t then F.actualTwoRegularGreaterYBlockKernel hlu hNull L hb R G hc hk ⟨t,ht⟩ else Kernel.id

local notation "Q" => F.actualGreaterYTwoRegularPairSemigroup (n := n) hlu hNull L hb R G hc hk
local notation "K" => F.actualGreaterYTwoRegularAmbientBlockKernel (n := n) hlu hNull L hb R G hc hk

@[simp] theorem actualGreaterYTwoRegularPairSemigroup_zero : Q 0 = Kernel.id :=
  dite_eq_right (lt_irrefl _)

theorem actualGreaterYTwoRegularPairSemigroup_isSFinite (t : ℝ≥0) :
    IsSFiniteKernel (Q t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualGreaterYTwoRegularPairSemigroup_zero hlu hNull L hb R G hc hk]
    infer_instance
  rw [actualGreaterYTwoRegularPairSemigroup,dite_eq_left ht]
  exact F.actualTwoRegularGreaterYBlockKernel_isSFinite hlu hNull L hb R G hc hk ⟨t,ht⟩

/-- The pair and merged kernels agree at every time, including zero. -/
theorem map_merge_actualGreaterYTwoRegularPairSemigroup (t : ℝ≥0) (w : Pair) :
    Measure.map merge (Q t w) = K t (merge w) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualGreaterYTwoRegularPairSemigroup_zero hlu hNull L hb R G hc hk,
      F.actualGreaterYTwoRegularAmbientBlockKernel_zero hlu hNull L hb R G hc hk,
      Kernel.id_apply,Kernel.id_apply]
    exact Measure.map_dirac' greaterY_pair_merge_measurableEmbedding.measurable w
  rw [actualGreaterYTwoRegularPairSemigroup,dite_eq_left ht,
    F.map_sum_actualTwoRegularGreaterYBlockKernel hlu hNull L hb R G hc hk ⟨t,ht⟩ w,
    F.actualGreaterYTwoRegularAmbientBlockKernel_apply hlu hNull L hb R G hc hk ht
      (greaterY_pair_merge_mem w)]

theorem actualGreaterYTwoRegularPairSemigroup_mass_of_ambient
    (hMass : ∀ t w, K t w univ ≤ 1) (t : ℝ≥0) (w : Pair) :
    Q t w univ ≤ 1 := by
  have he : Measure.map merge (Q t w) univ = (Q t w) univ := by
    rw [Measure.map_apply greaterY_pair_merge_measurableEmbedding.measurable MeasurableSet.univ,preimage_univ]
  rw [← he,F.map_merge_actualGreaterYTwoRegularPairSemigroup hlu hNull L hb R G hc hk t w]
  exact hMass t (merge w)

theorem actualGreaterYTwoRegularPairSemigroup_isFinite_of_ambient
    (hMass : ∀ t w, K t w univ ≤ 1) (t : ℝ≥0) :
    IsFiniteKernel (Q t) :=
  ⟨⟨1,ENNReal.one_lt_top,F.actualGreaterYTwoRegularPairSemigroup_mass_of_ambient hlu hNull L hb R G hc hk hMass t⟩⟩

/-- Transfer the checked source Chapman–Kolmogorov identity through
the measurable embedding of the physical pair carrier. -/
theorem actualGreaterYTwoRegularPairSemigroup_add_of_ambient
    (hAdd : ∀ s t, K (s+t) = K t ∘ₖ K s) (s t : ℝ≥0) :
    Q (s+t) = Q t ∘ₖ Q s := by
  ext1 w
  let e : Pair → (Idx → ℝ) := merge
  have he : MeasurableEmbedding e := greaterY_pair_merge_measurableEmbedding
  have h (r : ℝ≥0) (z : Pair) : (Q r z).map e = K r (e z) :=
    F.map_merge_actualGreaterYTwoRegularPairSemigroup hlu hNull L hb R G hc hk r z
  apply he.map_injective
  rw [h (s+t) w,hAdd,Kernel.comp_apply,Kernel.comp_apply,
    Measure.map_bind (Q t).measurable.aemeasurable he.measurable.aemeasurable,← h s w,
    Measure.bind_map he.measurable.aemeasurable (K t).measurable.aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall fun z => (h t z).symm)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
