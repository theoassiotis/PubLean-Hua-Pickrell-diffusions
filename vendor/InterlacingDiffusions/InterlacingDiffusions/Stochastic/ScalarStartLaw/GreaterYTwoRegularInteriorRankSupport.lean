module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorDoobSemigroup

/-! Strict terminal ranks of the actual greater-Y kernels at every
positive deterministic observation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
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

local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "PairI" => interlacingLiveSet weak I I
local notation "Lower" => interiorStrictChamber J (n+1)
local notation "LowerI" => interiorStrictChamber I (n+1)
local notation "Q" => F.actualGreaterYTwoRegularPairSemigroup (n := n) hlu hNull L hb R G hc hk
local notation "KY" => F.actualTwoRegularUpperKernel (m := n+1) hlu hNull L hb R

local notation "iP" => greaterYTwoRegularInteriorPairInclusion (n := n) (l := l) (u := u)
local notation "hP" => measurableEmbedding_greaterYTwoRegularInteriorPairInclusion (n := n) (l := l) (u := u)
local notation "Qi" => F.actualGreaterYTwoRegularInteriorPairKernel (n := n) hlu hNull L hb R G hc hk
local notation "K" => F.actualGreaterYTwoRegularAmbientBlockKernel (n := n) hlu hNull L hb R G hc hk

/-- The physical kernel is concentrated on strictly ranked terminal
observations, even when the initial state lies on a weak face. -/
theorem actualGreaterYTwoRegularInteriorPairKernel_ae_strictRank {t : ℝ≥0} (ht : 0 < t) (x : PairI) :
    ∀ᵐ z ∂Qi t x, Sum.elim z.val.1 z.val.2 ∈ O := by
  have hO : MeasurableSet O := (isOpen_rankedInteriorTerminal _ isOpen_Ioo).measurableSet
  have hmerge : Measurable (merge : Pair → Idx → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)).symm.measurable.comp measurable_subtype_coe
  have hx : merge (iP x) ∈ Live := by
    refine ⟨(iP x).property.1,(iP x).property.2.1,?_⟩
    intro i
    cases i with
    | inl i => exact (iP x).property.2.2.1 i
    | inr i => exact (iP x).property.2.2.2 i
  have hM : Measure.map (merge ∘ iP) (Qi t x) = K t (merge (iP x)) := by
    rw [← Measure.map_map hmerge (hP).measurable,
      F.map_actualGreaterYTwoRegularInteriorPairKernel hlu hNull L hb R G hc hk,
      F.map_merge_actualGreaterYTwoRegularPairSemigroup hlu hNull L hb R G hc hk]
  apply (ae_map_iff (hmerge.comp (hP).measurable).aemeasurable hO).mp
  rw [hM,F.actualGreaterYTwoRegularAmbientBlockKernel_apply hlu hNull L hb R G hc hk ht
    hx]
  exact (ae_restrict_mem hO).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- The strict upper row is a genuine positive-time observation
of the joint Doob transform. -/
theorem actualGreaterYTwoRegularInteriorJointDoob_ae_upperStrict
    {t : ℝ≥0} (ht : 0 < t) (rate : ℝ) (h : LowerI → ℝ≥0∞) (hh : Measurable h)
    (x : PairI) :
    ∀ᵐ z ∂F.actualGreaterYTwoRegularInteriorJointDoob hlu hNull L hb R G hc hk rate h t x,
      z.val.1 ∈ interiorStrictChamber I n := by
  let _ := F.actualGreaterYTwoRegularInteriorPairKernel_isSFinite (n := n) hlu hNull L hb R G hc hk t
  have hA : (F.actualGreaterYTwoRegularInteriorJointDoob hlu hNull L hb R G hc hk rate h t x) ≪ Qi t x := by
    unfold actualGreaterYTwoRegularInteriorJointDoob hTransform
    let hJ := hh.comp (measurable_liveYProjection : Measurable (liveYProjection : PairI → LowerI))
    rw [weightedKernel,Kernel.withDensity_apply _ (measurable_weight hJ hJ _)]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hA.ae_le (F.actualGreaterYTwoRegularInteriorPairKernel_ae_strictRank
    hlu hNull L hb R G hc hk ht x)] with z hz
  have hMono : Monotone z.val.1 := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    exact (z.property.1 i).2.trans ((monotone_greaterYInterlaces_Y z.property.1
      (show i.succ ≤ j.castSucc from by exact hij)).trans (z.property.1 j).1)
  have hInj : Function.Injective z.val.1 := by
    intro i j hij
    have he : (Sum.elim z.val.1 z.val.2 ∘ greaterYFlowRankEquiv n) ((greaterYFlowRankEquiv n).symm (.inl i)) =
        (Sum.elim z.val.1 z.val.2 ∘ greaterYFlowRankEquiv n) ((greaterYFlowRankEquiv n).symm (.inl j)) := by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using hij
    exact Sum.inl.inj ((greaterYFlowRankEquiv n).symm.injective (hz.1.injective he))
  exact ⟨hMono.strictMono_of_injective hInj,z.property.2.2.1⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
