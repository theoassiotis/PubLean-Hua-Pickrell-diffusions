module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightAmbientSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairKernel

/-! Elapsed-time measurability and Chapman–Kolmogorov on the typed
physical absorbing-right greater-Y pair carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 900000

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Pair" => greaterYOneRegularRightPairState n I wall
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "pack" => greaterYOneRegularRightPackLive (n := n) (I := I) (wall := wall)
local notation "emb" => measurableEmbedding_greaterYOneRegularRightPackLive (n := n) (wall := wall) R.isOpen.measurableSet
local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v
local notation "Q" => actualGreaterYOneRegularRightPairKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v

/-- The typed physical pair kernel jointly measures start and elapsed
time, including the identity row at time zero. -/
def actualGreaterYOneRegularRightPairAllTimeKernel : Kernel (Pair × ℝ≥0) Pair :=
  ((actualGreaterYOneRegularRightAmbientAllTimeKernel (n := n) X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd).comap (fun p : Pair × ℝ≥0 => (pack p.1,p.2))
      (((emb).measurable.comp measurable_fst).prodMk measurable_snd)).comapRight emb

@[simp] theorem actualGreaterYOneRegularRightPairAllTimeKernel_apply (w : Pair) (t : ℝ≥0) :
    actualGreaterYOneRegularRightPairAllTimeKernel (n := n) X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd (w,t) = Q t w := by
  rw [actualGreaterYOneRegularRightPairAllTimeKernel,actualGreaterYOneRegularRightPairKernel,
    Kernel.comapRight_apply,Kernel.comapRight_apply,Kernel.comap_apply,Kernel.comap_apply,
    actualGreaterYOneRegularRightAmbientAllTimeKernel_apply]

include D hd q₀ huv hEnd in
/-- The same composition law passes through the typed pack embedding. -/
theorem actualGreaterYOneRegularRightPairKernel_add_of_ambient
    (hAdd : ∀ s t, K (s+t) = K t ∘ₖ K s) (s t : ℝ≥0) :
    Q (s+t) = Q t ∘ₖ Q s := by
  ext1 w
  apply (emb).map_injective
  have h (r : ℝ≥0) (z : Pair) : (Q r z).map pack = K r (pack z) :=
    map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd r z
  rw [h (s+t) w,hAdd,Kernel.comp_apply,Kernel.comp_apply,
    Measure.map_bind (Q t).measurable.aemeasurable (emb).measurable.aemeasurable,
    ← h s w,Measure.bind_map (emb).measurable.aemeasurable (K t).measurable.aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall fun z => (h t z).symm)

include D hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightPairKernel_mass_of_ambient
    (hMass : ∀ t w, K t w univ ≤ 1) (t : ℝ≥0) (w : Pair) : Q t w univ ≤ 1 := by
  have he : Measure.map pack (Q t w) univ = (Q t w) univ := by
    rw [Measure.map_apply (emb).measurable MeasurableSet.univ,preimage_univ]
  rw [← he,map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd t w]
  exact hMass t (pack w)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
