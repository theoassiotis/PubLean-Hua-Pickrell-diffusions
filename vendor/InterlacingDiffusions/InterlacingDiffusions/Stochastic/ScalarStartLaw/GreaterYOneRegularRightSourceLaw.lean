module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageContact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightAmbientSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightConditionalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightConditionalProducts
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightKernelProjection

/-! Actual constructed fixed-start and eventwise killed source laws
for the opposite unequal absorbing-right branch. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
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

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {n : ℕ} (A : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ξ → ℝ)
  (hA : ∀ i, IsBrownianReal (A i) Q) (ℱA : Filtration ℝ≥0 mΞ)
  (hAa : ∀ i, StronglyAdapted ℱA (A i))
  (hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q)
  (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[ℱA 0] N)
  (hSide : ∀ z ∈ I, z < wall)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => A i t ω-A i s ω) (fun ω => A j t ω-A j s ω) Q)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (A i t ω-A i s ω,A j t ω-A j s ω)) inferInstance) (ℱA s) Q)
  (hInd : ∀ i j, IndepFun (fun ω r => A (.inl i) r ω) (fun ω r => A (.inr j) r ω) Q)

local notation "Idx" => Fin n ⊕ Fin (n+1)
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v

variable {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (C : SourceConstruction A hA ℱA hAa hindA a b d I wall x y)

include D hd q₀ huv hEnd hNullA hSide hCross hJoint hInd in
/-- The constructed source pair has the literal block conditional killed
transition on every event in the original earlier filtration. -/
theorem absorbingRight_source_killedLawOn_eq_bind
    {s t : ℝ≥0} (hst : s < t) (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    C.upper.killedLawOn S t = (C.upper.killedLawOn S s).bind (K (t-s)) := by
  apply absorbingRight_killedLawOn_eq_bind_of_products X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd C.upper hNullA hst S hS
  · exact fun _ hw => actualGreaterYOneRegularRightAmbientBlockKernel_mass_le_one X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd (tsub_pos_of_lt hst) hw
  · exact C.ae_live_rankedInterior R D R' D' hSide hInd (zero_le.trans_lt hst)
  · intro lo hi hlt hRank f hf hfS
    exact (absorbingRight_conditional_product_terminal X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA C hSide hCross hJoint
      lo hi hlt hRank f hf hfS hst S hS).2.2

include D hd q₀ huv hEnd hNullA hSide hCross hJoint hInd in
/-- Fixed-start source identification, including the actual Dirac
observation at time zero. -/
theorem absorbingRight_source_killedLaw_eq_ambientBlockKernel (t : ℝ≥0) :
    C.upper.killedLawOn univ t = K t (Sum.elim x y) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [C.upper.killedLawOn_univ_zero,
      actualGreaterYOneRegularRightAmbientBlockKernel_zero (n := n) X Y G R R' D' hNull hc hk
        L hbd hρ hNoise u v,Kernel.id_apply]
  have h := absorbingRight_source_killedLawOn_eq_bind X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd C
    ht univ MeasurableSet.univ
  rwa [C.upper.killedLawOn_univ_zero,tsub_zero,Measure.dirac_bind (K t).measurable] at h

omit C in
include D hd q₀ huv hEnd hNullA hSide hCross hJoint hInd in
/-- Every legal ambient start has the actual reflected construction on
the supplied drivers and the same source conditional block laws. -/
theorem exists_absorbingRight_source_killedLaws (hWall : wall ∈ closure I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) {w : Idx → ℝ} (hw : w ∈ Live) :
    ∃ S : SourceConstruction A hA ℱA hAa hindA a b d I wall
      (fun i => w (.inl i)) (fun j => w (.inr j)),
      (∀ t : ℝ≥0, S.upper.killedLawOn univ t = K t w) ∧
        ∀ ⦃s t : ℝ≥0⦄, s < t → ∀ U : Set Ξ, MeasurableSet[ℱA s] U →
          S.upper.killedLawOn U t = (S.upper.killedLawOn U s).bind (K (t-s)) := by
  have hSigma := regularAbsorbing_oneWall_dual_oppositeSigma (isLower := false) R R' hd hc hk q₀ hEnd
  obtain ⟨S⟩ := exists_sourceConstruction A hA ℱA hAa hindA a b d I wall
    (fun i => w (.inl i)) (fun j => w (.inr j)) R D R' D' hWall hSide
    hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) q₀.property hSigma
    Lb hb hw.2.1 (fun j => hw.2.2 (.inr j)) hw.1 hNullA
  refine ⟨S,?_,?_⟩
  · intro t
    have h := absorbingRight_source_killedLaw_eq_ambientBlockKernel X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd S t
    have he : Sum.elim (fun i => w (.inl i)) (fun j => w (.inr j)) = w := by
      funext i
      cases i <;> rfl
    rwa [he] at h
  · intro s t hst U hU
    exact absorbingRight_source_killedLawOn_eq_bind X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd S hst U hU

omit C in
include D hd q₀ huv hEnd hA hAa hindA hNullA hSide hCross hJoint hInd in
/-- Unconditional Chapman–Kolmogorov for the source determinant,
obtained from the actual reflected solution for each legal start. -/
theorem actualGreaterYOneRegularRightAmbientBlockKernel_add (hWall : wall ∈ closure I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) (s t : ℝ≥0) : K (s+t) = K t ∘ₖ K s := by
  apply actualGreaterYOneRegularRightAmbientBlockKernel_add_of_killed_laws X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd _ s t
  intro w hw
  obtain ⟨S,hFixed,hStep⟩ := exists_absorbingRight_source_killedLaws X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd hWall Lb hb hw
  refine ⟨S.upper.killedLawOn univ,fun r _ => hFixed r,?_⟩
  intro r q hrq
  exact hStep hrq univ MeasurableSet.univ

end InterlacingDiffusions.Stochastic.ScalarStartLaw
