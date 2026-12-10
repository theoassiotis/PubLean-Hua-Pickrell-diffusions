module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairKilledLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightSourceLaw

/-! The typed source laws and killed semigroup for the actual
absorbing-right greater-Y construction. -/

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

local notation "Pair" => greaterYOneRegularRightPairState n I wall
local notation "PairK" => actualGreaterYOneRegularRightPairKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v
local notation "PairZ" => C.upper.pairObservation
local notation "τ" => C.lowerRow.collisionTime

include D hd q₀ huv hEnd hNullA hSide hCross hJoint hInd in
/-- Original typed conditional killed law for the constructed pair on
any event of the actual earlier filtration. -/
theorem absorbingRight_source_pairKilledLaw_eq_bind (z₀ : Pair)
    {s t : ℝ≥0} (hst : s < t) (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    nnrealKilledCarrierMeasure (Q.restrict S) z₀ PairZ τ t =
      (nnrealKilledCarrierMeasure (Q.restrict S) z₀ PairZ τ s).bind (PairK (t-s)) :=
  absorbingRightPairKilledLaw_eq_bind_of_ambient X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd C.upper hNullA z₀ s t S
    (absorbingRight_source_killedLawOn_eq_bind X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd C hst S hS)

include D hd q₀ huv hEnd hNullA hSide hCross hJoint hInd in
/-- Original typed fixed-start killed law at every nonnegative time. -/
theorem absorbingRight_source_pairKilledLaw_eq (h₀ : (x,y) ∈ Pair) (t : ℝ≥0) :
    nnrealKilledCarrierMeasure Q ⟨(x,y),h₀⟩ PairZ τ t = PairK t ⟨(x,y),h₀⟩ :=
  absorbingRightPairKilledLaw_eq_of_ambient X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd C.upper hNullA ⟨(x,y),h₀⟩ t
    (absorbingRight_source_killedLaw_eq_ambientBlockKernel X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd C t)

omit C in
include D hd q₀ huv hEnd hA hAa hindA hNullA hSide hCross hJoint hInd in
/-- Chapman–Kolmogorov on the original half-closed physical pair. -/
theorem actualGreaterYOneRegularRightPairKernel_add (hWall : wall ∈ closure I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) (s t : ℝ≥0) : PairK (s+t) = PairK t ∘ₖ PairK s :=
  actualGreaterYOneRegularRightPairKernel_add_of_ambient X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd
    (actualGreaterYOneRegularRightAmbientBlockKernel_add X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd hWall Lb hb) s t

omit C in
include D hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightPairKernel_mass_le_one (t : ℝ≥0) (z₀ : Pair) :
    PairK t z₀ univ ≤ 1 := by
  apply actualGreaterYOneRegularRightPairKernel_mass_of_ambient X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd _ t z₀
  intro r w
  rcases eq_zero_or_pos r with rfl | hr
  · rw [actualGreaterYOneRegularRightAmbientBlockKernel_zero,Kernel.id_apply,Measure.dirac_apply_of_mem (mem_univ _)]
  by_cases hw : w ∈ Live
  · exact actualGreaterYOneRegularRightAmbientBlockKernel_mass_le_one X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd hr hw
  · rw [actualGreaterYOneRegularRightAmbientBlockKernel_apply_of_notMem X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd hr hw]
    exact zero_le

omit C in
include D hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightPairAllTimeKernel_isFinite :
    IsFiniteKernel (actualGreaterYOneRegularRightPairAllTimeKernel (n := n) X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd) := by
  refine ⟨⟨1,ENNReal.one_lt_top,?_⟩⟩
  rintro ⟨z₀,t⟩
  rw [actualGreaterYOneRegularRightPairAllTimeKernel_apply]
  exact actualGreaterYOneRegularRightPairKernel_mass_le_one X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd t z₀

end InterlacingDiffusions.Stochastic.ScalarStartLaw
