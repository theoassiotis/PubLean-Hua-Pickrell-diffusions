module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightSuppliedUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightSourcePairLaw

/-! The supplied fixed-start SDER has the same physical pair kernel
as the checked absorbing-right construction. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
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

local notation "Pair" => greaterYOneRegularRightPairState n I wall
local notation "PairK" => actualGreaterYOneRegularRightPairKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v
local notation "pack" => greaterYOneRegularRightPackLive (n := n) (I := I) (wall := wall)

variable (z : greaterYOneRegularRightPairState n I wall)
  (V : SuppliedRightReflectedGreaterY Q A hA ℱA hAa hindA a b d I wall z.val.1 z.val.2)
  (hWall : wall ∈ closure I) (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)

include X Y G R R' D D' hd hNull hc hk hbd hρ hNoise q₀ huv hEnd z V hNullA hSide hCross hJoint hInd hWall hb in
/-- The supplied fixed-start SDER has the literal conditional killed
block transition on every event of its original earlier filtration. -/
theorem absorbingRight_supplied_pairKilledLaw_eq_bind
    {s t : ℝ≥0} (hst : s ≤ t) (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    nnrealKilledCarrierMeasure (S := Pair) (Q.restrict S) z V.observation V.lifetime t =
      (nnrealKilledCarrierMeasure (S := Pair) (Q.restrict S) z V.observation V.lifetime s).bind (PairK (t-s)) := by
  rcases hst.eq_or_lt with rfl | hst
  · have hzero : PairK (s-s) = Kernel.id := by rw [tsub_self s,actualGreaterYOneRegularRightPairKernel_zero]
    rw [hzero,Measure.id_comp]
  have hSigma := regularAbsorbing_oneWall_dual_oppositeSigma (isLower := false) R R' hd hc hk q₀ hEnd
  obtain ⟨C⟩ := exists_sourceConstruction A hA ℱA hAa hindA a b d I wall z.val.1 z.val.2
    R D R' D' hWall hSide hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) q₀.property hSigma
    Lb hb z.property.2.1 z.property.2.2.2 z.property.1 hNullA
  obtain ⟨hLife,hObs⟩ := suppliedRightReflectedGreaterY_agrees_with_construction C V R D Lb hb R' D' L hbd hNullA
  have hEq (t : ℝ≥0) : nnrealKilledCarrierMeasure (S := Pair) (Q.restrict S) z V.observation V.lifetime t =
      nnrealKilledCarrierMeasure (S := Pair) (Q.restrict S) z C.upper.pairObservation C.lowerRow.collisionTime t :=
    nnrealKilledCarrierMeasure_congr_live (S := Pair) z hLife hObs S t
      (by simpa only [Real.toNNReal_coe] using (ℱA.le t _
        (StageConstruction.measurableSet_survives (G := C.lowerRow) hNullA t)))
  rw [hEq t,hEq s]
  exact absorbingRight_source_pairKilledLaw_eq_bind X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd C z hst S hS

include X Y G R R' D D' hd hNull hc hk hbd hρ hNoise q₀ huv hEnd z V hNullA hSide hCross hJoint hInd hWall hb in
/-- The supplied fixed-start law is the source block kernel also at
elapsed time zero, where the live observation is the initial Dirac. -/
theorem absorbingRight_supplied_pairKilledLaw_eq_kernel (t : ℝ≥0) :
    nnrealKilledCarrierMeasure (S := Pair) Q z V.observation V.lifetime t = PairK t z := by
  have hInit : ∀ᵐ ω ∂Q, V.observation 0 ω = z.val := by
    filter_upwards [V.upper_initial,V.lower_initial] with ω hx hy
    change (V.upper 0 ω,V.lower 0 ω) = z.val
    have hx' : V.upper 0 ω = z.val.1 := funext hx
    rw [hx',hy]
  have h0 : nnrealKilledCarrierMeasure (S := Pair) Q z V.observation V.lifetime (0 : ℝ) =
      (Measure.dirac z : Measure (↥Pair)) := by
    exact nnrealKilledCarrierMeasure_zero_eq_dirac (S := Pair) Q z V.observation V.lifetime hInit V.ae_lifetime_pos
  rcases eq_zero_or_pos t with rfl | ht
  · rw [NNReal.coe_zero,h0,actualGreaterYOneRegularRightPairKernel_zero,Kernel.id_apply]
  have h := absorbingRight_supplied_pairKilledLaw_eq_bind X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd z V
    hWall Lb hb ht.le univ MeasurableSet.univ
  simp only [Measure.restrict_univ,NNReal.coe_zero,tsub_zero,h0] at h
  rwa [Measure.dirac_bind (PairK t).measurable] at h

include X Y G R R' D D' hd hNull hc hk hbd hρ hNoise q₀ huv hEnd z V hNullA hSide hCross hJoint hInd hWall hb in
/-- The supplied positive-time ambient law has the literal determinant
on the strict terminal chamber, with the physical wall allowed at its start. -/
theorem absorbingRight_supplied_pairKilledLaw_eq_block {t : ℝ≥0} (ht : 0 < t) :
    Measure.map pack (nnrealKilledCarrierMeasure (S := Pair) Q z V.observation V.lifetime t) =
      (volume.restrict (rankedInteriorTerminal (greaterYFlowRankEquiv n) I)).withDensity
        (fun w => ENNReal.ofReal (absorbingRightBlockDensity X Y G R R' D' hNull hc hk
          L hbd hρ hNoise u v (greaterYRankStep n) t (pack z) w)) := by
  have hw : pack z ∈ Live := range_greaterYOneRegularRightPackLive ▸ mem_range_self z
  rw [absorbingRight_supplied_pairKilledLaw_eq_kernel X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA hNullA hSide hCross hJoint hInd z V hWall Lb hb t,
    map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd t z,
    actualGreaterYOneRegularRightAmbientBlockKernel_apply X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht hw]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
