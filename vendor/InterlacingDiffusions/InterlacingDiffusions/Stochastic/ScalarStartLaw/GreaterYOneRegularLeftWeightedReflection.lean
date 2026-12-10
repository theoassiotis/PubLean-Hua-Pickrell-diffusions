module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftTypedReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftCoefficients
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYNormalizedKernel

/-! Spatial reflection of the literal speed-weighted source fibre. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option quotPrecheck false

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
local notation "Iᵣ" => (fun r : ℝ => -r) ⁻¹' I
local notation "liveWeak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "hWeak" => isClosed_greaterYInterlacing n
local notation "Left" => GreaterYInitialLive I n
local notation "Right" => GreaterYInitialLive Iᵣ n
local notation "iX" => greaterYInteriorChamberReflection I n
local notation "iP" => greaterYInteriorPairReflection I n
local notation "rX" => greaterYRowReflection n
local notation "rY" => greaterYRowReflection (n+1)

/-- Reflecting and reversing both rows transports the full weighted
fibre, with the product of literal scalar speeds. -/
theorem physicalWeightedFibreKernel_eq_reflection
    {m mᵣ : ℝ → ℝ≥0∞} (hm : Measurable m) (hmᵣ : Measurable mᵣ)
    (hfin : ∀ r, m r ≠ ∞) (hfinᵣ : ∀ r, mᵣ r ≠ ∞)
    (hSpeed : ∀ r, mᵣ (-r) = m r) :
    physicalWeightedFibreKernel hI hWeak m = transportKernelBetween iX iP
      (physicalWeightedFibreKernel (hI.preimage continuous_neg) hWeak mᵣ) := by
  ext1 x
  let e := (rX).prodCongr (rY)
  let xᵣ := iX x
  let hIᵣ := hI.preimage continuous_neg
  let F := physicalLiveYFibre (weak := liveWeak) x
  let Fᵣ := physicalLiveYFibre (weak := liveWeak) xᵣ
  have hX : rX xᵣ.val = x.val := (rX).left_inv x.val
  have hLift : Measurable (Prod.mk xᵣ.val : (Fin (n+1) → ℝ) → _) := measurable_const.prodMk measurable_id
  have hLift₀ : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → _) := measurable_const.prodMk measurable_id
  have hPre : rY ⁻¹' F = Fᵣ := by
    ext z
    change (x.val,rY z) ∈ interlacingLiveSet liveWeak I I ↔ (xᵣ.val,z) ∈ interlacingLiveSet liveWeak Iᵣ Iᵣ
    have hInt := greaterYInterlaces_reverseNegate_iff xᵣ.val z
    change greaterYInterlaces (rX xᵣ.val) (rY z) ↔ greaterYInterlaces xᵣ.val z at hInt
    rw [hX] at hInt
    have hOrd : StrictMono (rY z) ↔ StrictMono z := strictMono_reverseNegate_iff z
    have hCoords : (∀ i, rY z i ∈ I) ↔ ∀ i, z i ∈ Iᵣ := by
      have h (i : Fin (n+1)) : rY z i ∈ I ↔ z i.rev ∈ Iᵣ := Iff.rfl
      exact ⟨fun hz i => by simpa only [Fin.rev_rev] using (h i.rev).mp (hz i.rev),
        fun hz i => (h i).mpr (hz i.rev)⟩
    exact ⟨fun h => ⟨hInt.mp h.1,hOrd.mp h.2.1,xᵣ.property.2,hCoords.mp h.2.2.2⟩,
      fun h => ⟨hInt.mpr h.1,hOrd.mpr h.2.1,x.property.2,hCoords.mpr h.2.2.2⟩⟩
  have hReference : Measure.map rY (volume.restrict Fᵣ) = volume.restrict F := by
    have hV : Measure.map rY (volume : Measure (Fin (n+1) → ℝ)) = volume :=
      (measurePreserving_reverseNegateCoordinates (Fin.revPerm (n := n+1))).map_eq
    rw [← hPre,← (rY).measurableEmbedding.restrict_map,hV]
  have hDensity : Measure.map rY ((volume.restrict Fᵣ).withDensity (fun y => ∏ i, mᵣ (y i))) =
      (volume.restrict F).withDensity (fun y => ∏ i, m (y i)) := by
    rw [map_withDensity_measurableEquiv_of_inverse,hReference]
    apply congrArg (Measure.withDensity (volume.restrict F))
    funext z
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => hSpeed (z i.rev))
  have hRead : (Subtype.val : Left → _) ∘ (iP).symm = e.symm ∘ (Subtype.val : Right → _) := rfl
  have hFixed : e.symm ∘ Prod.mk xᵣ.val = Prod.mk x.val ∘ rY := by
    funext z
    exact Prod.ext hX rfl
  apply (MeasurableEmbedding.subtype_coe (interlacingLiveSet_measurableSet hWeak
    hI.isLocallyClosed hI.isLocallyClosed)).map_injective
  rw [transportKernelBetween_apply,Measure.map_map measurable_subtype_coe (iP).symm.measurable,hRead,
    ← Measure.map_map e.symm.measurable measurable_subtype_coe,
    map_physicalWeightedFibreKernel hI hWeak hm hfin x,
    map_physicalWeightedFibreKernel hIᵣ hWeak hmᵣ hfinᵣ xᵣ,
    Measure.map_map e.symm.measurable hLift,hFixed,
    ← Measure.map_map hLift₀ (rY).measurable,hDensity]

/-- The reflected physical dual speed uses the same scale normalization. -/
theorem actualPhysicalDualSpeed_reflectSpace (a b : ℝ → ℝ) (I : Set ℝ) (c k z : ℝ) :
    actualPhysicalDualSpeed ((fun r : ℝ => -r) ⁻¹' I) (fun r => a (-r)) (fun r => -b (-r)) (-c) k (-z) =
      actualPhysicalDualSpeed I a b c k z := by
  have hNeg : -(-z) = z := neg_neg z
  have hMem : -z ∈ ((fun r : ℝ => -r) ⁻¹' I) ↔ z ∈ I := by
    change -(-z) ∈ I ↔ z ∈ I
    rw [hNeg]
  unfold actualPhysicalDualSpeed
  by_cases hz : z ∈ I
  · rw [indicator_of_mem hz,indicator_of_mem (hMem.mpr hz),scalarScaleDensity_reflectSpace,hNeg]
  · rw [indicator_of_notMem hz,indicator_of_notMem (fun h => hz (hMem.mp h))]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
