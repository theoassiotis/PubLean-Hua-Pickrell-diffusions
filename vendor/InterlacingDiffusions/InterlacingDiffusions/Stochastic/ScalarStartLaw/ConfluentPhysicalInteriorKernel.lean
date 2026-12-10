module

public import InterlacingDiffusions.Kernel.OneWallRegularNormalizedCarrier
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentDoobActualRows

/-! Restriction of a genuine reflecting semigroup to its deterministic-time
interior observation carrier. Physical wall visits remain in the path law. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {I S : Set ℝ} {n : ℕ}

/-- Inclusion of the strict interior chamber into its physical carrier. -/
def physicalInteriorChamberInclusion (hIS : I ⊆ S) (z : interiorStrictChamber I n) :
    interiorStrictChamber S n := ⟨z.val, z.property.1, fun i => hIS (z.property.2 i)⟩

private theorem range_physicalInteriorChamberInclusion (hIS : I ⊆ S) :
    range (physicalInteriorChamberInclusion (n := n) hIS) =
      Subtype.val ⁻¹' interiorStrictChamber I n := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property
  · intro hz
    exact ⟨⟨z.val,hz⟩, Subtype.ext rfl⟩

theorem measurableEmbedding_physicalInteriorChamberInclusion
    (hI : IsOpen I) (hS : MeasurableSet S) (hIS : I ⊆ S) :
    MeasurableEmbedding (physicalInteriorChamberInclusion (n := n) hIS) := by
  have hJ := (isOpen_interiorStrictChamber hI n).measurableSet
  have hC : MeasurableSet (interiorStrictChamber S n) :=
    (measurableSet_strictChamber n).inter (measurableSet_scalarInteriorProduct hS n)
  refine ⟨fun _ _ h => Subtype.ext
    (congrArg (Subtype.val : interiorStrictChamber S n → Fin n → ℝ) h),
    measurable_subtype_coe.subtype_mk, fun s hs => ?_⟩
  apply (MeasurableEmbedding.subtype_coe hC).measurableSet_image.mp
  rw [image_image]
  exact (MeasurableEmbedding.subtype_coe hJ).measurableSet_image.mpr hs

/-- Observe an actual physical semigroup at times whose terminal positions
are almost surely in the interior. -/
def physicalInteriorChamberKernel (hI : IsOpen I) (hS : MeasurableSet S) (hIS : I ⊆ S)
    (K : Kernel (interiorStrictChamber S n) (interiorStrictChamber S n)) :
    Kernel (interiorStrictChamber I n) (interiorStrictChamber I n) :=
  kernelOnEmbeddedCarrier (measurableEmbedding_physicalInteriorChamberInclusion hI hS hIS) K

theorem physicalInteriorChamberKernel_isFinite (hI : IsOpen I) (hS : MeasurableSet S) (hIS : I ⊆ S)
    (K : Kernel (interiorStrictChamber S n) (interiorStrictChamber S n)) [IsFiniteKernel K] :
    IsFiniteKernel (physicalInteriorChamberKernel hI hS hIS K) :=
  kernelOnEmbeddedCarrier_isFinite (measurableEmbedding_physicalInteriorChamberInclusion hI hS hIS) K

private theorem ae_physicalInteriorChamberInclusion_of_density
    (hI : IsOpen I) (hIS : I ⊆ S)
    (K : Kernel (interiorStrictChamber S n) (interiorStrictChamber S n))
    (x : interiorStrictChamber I n) (f : (Fin n → ℝ) → ℝ≥0∞)
    (hMap : (K (physicalInteriorChamberInclusion hIS x)).map Subtype.val =
      ((volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber I n)).withDensity f) :
    ∀ᵐ y ∂K (physicalInteriorChamberInclusion hIS x), y ∈ range (physicalInteriorChamberInclusion hIS) := by
  have hJ := (isOpen_interiorStrictChamber hI n).measurableSet
  rw [range_physicalInteriorChamberInclusion hIS]
  apply (ae_map_iff measurable_subtype_coe.aemeasurable hJ).mp
  rw [hMap]
  exact (ae_restrict_mem hJ).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- The restricted physical kernel has precisely the interior determinant
density supplied by its ambient readout. -/
theorem physicalInteriorChamberKernel_density_of_map
    (hI : IsOpen I) (hS : MeasurableSet S) (hIS : I ⊆ S)
    (K : Kernel (interiorStrictChamber S n) (interiorStrictChamber S n))
    (x : interiorStrictChamber I n) (f : (Fin n → ℝ) → ℝ≥0∞)
    (hMap : (K (physicalInteriorChamberInclusion hIS x)).map Subtype.val =
      ((volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber I n)).withDensity f) :
    physicalInteriorChamberKernel hI hS hIS K x =
      (interiorChamberReferenceMeasure volume I).withDensity (fun y => f y.val) := by
  let e := measurableEmbedding_physicalInteriorChamberInclusion (n := n) hI hS hIS
  have hSupp := ae_physicalInteriorChamberInclusion_of_density hI hIS K x f hMap
  have he := map_kernelOnEmbeddedCarrier e K x hSupp
  apply interiorMeasure_eq_withDensity_of_map hI
  rw [← hMap, ← he, Measure.map_map measurable_subtype_coe e.measurable]
  rfl

/-- The true physical semigroup law restricts to the positive-time
interior observations because every positive row is carried there. -/
theorem physicalInteriorChamberKernel_semigroup
    (hI : IsOpen I) (hS : MeasurableSet S) (hIS : I ⊆ S)
    (K : ℝ≥0 → Kernel (interiorStrictChamber S n) (interiorStrictChamber S n))
    (hZero : K 0 = Kernel.id) (hAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (f : ℝ≥0 → interiorStrictChamber I n → (Fin n → ℝ) → ℝ≥0∞)
    (hMap : ∀ t > 0, ∀ x : interiorStrictChamber I n,
      (K t (physicalInteriorChamberInclusion hIS x)).map Subtype.val =
        ((volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber I n)).withDensity (f t x)) :
    physicalInteriorChamberKernel hI hS hIS (K 0) = Kernel.id ∧
      ∀ s t, physicalInteriorChamberKernel hI hS hIS (K (s+t)) =
        physicalInteriorChamberKernel hI hS hIS (K t) ∘ₖ physicalInteriorChamberKernel hI hS hIS (K s) := by
  let e := measurableEmbedding_physicalInteriorChamberInclusion (n := n) hI hS hIS
  have hSupp (t : ℝ≥0) (x : interiorStrictChamber I n) :
      ∀ᵐ y ∂K t (physicalInteriorChamberInclusion hIS x), y ∈ range (physicalInteriorChamberInclusion hIS) := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [hZero, Kernel.id_apply]
      exact (ae_dirac_iff e.measurableSet_range).mpr (mem_range_self x)
    · exact ae_physicalInteriorChamberInclusion_of_density hI hIS (K t) x (f t x) (hMap t ht x)
  refine ⟨by rw [hZero, physicalInteriorChamberKernel, kernelOnEmbeddedCarrier_id], ?_⟩
  intro s t
  rw [physicalInteriorChamberKernel, hAdd s t]
  apply kernelOnEmbeddedCarrier_comp _ _ _ (hSupp s) (hSupp t)
  rw [← hAdd s t]
  exact hSupp (s+t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
