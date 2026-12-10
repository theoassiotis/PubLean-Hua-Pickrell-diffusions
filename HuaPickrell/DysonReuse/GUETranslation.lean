module

public import HuaPickrell.DysonReuse.GUEEntryDensity

/-! Literal translation of the independent Gaussian entry law by a real
Hermitian diagonal. The variance may vanish. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory CauchyMoments

namespace HuaPickrell.DysonReuse

/-- Adding a literal real diagonal shifts only the diagonal entry means. -/
theorem denseGUEEntryCoordinateLaw_translate (N : ℕ) (x : Fin N → ℝ) (q : ℝ) :
    (denseGUEEntryCoordinateLaw N 0 q).map
      (Prod.map (fun d i => x i + d i) id) = denseGUEEntryCoordinateLaw N x q := by
  unfold denseGUEEntryCoordinateLaw
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  congr 1
  rw [Measure.pi_map_pi (f := fun i y => x i + y)
    (fun i => (measurable_const.add measurable_id).aemeasurable)]
  simp only [gaussianReal_map_const_add, Pi.zero_apply, zero_add]

/-- Translation of the actual native Hermitian Gaussian entry law by any
real diagonal, with no strictness or positivity restriction. -/
theorem denseGUEEntryLaw_translate (N : ℕ) (x : Fin N → ℝ) (q : ℝ) :
    (denseGUEEntryLaw N 0 q).map
      (fun G => CauchyMoments.hermitianDiagonal x + G) = denseGUEEntryLaw N x q := by
  let e := hermitianCoordinateMeasurableEquiv N
  have hChart (c : HermitianCoordinates N) :
      CauchyMoments.hermitianDiagonal x + e.symm c =
        e.symm (Prod.map (fun d i => x i + d i) id c) := by
    apply e.injective
    change hermitianToCoordinates (CauchyMoments.hermitianDiagonal x + hermitianFromCoordinates c) = _
    change (hermitianCoordinateEquiv N)
      (CauchyMoments.hermitianDiagonal x + hermitianFromCoordinates c) = _
    rw [map_add]
    change hermitianToCoordinates (CauchyMoments.hermitianDiagonal x) +
      hermitianToCoordinates (hermitianFromCoordinates c) = _
    rw [hermitianToCoordinates_fromCoordinates, e.apply_symm_apply]
    apply Prod.ext
    · funext i
      simp [hermitianToCoordinates, CauchyMoments.hermitianDiagonal]
    · funext ij
      apply Prod.ext
      · simp [hermitianToCoordinates, CauchyMoments.hermitianDiagonal,
          Matrix.diagonal_apply_ne _ (ne_of_lt ij.property)]
      · simp [hermitianToCoordinates, CauchyMoments.hermitianDiagonal,
          Matrix.diagonal_apply_ne _ (ne_of_lt ij.property)]
  unfold denseGUEEntryLaw
  rw [Measure.map_map (by fun_prop) e.symm.measurable]
  simp only [Function.comp_def, hChart]
  change (denseGUEEntryCoordinateLaw N 0 q).map
    (e.symm ∘ Prod.map (fun d i => x i + d i) id) = _
  rw [← Measure.map_map e.symm.measurable (by fun_prop)]
  rw [denseGUEEntryCoordinateLaw_translate]

end HuaPickrell.DysonReuse
