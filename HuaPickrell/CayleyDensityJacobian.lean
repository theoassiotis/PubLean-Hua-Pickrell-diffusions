module

public import HuaPickrell.CayleyDensity
public import Mathlib.MeasureTheory.Function.Jacobian
import InterlacingDiffusions.Kernel.IndependentTilt

/-! Global change of coordinates from the real chamber to the ordered
open angle cut in arXiv:1703.01813v3, §6.3. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal
open InterlacingDiffusions

namespace HuaPickrell.Cayley

/-- The cut used for the ordered CUE eigenangles. -/
def orderedCut (n : ℕ) : Set (Fin n → ℝ) :=
  {θ | Monotone θ ∧ ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi}

private def coordinateDerivative {n : ℕ} (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => (2 / a (x i)) • ContinuousLinearMap.proj i)

private theorem hasFDerivAt_coordinates {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ => angle ∘ z) (coordinateDerivative x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact (hasDerivAt_angle (x i)).comp_hasFDerivAt x (hasFDerivAt_apply i x)

private theorem coordinateDerivative_det {n : ℕ} (x : Fin n → ℝ) :
    (coordinateDerivative x).det = ∏ i : Fin n, 2 / a (x i) := by
  change LinearMap.det (coordinateDerivative x).toLinearMap = _
  rw [← LinearMap.det_toMatrix']
  have h : LinearMap.toMatrix' (coordinateDerivative x).toLinearMap =
      Matrix.diagonal (fun i => 2 / a (x i)) := by
    ext i j
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, coordinateDerivative,
      ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all only [mul_zero, mul_one]
  rw [h, Matrix.det_diagonal]

private theorem angleCoordinates_image_chamber (n : ℕ) :
    (fun x : Fin n → ℝ => angle ∘ x) '' {x | Monotone x} = orderedCut n := by
  ext θ
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨angle_strictMono.monotone.comp hx, fun i => angle_mem_openCut (x i)⟩
  · rintro ⟨hOrder, hCut⟩
    let x (i : Fin n) : ℝ := Real.tan (θ i / 2)
    have hθ (i : Fin n) : angle (x i) = θ i := by
      have hm := hCut i
      have hl : -(Real.pi / 2) < θ i / 2 := by linarith [hm.1]
      have hu : θ i / 2 < Real.pi / 2 := by linarith [hm.2]
      dsimp only [angle, x]
      rw [Real.arctan_tan hl hu]
      ring
    exact ⟨x, fun i j hij => angle_strictMono.le_iff_le.mp
      ((hθ i).symm ▸ (hθ j).symm ▸ hOrder hij), funext hθ⟩

theorem continuous_angleCoordinates (n : ℕ) : Continuous (fun x : Fin n → ℝ => angle ∘ x) :=
  continuous_pi fun _ => contDiff_angle.continuous.comp (continuous_apply _)

private theorem measurable_coordinateJacobian (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, 2 / a (x i))) := by
  have h : Continuous (fun x : Fin n → ℝ => ∏ i : Fin n, 2 / a (x i)) := by
    refine continuous_finsetProd _ (fun i _ => ?_)
    have ha : Continuous (fun x : Fin n → ℝ => a (x i)) := by unfold a; fun_prop
    exact continuous_const.div ha (fun x => by unfold a; positivity)
  exact h.measurable.ennreal_ofReal

/-- The coordinatewise Cayley Jacobian sends real chamber Lebesgue measure
to Lebesgue measure on the ordered open angle cut. -/
theorem map_angle_jacobian (n : ℕ) :
    ((chamberVolume n).withDensity
        (fun x => ENNReal.ofReal (∏ i : Fin n, 2 / a (x.val i)))).map
      (fun x => angle ∘ x.val) =
    (volume : Measure (Fin n → ℝ)).restrict (orderedCut n) := by
  let f := fun x : Fin n → ℝ => angle ∘ x
  let J := fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, 2 / a (x i))
  let S : Set (Fin n → ℝ) := {x | Monotone x}
  have hs : IsClosed S := isClosed_monotone
  have hf : Measurable f := (continuous_angleCoordinates n).measurable
  have hInj : InjOn f S := fun _ _ _ _ h => funext fun i =>
    angle_strictMono.injective (congrFun h i)
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar volume hs.measurableSet.nullMeasurableSet
    (fun x _ => (hasFDerivAt_coordinates x).hasFDerivWithinAt) hInj
  have hJ :
      (fun x => ENNReal.ofReal |(coordinateDerivative (n := n) x).det|) = J := by
    funext x
    rw [coordinateDerivative_det, abs_of_nonneg]
    exact Finset.prod_nonneg fun i _ => by unfold a; positivity
  change (((chamberVolume n).withDensity (J ∘ Subtype.val)).map (f ∘ Subtype.val)) = _
  rw [← Measure.map_map hf measurable_subtype_coe,
    map_withDensity_observable _ _ _ measurable_subtype_coe (measurable_coordinateJacobian n)]
  have hBase : (chamberVolume n).map (Subtype.val : Chamber n → Fin n → ℝ) =
      (volume : Measure (Fin n → ℝ)).restrict S := by
    rw [chamberVolume, (Topology.IsClosedEmbedding.subtypeVal hs).measurableEmbedding.map_comap]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hBase]
  change ((volume.restrict S).withDensity J).map f = _
  rw [← hJ, hm, show f '' S = orderedCut n from angleCoordinates_image_chamber n]

end HuaPickrell.Cayley
