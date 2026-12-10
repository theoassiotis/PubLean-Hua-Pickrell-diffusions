module

public import InterlacingDiffusions.Stochastic.FellerDensityAtRegularEnds
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Singular regular ends have finite natural-scale speed mass. Under a
standard unit-variance reflected Brownian motion the clock density is one
half of this density. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions

/-- The speed density in the real scale coordinate. -/
def scalarNaturalScaleSpeedDensity (a b : ℝ → ℝ) (I : Set ℝ) (c k v : ℝ) : ℝ :=
  let z := scalarScaleInverse a b I c k v
  1 / (a z * (scalarScaleDensity a b c k z) ^ 2)

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem naturalScaleSpeedDensity_continuousOn {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    ContinuousOn (scalarNaturalScaleSpeedDensity a b I c k) (scalarScalePrimitive a b c k '' I) := by
  let g := scalarScaleInverse a b I c k
  have hg := (R.scaleInverse_contDiffOn hc hk).continuousOn
  have hMap : MapsTo g (scalarScalePrimitive a b c k '' I) I := fun _ hx => scaleInverse_mem hx
  have ha := R.diffusion.continuousOn.comp hg hMap
  have hs := (R.scaleDensity_continuousOn hc k).comp hg hMap
  exact continuousOn_const.div (ha.mul (hs.pow 2)) fun z hz =>
    (mul_pos (R.positive _ (hMap hz)) (sq_pos_of_pos (scalarScaleDensity_pos a b c hk _))).ne'

theorem naturalScaleSpeedDensity_changeVariable {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    {D : Set ℝ} (hD : MeasurableSet D) (hSub : D ⊆ I) :
    IntegrableOn (scalarNaturalScaleSpeedDensity a b I c k) (scalarScalePrimitive a b c k '' D) ↔
      IntegrableOn (scalarSpeedDensity a b c k) D := by
  have hJac := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := scalarScalePrimitive a b c k) (f' := scalarScaleDensity a b c k) hD
    (fun x hx => (R.hasDerivAt_scalePrimitive hc (hSub hx) k).hasDerivWithinAt)
    ((R.scalePrimitive_strictMonoOn hc hk).injOn.mono hSub)
    (scalarNaturalScaleSpeedDensity a b I c k)
  refine hJac.trans (integrable_congr ?_)
  filter_upwards [ae_restrict_mem hD] with x hx
  let s := scalarScaleDensity a b c k x
  change |s| * scalarNaturalScaleSpeedDensity a b I c k (scalarScalePrimitive a b c k x) =
    scalarSpeedDensity a b c k x
  have hs : 0 < s := scalarScaleDensity_pos a b c hk x
  have ha : 0 < a x := R.positive x (hSub hx)
  rw [abs_of_nonneg hs.le,scalarNaturalScaleSpeedDensity,R.scaleInverse_scale hc hk (hSub hx),
    scalarSpeedDensity]
  change s * (1 / (a x * s^2)) = 1 / (a x * s)
  field_simp [ha.ne',hs.ne']

theorem integrableOn_naturalScaleSpeedDensity_lower_of_fellerN_lt_top {c k q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hN : scalarFellerLowerN a b I c k q < ⊤) :
    IntegrableOn (scalarNaturalScaleSpeedDensity a b I c k)
      (scalarScalePrimitive a b c k '' (I ∩ Iic q)) :=
  (R.naturalScaleSpeedDensity_changeVariable hc hk (R.isOpen.measurableSet.inter measurableSet_Iic)
    inter_subset_left).mpr (R.integrableOn_speedDensity_lower_of_fellerN_lt_top hc hk hq hN)

theorem integrableOn_naturalScaleSpeedDensity_upper_of_fellerN_lt_top {c k q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hN : scalarFellerUpperN a b I c k q < ⊤) :
    IntegrableOn (scalarNaturalScaleSpeedDensity a b I c k)
      (scalarScalePrimitive a b c k '' (I ∩ Ici q)) :=
  (R.naturalScaleSpeedDensity_changeVariable hc hk (R.isOpen.measurableSet.inter measurableSet_Ici)
    inter_subset_left).mpr (R.integrableOn_speedDensity_upper_of_fellerN_lt_top hc hk hq hN)

end ScalarDiffusionRegularOn
end InterlacingDiffusions
