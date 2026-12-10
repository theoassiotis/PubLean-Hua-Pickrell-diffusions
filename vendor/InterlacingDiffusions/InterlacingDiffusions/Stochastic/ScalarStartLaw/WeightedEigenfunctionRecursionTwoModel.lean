module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.WeightedEigenfunctionRecursionLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularNormalizedFibreReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperDoobPaths

/-! Actual two-regular scalar data and its already proved ordinary
unequal normalizer eigenrelation, for Proposition 3.40. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
open Set Filter Matrix MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

structure TwoRegularWeightedRecursionModel (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (l u c : ℝ) where
  extension : ScalarTwoRegularExtension a b l u
  primal : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind extension
  regular : ScalarDiffusionRegularOn a b (Ioo l u)
  lower_lt_upper : l<u
  nulls : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N
  lipschitzConstant : ℝ≥0
  lipschitz : LipschitzOnWith lipschitzConstant b (Ioo l u)
  exhaustion : ScalarInteriorExhaustion (Ioo l u) c
  dual : LifetimeScalarKernelFamily extension.diffusion extension.dualDrift exhaustion hB ℱ hBa hind
  anchor_mem : c∈Ioo l u

namespace TwoRegularWeightedRecursionModel
variable {a b : ℝ → ℝ} {l u c : ℝ}
  (M : TwoRegularWeightedRecursionModel P B hB ℱ hBa hind a b l u c)

def density (t : ℝ≥0) : ℝ → ℝ → ℝ :=
  M.primal.twoRegularUpperScalarDensity M.lower_lt_upper M.nulls M.lipschitzConstant M.lipschitz M.regular t

def upper (n : ℕ) (t : ℝ≥0) : Kernel (interiorStrictChamber (Ioo l u) (n+2)) (interiorStrictChamber (Ioo l u) (n+2)) :=
  M.primal.actualTwoRegularInteriorUpperKernel (n := n) M.lower_lt_upper M.nulls
    M.lipschitzConstant M.lipschitz M.regular t

def lower (n : ℕ) (t : ℝ≥0) : Kernel (interiorStrictChamber (Ioo l u) (n+1)) (interiorStrictChamber (Ioo l u) (n+1)) :=
  actualFellerKMKernel (n := n+1) M.dual (dualInteriorRegular (E := M.extension)) M.nulls M.anchor_mem
    (one_div_pos.mpr (mul_pos (M.extension.regular.positive c (mem_univ c)) one_pos)) t

def normalizer (M : TwoRegularWeightedRecursionModel P B hB ℱ hBa hind a b l u c) (n : ℕ) (g : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) :
    interiorStrictChamber (Ioo l u) (n+2) → ℝ≥0∞ :=
  actualTwoRegularUnequalNormalizer a b l u c n g

theorem upper_finite (n : ℕ) (t : ℝ≥0) : IsFiniteKernel (M.upper n t) :=
  M.primal.actualTwoRegularInteriorUpperKernel_isFinite M.lower_lt_upper M.nulls
    M.lipschitzConstant M.lipschitz M.regular t

@[simp] theorem upper_zero (n : ℕ) : M.upper n 0=Kernel.id :=
  M.primal.actualTwoRegularInteriorUpperKernel_zero M.lower_lt_upper M.nulls
    M.lipschitzConstant M.lipschitz M.regular

theorem upper_density (n : ℕ) {t : ℝ≥0} (ht : 0<t) (x : interiorStrictChamber (Ioo l u) (n+2)) :
    (M.upper n t x).map Subtype.val=(volume.restrict (interiorStrictChamber (Ioo l u) (n+2))).withDensity
      (fun y => ENNReal.ofReal (determinantKernel (M.density t) x.val y)) := by
  rw [show M.upper n t=M.primal.actualTwoRegularInteriorUpperKernel (n := n) M.lower_lt_upper M.nulls
    M.lipschitzConstant M.lipschitz M.regular t from rfl,
    M.primal.map_actualTwoRegularInteriorUpperKernel_eq_ambient M.lower_lt_upper M.nulls
      M.lipschitzConstant M.lipschitz M.regular ht]
  exact M.primal.actualTwoRegularUpperAmbientKernel_apply M.lower_lt_upper M.nulls
    M.lipschitzConstant M.lipschitz M.regular ht x.val

theorem density_measurable (n : ℕ) {t : ℝ≥0} (ht : 0<t) (x : interiorStrictChamber (Ioo l u) (n+2)) :
    Measurable (fun y : Fin (n+2) → ℝ => ENNReal.ofReal (determinantKernel (n := n+2) (M.density t) x.val y)) := by
  have hd := M.primal.measurable_determinant_twoRegularUpperScalarDensity (m := n+2) M.lower_lt_upper M.nulls
    M.lipschitzConstant M.lipschitz M.regular ht
  have hp : Measurable (fun y : Fin (n+2) → ℝ => (x.val,y)) := measurable_const.prodMk measurable_id
  simpa only [density,Function.comp_def,Function.uncurry_apply_pair] using
    ENNReal.measurable_ofReal.comp (hd.comp hp)

theorem normalizer_measurable (n : ℕ) (g : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hg : Measurable g) :
    Measurable (M.normalizer n g) := measurable_actualTwoRegularUnequalNormalizer g hg

theorem normalizer_eigen (n : ℕ) (rate : ℝ) (g : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞)
    (hg : Measurable g) (he : ∀ t y, ∫⁻ y', g y' ∂M.lower n t y=fellerDoobEigenvalue rate t*g y)
    (t : ℝ≥0) (x : interiorStrictChamber (Ioo l u) (n+2)) :
    ∫⁻ x', M.normalizer n g x' ∂M.upper n t x=fellerDoobEigenvalue rate t*M.normalizer n g x :=
  M.primal.actualTwoRegularUnequalNormalizer_eigen M.lower_lt_upper M.nulls
    M.lipschitzConstant M.lipschitz M.regular M.dual M.anchor_mem rate g hg he t x

theorem normalizer_density (n : ℕ) (g : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hg : Measurable g) :
    ∃ gbar : (Fin (n+1) → ℝ) → ℝ≥0∞, Measurable gbar ∧
      (∀ y, gbar y.val=g y) ∧ ∀ x, M.normalizer n g x=
        ∫⁻ y in fibre x.val, ENNReal.ofReal (∏ i, scalarScaleDensity a b c 1 (y i))*gbar y :=
  actualTwoRegularUnequalNormalizer_eq_lintegral M.regular M.anchor_mem g hg

end TwoRegularWeightedRecursionModel
end InterlacingDiffusions.Stochastic.ScalarStartLaw
