module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.WeightedEigenfunctionRecursionLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedActual

/-! Actual one-regular scalar data for Proposition 3.40. Both orientations
are kept by Bool; no upper eigenfunction or supplied row law is a field. -/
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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

structure OneRegularWeightedRecursionModel (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (I : Set ℝ) (c k : ℝ) where
  isLower : Bool
  wall : ℝ
  exhaustion : ScalarOneWallExhaustion I isLower wall
  interiorExhaustion : ScalarInteriorExhaustion I c
  primal : OneWallLifetimeKernelFamily a b exhaustion hB ℱ hBa hind
  dual : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) interiorExhaustion hB ℱ hBa hind
  regular : ScalarDiffusionRegularOn a b I
  endpoint : ScalarRegularEndpointLimits a b I wall
  nulls : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N
  anchor_mem : c∈I
  scale_positive : 0<k
  lipschitzConstant : ℝ≥0
  lipschitz : LipschitzOnWith lipschitzConstant b I
  modulus : ℝ → ℝ
  modulus_data : YWModulusData modulus
  noise_bound : ∀ x∈I, ∀ y∈I, x≠y → (Real.sqrt (a x)-Real.sqrt (a y))^2≤modulus |x-y|
  q : I
  u : I
  v : I
  u_lt_v : u.val<v.val
  inaccessible : if isLower then scalarFellerUpperSigma a b I c k q.val=⊤
    else scalarFellerLowerSigma a b I c k q.val=⊤

namespace OneRegularWeightedRecursionModel
variable {a b : ℝ → ℝ} {I : Set ℝ} {c k : ℝ}
  (M : OneRegularWeightedRecursionModel P B hB ℱ hBa hind a b I c k)

def density (t : ℝ≥0) : ℝ → ℝ → ℝ :=
  M.primal.upperScalarDensity M.dual M.regular M.endpoint M.nulls M.anchor_mem M.scale_positive
    M.lipschitzConstant M.lipschitz M.modulus_data M.noise_bound M.u M.v t

def upper (n : ℕ) (t : ℝ≥0) : Kernel (interiorStrictChamber I (n+2)) (interiorStrictChamber I (n+2)) :=
  regularInteriorUpperKernel M.regular.isOpen (M.primal.actualOneWallUpperKernel (m := n+2)
    M.dual M.regular M.endpoint M.nulls M.anchor_mem M.scale_positive M.lipschitzConstant M.lipschitz
      M.modulus_data M.noise_bound M.u M.v t)

def lower (n : ℕ) (t : ℝ≥0) : Kernel (interiorStrictChamber I (n+1)) (interiorStrictChamber I (n+1)) :=
  actualFellerKMKernel (n := n+1) M.dual M.regular.dual M.nulls M.anchor_mem
    (one_div_pos.mpr (mul_pos (M.regular.positive c M.anchor_mem) M.scale_positive)) t

def normalizer (n : ℕ) (g : interiorStrictChamber I (n+1) → ℝ≥0∞) :
    interiorStrictChamber I (n+2) → ℝ≥0∞ :=
  actualOneWallUnequalNormalizer (wall := M.wall) (a := a) (b := b)
    (c := c) (k := k) (n := n) M.regular.isOpen g

theorem upper_finite (n : ℕ) (t : ℝ≥0) : IsFiniteKernel (M.upper n t) := by
  letI := M.primal.actualOneWallUnequalUpperKernel_isFinite (n := n) M.dual M.regular M.endpoint
    M.nulls M.anchor_mem M.scale_positive M.lipschitzConstant M.lipschitz M.modulus_data M.noise_bound
    M.q M.u M.v M.u_lt_v M.inaccessible t
  exact regularInteriorUpperKernel_isFinite _ _

@[simp] theorem upper_zero (n : ℕ) : M.upper n 0=Kernel.id := by
  unfold upper regularInteriorUpperKernel
  rw [M.primal.actualOneWallUpperKernel_zero M.dual M.regular M.endpoint M.nulls M.anchor_mem
    M.scale_positive M.lipschitzConstant M.lipschitz M.modulus_data M.noise_bound M.u M.v,
    kernelOnEmbeddedCarrier_id]

theorem upper_density (n : ℕ) {t : ℝ≥0} (ht : 0<t) (x : interiorStrictChamber I (n+2)) :
    (M.upper n t x).map Subtype.val=(volume.restrict (interiorStrictChamber I (n+2))).withDensity
      (fun y => ENNReal.ofReal (determinantKernel (M.density t) x.val y)) := by
  let K := M.primal.actualOneWallUpperKernel (m := n+2) M.dual M.regular M.endpoint M.nulls
    M.anchor_mem M.scale_positive M.lipschitzConstant M.lipschitz M.modulus_data M.noise_bound M.u M.v t
  let i := regularInteriorUpperInclusion (I := I) (wall := M.wall) (m := n+2)
  have hi := measurableEmbedding_regularInteriorUpperInclusion (I := I) (wall := M.wall) (m := n+2) M.regular.isOpen
  have hrow := M.primal.map_actualOneWallUpperKernel_pos (m := n+2) M.dual M.regular M.endpoint M.nulls
    M.anchor_mem M.scale_positive M.lipschitzConstant M.lipschitz M.modulus_data M.noise_bound
    M.u M.v M.q M.u_lt_v (Or.inl M.inaccessible) ht (i x)
  have hs := ae_regularInteriorUpperInclusion_of_density M.regular.isOpen K (i x) _ hrow
  change Measure.map ((Subtype.val : interiorStrictChamber (insert M.wall I) (n+2) → Fin (n+2) → ℝ) ∘ i)
    (kernelOnEmbeddedCarrier hi K x)=_
  rw [← Measure.map_map measurable_subtype_coe hi.measurable,map_kernelOnEmbeddedCarrier hi K x hs]
  exact (M.primal.map_actualOneWallUpperKernel_eq_ambient M.dual M.regular M.endpoint M.nulls
    M.anchor_mem M.scale_positive M.lipschitzConstant M.lipschitz M.modulus_data M.noise_bound
    M.u M.v M.q M.u_lt_v (Or.inl M.inaccessible) ht (i x)).trans
    (M.primal.actualOneWallUpperAmbientKernel_apply M.dual M.regular M.endpoint M.nulls
      M.anchor_mem M.scale_positive M.lipschitzConstant M.lipschitz M.modulus_data M.noise_bound
      M.u M.v M.q M.u_lt_v (Or.inl M.inaccessible) ht x.val)

theorem density_measurable (n : ℕ) {t : ℝ≥0} (ht : 0<t) (x : interiorStrictChamber I (n+2)) :
    Measurable (fun y : Fin (n+2) → ℝ => ENNReal.ofReal (determinantKernel (n := n+2) (M.density t) x.val y)) := by
  have hd := M.primal.measurable_determinant_upperScalarDensity (m := n+2) M.dual M.regular M.endpoint M.nulls
    M.anchor_mem M.scale_positive M.lipschitzConstant M.lipschitz M.modulus_data M.noise_bound
    M.u M.v M.q M.u_lt_v (Or.inl M.inaccessible) ht
  have hp : Measurable (fun y : Fin (n+2) → ℝ => (x.val,y)) := measurable_const.prodMk measurable_id
  exact ENNReal.measurable_ofReal.comp (hd.comp hp)

theorem normalizer_measurable (n : ℕ) (g : interiorStrictChamber I (n+1) → ℝ≥0∞) (hg : Measurable g) :
    Measurable (M.normalizer n g) :=
  measurable_actualOneWallUnequalNormalizer M.regular.isOpen g hg

theorem normalizer_eigen (n : ℕ) (rate : ℝ) (g : interiorStrictChamber I (n+1) → ℝ≥0∞)
    (hg : Measurable g) (he : ∀ t y, ∫⁻ y', g y' ∂M.lower n t y=fellerDoobEigenvalue rate t*g y)
    (t : ℝ≥0) (x : interiorStrictChamber I (n+2)) :
    ∫⁻ x', M.normalizer n g x' ∂M.upper n t x=fellerDoobEigenvalue rate t*M.normalizer n g x :=
  M.primal.actualOneWallUnequalUpperKernel_normalizer_eigen M.dual M.regular M.endpoint M.nulls
    M.anchor_mem M.scale_positive M.lipschitzConstant M.lipschitz M.modulus_data M.noise_bound
    M.q M.u M.v M.u_lt_v M.inaccessible rate g hg he t x

theorem normalizer_density (n : ℕ) (g : interiorStrictChamber I (n+1) → ℝ≥0∞) (hg : Measurable g) :
    ∃ gbar : (Fin (n+1) → ℝ) → ℝ≥0∞, Measurable gbar ∧
      (∀ y, gbar y.val=g y) ∧ ∀ x, M.normalizer n g x=
        ∫⁻ y in fibre x.val, (∏ i, actualPhysicalDualSpeed I a b c k (y i))*gbar y :=
  OneWallLifetimeKernelFamily.actualOneWallUnequalNormalizer_eq_lintegral
    (W := M.exhaustion) M.regular M.endpoint M.anchor_mem g hg

end OneRegularWeightedRecursionModel
end InterlacingDiffusions.Stochastic.ScalarStartLaw
