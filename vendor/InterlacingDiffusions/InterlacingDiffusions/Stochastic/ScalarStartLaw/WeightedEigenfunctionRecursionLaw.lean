module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.WeightedEigenfunctionRecursion
public import InterlacingDiffusions.Kernel.WeightedEigenfunctionRecursionDensity

/-! The literal scalar density definition of L^h supplies the row Doob
law certificate used by the actual Proposition 3.40 recursion. -/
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

/-- The defining scalar density law of an h-transformed semigroup.
Generator regularity and endpoint hypotheses are supplied separately. -/
structure ScalarDoobDensityLaw (I : Set ℝ) (p ph : ℝ≥0 → ℝ → ℝ → ℝ)
    (η : ℝ≥0 → ℝ) (h : ℝ → ℝ) : Prop where
  eigenvalue_zero : η 0=1
  eigenvalue_positive : ∀ t, 0<η t
  density_eq : ∀ t, 0<t → ∀ x∈I, ∀ y∈I,
    ph t x y=(η t)⁻¹*h y/h x*p t x y

section Law
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b bh h : ℝ → ℝ} {I : Set ℝ} {c k kh : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Fh : LifetimeScalarKernelFamily a bh E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (Rh : ScalarDiffusionRegularOn a bh I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c∈I) (hk : 0<k) (hkh : 0<kh)
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "ph" => actualLifetimeRegularDensity Fh Rh hNull hc hkh

/-- Determinant scaling and the actual density measures derive the
KM Doob law in every dimension from its defining scalar density law. -/
theorem actualKM_doobKernelLaw_of_scalarDensity
    (hh : ContinuousOn h I) (hpos : ∀ x∈I, 0<h x)
    (η : ℝ≥0 → ℝ) (law : ScalarDoobDensityLaw I p ph η h) (n : ℕ) (t : ℝ≥0) :
    letI := actualFellerKMKernel_isFinite (n := n) F R hNull hc hk t
    DoobKernelLaw (actualFellerKMKernel (n := n) F R hNull hc hk t)
      (actualFellerKMKernel (n := n) Fh Rh hNull hc hkh t)
      ((ENNReal.ofReal (η t))^n) (scalarChamberFactor h) := by
  letI := actualFellerKMKernel_isFinite (n := n) F R hNull hc hk t
  have hmH := measurable_scalarChamberFactor (n := n) h hh
  have hpf := scalarChamberFactor_positive_finite (n := n) h hpos
  by_cases ht : t=0
  · subst t
    refine ⟨?_⟩
    simp only [actualFellerKMKernel_zero,law.eigenvalue_zero,ENNReal.ofReal_one,one_pow]
    exact (hTransform_id hmH hpf).symm
  have ht' : 0<t := pos_iff_ne_zero.mpr ht
  let X := interiorStrictChamber I n
  let d (x : X) (y : Fin n → ℝ) := ENNReal.ofReal (determinantKernel (p t) x.val y)
  let dh (x : X) (y : Fin n → ℝ) := ENNReal.ofReal (determinantKernel (ph t) x.val y)
  apply doobKernelLaw_of_subtype_density (isOpen_interiorStrictChamber R.isOpen n).measurableSet
    (volume.restrict X) (ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen n).measurableSet)
    _ _ _ _ hmH d dh
    (fun x => (actualFellerKMKernel_map_physicalDensity F R hNull hc hk ht' x).1)
    (fun x => (actualFellerKMKernel_map_physicalDensity F R hNull hc hk ht' x).2)
    (fun x => (actualFellerKMKernel_map_physicalDensity Fh Rh hNull hc hkh ht' x).2)
  intro x y
  have he : Matrix.of (fun i j => ph t (x.val i) (y.val j))=
      Matrix.of (fun i j => (η t)⁻¹*h (y.val j)/h (x.val i)*p t (x.val i) (y.val j)) := by
    ext i j
    exact law.density_eq t ht' _ (x.property.2 i) _ (y.property.2 j)
  change ENNReal.ofReal (Matrix.of (fun i j => ph t (x.val i) (y.val j))).det=_
  rw [he]
  exact ofReal_determinant_scalarDoob (p t) h (η t) (law.eigenvalue_positive t) x.val y.val
    (fun i => hpos _ (x.property.2 i)) (fun j => hpos _ (y.property.2 j))

end Law
section SourceRecursion
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b h : ℝ → ℝ} {I : Set ℝ} {c v k : ℝ} {E : ScalarInteriorExhaustion I c}
  (R : ScalarDiffusionRegularOn a b I) (hh : ContDiffOn ℝ 1 h I)
  (hpos : ∀ x∈I, 0<h x) (hc : c∈I) (hk : 0<k)
  {n : ℕ}

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Fh : LifetimeScalarKernelFamily a (scalarHTransformDrift a b h) E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-(scalarHTransformDrift a b h) z) E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
include R hh hpos hc hk F Fh G hNull in
/-- Source-facing Proposition 3.40. Equation (26) is the checked actual
intertwining, and the final eigenrelation is restored through the actual
Doob law of L^h. The transformed boundary hypotheses stay explicit. -/
theorem weightedEigenfunctionRecursion_of_scalar_doob_density
    (hv : v∈I) (hLower : scalarFellerLowerSigma a (scalarHTransformDrift a b h) I c (k/(h c)^2) v=⊤)
    (hUpper : scalarFellerUpperSigma a (scalarHTransformDrift a b h) I c (k/(h c)^2) v=⊤)
    (w : Fin n → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (hOld : ∀ y, StrictMono y → (∀ i, y i∈I) → 0<weightedDet w c y)
    (rate : ℝ)
    (hEigen : ∀ t y, ∫⁻ y', weightedChamberEigenfunction w c y' ∂(actualFellerKMKernel (n := n) G (regular_scalarHTransformDrift R hh hpos).dual hNull hc (one_div_pos.mpr (mul_pos (R.positive c hc) (div_pos hk (sq_pos_of_pos (hpos c hc)))))) t y=
      fellerDoobEigenvalue rate t*weightedChamberEigenfunction w c y)
    (hN : ∀ x, 0<kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (weightedChamberEigenfunction w c ∘ liveYProjection) x ∧
      kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (weightedChamberEigenfunction w c ∘ liveYProjection) x<∞)
    (η : ℝ≥0 → ℝ)
    (law : ScalarDoobDensityLaw I (actualLifetimeRegularDensity F R hNull hc hk)
      (actualLifetimeRegularDensity Fh (regular_scalarHTransformDrift R hh hpos) hNull hc
        (div_pos hk (sq_pos_of_pos (hpos c hc)))) η h) :
    (∀ x : (interiorStrictChamber I (n+1)), weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x=
      scalarChamberFactor h x*kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (weightedChamberEigenfunction w c ∘ liveYProjection) x) ∧
    (∀ t x, ∫⁻ x', weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x' ∂(actualFellerKMKernel (n := n+1) F R hNull hc hk) t x=
      ((ENNReal.ofReal (η t))^(n+1)*fellerDoobEigenvalue rate t)*
        weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x) ∧
    ∀ x : (interiorStrictChamber I (n+1)), 0<weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x ∧
      weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x<∞ := by
  exact weightedEigenfunctionRecursion_of_actual_doob R hh hpos hc hk F Fh G hNull
    hv hLower hUpper w hw hOld rate hEigen hN (fun t => ENNReal.ofReal (η t))
    (fun t => ⟨ENNReal.ofReal_pos.mpr (law.eigenvalue_positive t),ENNReal.ofReal_lt_top⟩)
    (fun t => actualKM_doobKernelLaw_of_scalarDensity F Fh R
      (regular_scalarHTransformDrift R hh hpos) hNull hc hk (div_pos hk (sq_pos_of_pos (hpos c hc)))
      hh.continuousOn hpos η law (n+1) t)

end SourceRecursion
end InterlacingDiffusions.Stochastic.ScalarStartLaw
