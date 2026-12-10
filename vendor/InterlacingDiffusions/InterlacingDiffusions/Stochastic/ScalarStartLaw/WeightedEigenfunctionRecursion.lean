module

public import InterlacingDiffusions.Kernel.WeightedEigenfunctionRecursionDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerWeightedDoobIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinks

/-! Proposition 3.40 on actual scalar/Karlin–McGregor families. The
(physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2)))^h boundary conditions and its actual Doob law certificate remain explicit. -/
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

/-- The source determinant (44) on its actual strict interior chamber. -/
def weightedChamberEigenfunction {n : ℕ} {I : Set ℝ} (w : Fin n → ℝ → ℝ) (c : ℝ) :
    interiorStrictChamber I n → ℝ≥0∞ := fun y => ENNReal.ofReal (weightedDet w c y.val)

/-- The product of scalar h factors restored in (47). -/
def scalarChamberFactor {n : ℕ} {I : Set ℝ} (h : ℝ → ℝ) :
    interiorStrictChamber I n → ℝ≥0∞ := fun x => ∏ i, ENNReal.ofReal (h (x.val i))

theorem measurable_weightedChamberEigenfunction {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) {c : ℝ} (hc : c∈I)
    (w : Fin n → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I) :
    Measurable (weightedChamberEigenfunction (I := I) w c) := by
  have hf := weightedSystem_contDiffOn hI hIc hc w hw
  apply ENNReal.measurable_ofReal.comp
  apply Continuous.measurable
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j =>
    (hf j).continuousOn.comp_continuous ((continuous_apply i).comp continuous_subtype_val)
      (fun x => x.property.2 i)

theorem measurable_scalarChamberFactor {n : ℕ} {I : Set ℝ} (h : ℝ → ℝ)
    (hh : ContinuousOn h I) : Measurable (scalarChamberFactor (n := n) (I := I) h) := by
  apply Finset.measurable_fun_prod
  intro i hi
  exact ENNReal.measurable_ofReal.comp
    ((hh.comp_continuous ((continuous_apply i).comp continuous_subtype_val)
      (fun x => x.property.2 i)).measurable)

theorem scalarChamberFactor_positive_finite {n : ℕ} {I : Set ℝ} (h : ℝ → ℝ)
    (hpos : ∀ x∈I, 0<h x) (x : interiorStrictChamber I n) :
    0<scalarChamberFactor h x ∧ scalarChamberFactor h x<∞ := by
  constructor
  · exact CanonicallyOrderedAdd.prod_pos.mpr fun i _ => ENNReal.ofReal_pos.mpr (hpos _ (x.property.2 i))
  · exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b h : ℝ → ℝ} {I : Set ℝ} {c v k : ℝ} {E : ScalarInteriorExhaustion I c}
  (R : ScalarDiffusionRegularOn a b I) (hh : ContDiffOn ℝ 1 h I)
  (hpos : ∀ x∈I, 0<h x) (hc : c∈I) (hk : 0<k)
  {n : ℕ}

include R hh hpos hc hk in
/-- The actual transformed-family fibre normalizer has the literal
h⁻²s′ weight, in the compatible normalization k/h(c)². -/
theorem actual_hTransform_weightedNormalizer_eq
    (w : Fin n → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (x : (interiorStrictChamber I (n+1))) :
    kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (weightedChamberEigenfunction w c ∘ liveYProjection) x=
      weightedNormalizer (fun y => ENNReal.ofReal ((transformedDualSpeed h (scalarScaleDensity a b c k)) y))
        (fun y => ENNReal.ofReal (weightedDet w c y)) x.val := by
  have hwm := measurable_actualPhysicalDualSpeed (regular_scalarHTransformDrift R hh hpos) hc (k/(h c)^2)
  have hwf := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := (scalarHTransformDrift a b h)) (c := c) (k := (k/(h c)^2))
  have hg := measurable_weightedChamberEigenfunction R.isOpen R.ordConnected hc w hw
  obtain ⟨gbar,hgm,hga,hgInt⟩ := kernelNormalizer_physicalWeightedFibreKernel_Y ((regular_scalarHTransformDrift R hh hpos)).isOpen
    (isClosed_unequalInterlacing n) hwm hwf hg
  rw [hgInt x,restrict_physicalLiveYFibre_unequal_eq (regular_scalarHTransformDrift R hh hpos) x]
  apply lintegral_congr_ae
  filter_upwards [ae_mem_strictFibre_restrict_volume x.val] with y hy
  have hyF := strictFibre_subset_fibre x.val hy
  have hyI (i : Fin n) : y i∈I := R.ordConnected.out (x.property.2 i.castSucc)
    (x.property.2 i.succ) ⟨hyF.1 i,hyF.2 i⟩
  let y' : (interiorStrictChamber I n) := ⟨y,strictMono_of_mem_strictFibre x.property.1.monotone hy,hyI⟩
  have hgbar : gbar y=ENNReal.ofReal (weightedDet w c y) := hga y'
  rw [hgbar]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [actualPhysicalDualSpeed,indicator_of_mem (hyI i)]
  rw [scalarScaleDensity_hTransform R hh hpos hc (hyI i)]

include R hh hpos hc hk in
/-- The actual normalizer supplies the determinant (47), with precisely
the new weights (49)–(51), including the external h factors. -/
theorem actual_hTransform_weightedDet_eq
    (w : Fin n → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (hOld : ∀ y, StrictMono y → (∀ i, y i∈I) → 0<weightedDet w c y) (x : (interiorStrictChamber I (n+1))) :
    weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x=
      scalarChamberFactor h x*kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (weightedChamberEigenfunction w c ∘ liveYProjection) x := by
  have hm : ContinuousOn (transformedDualSpeed h (scalarScaleDensity a b c k)) I := (((regular_scalarHTransformDrift R hh hpos)).scaleDensity_continuousOn hc (k/(h c)^2)).congr
    (fun y hy => (scalarScaleDensity_hTransform R hh hpos (k := k) hc hy).symm)
  have hmpos (y : ℝ) (hy : y∈I) : 0≤(transformedDualSpeed h (scalarScaleDensity a b c k)) y := by
    rw [← scalarScaleDensity_hTransform R hh hpos hc hy]
    exact (scalarScaleDensity_pos a (scalarHTransformDrift a b h) c (div_pos hk (sq_pos_of_pos (hpos c hc))) y).le
  rw [actual_hTransform_weightedNormalizer_eq R hh hpos hc hk w hw x]
  exact weightedDet_recursion_normalizer R.isOpen R.ordConnected hc h (transformedDualSpeed h (scalarScaleDensity a b c k)) w
    (fun y hy => (hpos y hy).le) hm hmpos hw hOld x.val x.property.2 x.property.1.monotone

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Fh : LifetimeScalarKernelFamily a (scalarHTransformDrift a b h) E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-(scalarHTransformDrift a b h) z) E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
include R hh hpos hc hk F Fh G hNull in
/-- Source-facing Proposition 3.40. Equation (26) is the checked actual
intertwining, and the final eigenrelation is restored through the actual
Doob law of L^h. The transformed boundary hypotheses stay explicit. -/
theorem weightedEigenfunctionRecursion_of_actual_doob
    (hv : v∈I) (hLower : scalarFellerLowerSigma a (scalarHTransformDrift a b h) I c (k/(h c)^2) v=⊤)
    (hUpper : scalarFellerUpperSigma a (scalarHTransformDrift a b h) I c (k/(h c)^2) v=⊤)
    (w : Fin n → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (hOld : ∀ y, StrictMono y → (∀ i, y i∈I) → 0<weightedDet w c y)
    (rate : ℝ)
    (hEigen : ∀ t y, ∫⁻ y', weightedChamberEigenfunction w c y' ∂(actualFellerKMKernel (n := n) G (regular_scalarHTransformDrift R hh hpos).dual hNull hc (one_div_pos.mpr (mul_pos (R.positive c hc) (div_pos hk (sq_pos_of_pos (hpos c hc)))))) t y=
      fellerDoobEigenvalue rate t*weightedChamberEigenfunction w c y)
    (hN : ∀ x, 0<kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (weightedChamberEigenfunction w c ∘ liveYProjection) x ∧
      kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (weightedChamberEigenfunction w c ∘ liveYProjection) x<∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη : ∀ t, 0<η t ∧ η t<∞)
    (law : ∀ t,
      letI := actualFellerKMKernel_isFinite (n := n+1) F R hNull hc hk t
      DoobKernelLaw ((actualFellerKMKernel (n := n+1) F R hNull hc hk) t) ((actualFellerKMKernel (n := n+1) Fh (regular_scalarHTransformDrift R hh hpos) hNull hc (div_pos hk (sq_pos_of_pos (hpos c hc)))) t) ((η t)^(n+1)) (scalarChamberFactor h)) :
    (∀ x : (interiorStrictChamber I (n+1)), weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x=
      scalarChamberFactor h x*kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (weightedChamberEigenfunction w c ∘ liveYProjection) x) ∧
    (∀ t x, ∫⁻ x', weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x' ∂(actualFellerKMKernel (n := n+1) F R hNull hc hk) t x=
      ((η t)^(n+1)*fellerDoobEigenvalue rate t)*
        weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x) ∧
    ∀ x : (interiorStrictChamber I (n+1)), 0<weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x ∧
      weightedChamberEigenfunction (weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w) c x<∞ := by
  have hg := measurable_weightedChamberEigenfunction R.isOpen R.ordConnected hc w hw
  have hrepr := actual_hTransform_weightedDet_eq R hh hpos hc hk w hw hOld
  have hE := (actualFellerUnequalUpperNormalizer_semigroup Fh G (regular_scalarHTransformDrift R hh hpos) hNull hc (div_pos hk (sq_pos_of_pos (hpos c hc)))
    hv hLower hUpper rate (weightedChamberEigenfunction w c) hg hEigen hN).1
  letI := physicalWeightedFibreKernel_isSFinite ((regular_scalarHTransformDrift R hh hpos)).isOpen (isClosed_unequalInterlacing n)
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := (scalarHTransformDrift a b h)) (c := c) (k := (k/(h c)^2)))
  have hNm := measurable_kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (hg.comp measurable_liveYProjection)
  refine ⟨hrepr,?_,?_⟩
  · intro t x
    letI := actualFellerKMKernel_isFinite (n := n+1) F R hNull hc hk t
    have he := eigen_mul_of_doobKernelLaw ((actualFellerKMKernel (n := n+1) F R hNull hc hk) t) ((actualFellerKMKernel (n := n+1) Fh (regular_scalarHTransformDrift R hh hpos) hNull hc (div_pos hk (sq_pos_of_pos (hpos c hc)))) t) ((η t)^(n+1)) (fellerDoobEigenvalue rate t)
      (scalarChamberFactor h) (kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) (actualPhysicalDualSpeed I a (scalarHTransformDrift a b h) c (k/(h c)^2))) (weightedChamberEigenfunction w c ∘ liveYProjection))
      (measurable_scalarChamberFactor h hh.continuousOn) hNm (scalarChamberFactor_positive_finite h hpos)
      ⟨ENNReal.pow_pos (hη t).1 _,ENNReal.pow_lt_top (hη t).2⟩ (law t) (hE t) x
    simpa only [← hrepr] using he
  · intro x
    rw [hrepr x]
    exact ⟨ENNReal.mul_pos (scalarChamberFactor_positive_finite h hpos x).1.ne' (hN x).1.ne',
      ENNReal.mul_lt_top (scalarChamberFactor_positive_finite h hpos x).2 (hN x).2⟩

end Actual
end InterlacingDiffusions.Stochastic.ScalarStartLaw
