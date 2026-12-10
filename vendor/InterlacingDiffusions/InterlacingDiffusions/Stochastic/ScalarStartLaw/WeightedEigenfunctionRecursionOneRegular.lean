module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.WeightedEigenfunctionRecursionOneModel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.WeightedEigenfunctionRecursionTransfer

/-! Proposition 3.40 for both ordinary unequal one-regular orientations,
using the actual reflected upper kernels and their actual normalizer eigenrelation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b h : ℝ → ℝ} {I : Set ℝ} {c k : ℝ}
  (M : OneRegularWeightedRecursionModel P B hB ℱ hBa hind a b I c k)
  (N : OneRegularWeightedRecursionModel P B hB ℱ hBa hind a (scalarHTransformDrift a b h) I c (k/(h c)^2))
  (hh : ContDiffOn ℝ 1 h I) (hpos : ∀ x∈I, 0<h x) {n : ℕ}

include M N hh hpos in
theorem oneRegular_recursion_normalizer_eq
    (w : Fin (n+1) → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-i.val : ℕ) (w i) I)
    (x : interiorStrictChamber I (n+2)) :
    N.normalizer n (weightedChamberEigenfunction w c) x=
      weightedNormalizer (fun y => ENNReal.ofReal (transformedDualSpeed h (scalarScaleDensity a b c k) y))
        (fun y => ENNReal.ofReal (weightedDet w c y)) x.val := by
  have hg := measurable_weightedChamberEigenfunction M.regular.isOpen M.regular.ordConnected M.anchor_mem w
    (by simpa only [Nat.add_sub_cancel] using hw)
  obtain ⟨gbar,hgm,hga,hInt⟩ := N.normalizer_density n (weightedChamberEigenfunction w c) hg
  rw [hInt x]
  apply lintegral_congr_ae
  filter_upwards [ae_mem_strictFibre_restrict_volume x.val] with y hy
  have hyF := strictFibre_subset_fibre x.val hy
  have hyI (i : Fin (n+1)) : y i∈I := M.regular.ordConnected.out (x.property.2 i.castSucc)
    (x.property.2 i.succ) ⟨hyF.1 i,hyF.2 i⟩
  let y' : interiorStrictChamber I (n+1) := ⟨y,strictMono_of_mem_strictFibre x.property.1.monotone hy,hyI⟩
  have hgbar : gbar y=ENNReal.ofReal (weightedDet w c y) := hga y'
  rw [hgbar]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [actualPhysicalDualSpeed,indicator_of_mem (hyI i)]
  rw [scalarScaleDensity_hTransform M.regular hh hpos M.anchor_mem (hyI i)]

include M N hh hpos in
/-- Actual one-regular source transfer. The model records contain only
scalar-family/source data. In particular no upper eigenrelation is supplied. -/
theorem weightedEigenfunctionRecursion_oneRegular
    (w : Fin (n+1) → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-i.val : ℕ) (w i) I)
    (hOld : ∀ y, StrictMono y → (∀ i, y i∈I) → 0<weightedDet w c y)
    (rate : ℝ) (hEigen : ∀ t y, ∫⁻ y', weightedChamberEigenfunction w c y' ∂N.lower n t y=
      fellerDoobEigenvalue rate t*weightedChamberEigenfunction w c y)
    (hNorm : ∀ x, 0<N.normalizer n (weightedChamberEigenfunction w c) x ∧
      N.normalizer n (weightedChamberEigenfunction w c) x<∞)
    (η : ℝ≥0 → ℝ) (law : ScalarDoobDensityLaw I M.density N.density η h) :
    let updated := weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w
    (∀ x : interiorStrictChamber I (n+2), weightedChamberEigenfunction updated c x=
      scalarChamberFactor h x*N.normalizer n (weightedChamberEigenfunction w c) x) ∧
    (∀ t x, ∫⁻ x', weightedChamberEigenfunction updated c x' ∂M.upper n t x=
      ((ENNReal.ofReal (η t))^(n+2)*fellerDoobEigenvalue rate t)*weightedChamberEigenfunction updated c x) ∧
    ∀ x : interiorStrictChamber I (n+2), 0<weightedChamberEigenfunction updated c x ∧
      weightedChamberEigenfunction updated c x<∞ := by
  intro updated
  have hg := measurable_weightedChamberEigenfunction M.regular.isOpen M.regular.ordConnected M.anchor_mem w
    (by simpa only [Nat.add_sub_cancel] using hw)
  have hm : ContinuousOn (transformedDualSpeed h (scalarScaleDensity a b c k)) I :=
    ((regular_scalarHTransformDrift M.regular hh hpos).scaleDensity_continuousOn M.anchor_mem (k/(h c)^2)).congr
      (fun y hy => (scalarScaleDensity_hTransform M.regular hh hpos (k := k) M.anchor_mem hy).symm)
  have hmpos (y : ℝ) (hy : y∈I) : 0≤transformedDualSpeed h (scalarScaleDensity a b c k) y := by
    rw [← scalarScaleDensity_hTransform M.regular hh hpos M.anchor_mem hy]
    exact (scalarScaleDensity_pos _ _ _ N.scale_positive y).le
  have hr (x : interiorStrictChamber I (n+2)) : weightedChamberEigenfunction updated c x=
      scalarChamberFactor h x*N.normalizer n (weightedChamberEigenfunction w c) x := by
    rw [oneRegular_recursion_normalizer_eq M N hh hpos w hw x]
    exact weightedDet_recursion_normalizer M.regular.isOpen M.regular.ordConnected M.anchor_mem h _ w
      (fun y hy => (hpos y hy).le) hm hmpos (by simpa only [Nat.add_sub_cancel] using hw) hOld
      x.val x.property.2 x.property.1.monotone
  have hRet (t : ℝ≥0) := by
    letI := M.upper_finite n t
    exact eigenfunctionRecursion_transfer (M.upper n t) (N.upper n t)
      ((ENNReal.ofReal (η t))^(n+2)) (fellerDoobEigenvalue rate t) 1
      (scalarChamberFactor h) (N.normalizer n (weightedChamberEigenfunction w c))
      (weightedChamberEigenfunction updated c) (measurable_scalarChamberFactor h hh.continuousOn)
      (N.normalizer_measurable n _ hg) (scalarChamberFactor_positive_finite h hpos) hNorm
      ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (law.eigenvalue_positive t)) _,ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
      ⟨zero_lt_one,ENNReal.one_lt_top⟩ (fun x => by rw [one_mul]; exact hr x)
      (doobKernelLaw_rows_of_scalarDensity M.regular.isOpen (M.upper n) (N.upper n) (M.upper_finite n)
        (M.upper_zero n) (N.upper_zero n) M.density N.density
        (fun t ht x => M.density_measurable n ht x) (fun t ht x => M.upper_density n ht x)
        (fun t ht x => N.upper_density n ht x) h hh.continuousOn hpos η law t)
      (N.normalizer_eigen n rate _ hg hEigen t)
  exact ⟨hr,fun t => (hRet t).1,(hRet 0).2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
