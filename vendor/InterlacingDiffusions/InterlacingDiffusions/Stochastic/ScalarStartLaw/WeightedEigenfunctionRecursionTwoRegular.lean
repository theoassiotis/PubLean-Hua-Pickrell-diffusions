module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.WeightedEigenfunctionRecursionTwoModel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.WeightedEigenfunctionRecursionTransfer

/-! Proposition 3.40 for ordinary unequal two-regular reflecting kernels.
The explicit scale factor preserves an arbitrary original normalization k. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b h : ℝ → ℝ} {l u c k : ℝ}
  (M : TwoRegularWeightedRecursionModel P B hB ℱ hBa hind a b l u c)
  (N : TwoRegularWeightedRecursionModel P B hB ℱ hBa hind a (scalarHTransformDrift a b h) l u c)
  (hh : ContDiffOn ℝ 1 h (Ioo l u)) (hpos : ∀ x∈Ioo l u, 0<h x) (hk : 0<k) {n : ℕ}

include M N hh hpos hk in
theorem twoRegular_recursion_normalizer_eq
    (w : Fin (n+1) → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-i.val : ℕ) (w i) (Ioo l u))
    (x : interiorStrictChamber (Ioo l u) (n+2)) :
    weightedNormalizer (fun y => ENNReal.ofReal (transformedDualSpeed h (scalarScaleDensity a b c k) y))
      (fun y => ENNReal.ofReal (weightedDet w c y)) x.val=
      (ENNReal.ofReal (k/(h c)^2))^(n+1)*N.normalizer n (weightedChamberEigenfunction w c) x := by
  have hg := measurable_weightedChamberEigenfunction M.regular.isOpen M.regular.ordConnected M.anchor_mem w
    (by simpa only [Nat.add_sub_cancel] using hw)
  obtain ⟨gbar,hgm,hga,hInt⟩ := N.normalizer_density n (weightedChamberEigenfunction w c) hg
  have hδ : 0<k/(h c)^2 := div_pos hk (sq_pos_of_pos (hpos c M.anchor_mem))
  have heq (y : ℝ) (hy : y∈Ioo l u) : transformedDualSpeed h (scalarScaleDensity a b c k) y=
      (k/(h c)^2)*scalarScaleDensity a (scalarHTransformDrift a b h) c 1 y := by
    rw [← scalarScaleDensity_hTransform M.regular hh hpos M.anchor_mem hy]
    unfold scalarScaleDensity
    ring
  calc
    _ = ∫⁻ y in fibre x.val, (ENNReal.ofReal (k/(h c)^2))^(n+1)*
        (ENNReal.ofReal (∏ i, scalarScaleDensity a (scalarHTransformDrift a b h) c 1 (y i))*gbar y) := by
      apply lintegral_congr_ae
      filter_upwards [ae_mem_strictFibre_restrict_volume x.val] with y hy
      have hyF := strictFibre_subset_fibre x.val hy
      have hyI (i : Fin (n+1)) : y i∈Ioo l u := M.regular.ordConnected.out (x.property.2 i.castSucc)
        (x.property.2 i.succ) ⟨hyF.1 i,hyF.2 i⟩
      let y' : interiorStrictChamber (Ioo l u) (n+1) :=
        ⟨y,strictMono_of_mem_strictFibre x.property.1.monotone hy,hyI⟩
      have hgbar : gbar y=ENNReal.ofReal (weightedDet w c y) := hga y'
      have hp : (∏ i, ENNReal.ofReal (transformedDualSpeed h (scalarScaleDensity a b c k) (y i)))=
          (ENNReal.ofReal (k/(h c)^2))^(n+1)*
            ENNReal.ofReal (∏ i, scalarScaleDensity a (scalarHTransformDrift a b h) c 1 (y i)) := by
        simp_rw [heq _ (hyI _),ENNReal.ofReal_mul hδ.le]
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
          ENNReal.ofReal_prod_of_nonneg (fun i _ => (scalarScaleDensity_pos a _ c one_pos (y i)).le)]
      change (∏ i, ENNReal.ofReal (transformedDualSpeed h (scalarScaleDensity a b c k) (y i)))*
        ENNReal.ofReal (weightedDet w c y)=_
      rw [hp,hgbar]
      ac_rfl
    _ = (ENNReal.ofReal (k/(h c)^2))^(n+1)*
        ∫⁻ y in fibre x.val, ENNReal.ofReal (∏ i, scalarScaleDensity a (scalarHTransformDrift a b h) c 1 (y i))*gbar y :=
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    _ = _ := by rw [← hInt x]

include M N hh hpos hk in
/-- Actual two-regular reflecting transfer. The fixed transformed scale
constant 1 is converted explicitly to the source's h⁻²s′ normalization. -/
theorem weightedEigenfunctionRecursion_twoRegular
    (w : Fin (n+1) → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ (n-i.val : ℕ) (w i) (Ioo l u))
    (hOld : ∀ y, StrictMono y → (∀ i, y i∈Ioo l u) → 0<weightedDet w c y)
    (rate : ℝ) (hEigen : ∀ t y, ∫⁻ y', weightedChamberEigenfunction w c y' ∂N.lower n t y=
      fellerDoobEigenvalue rate t*weightedChamberEigenfunction w c y)
    (hNorm : ∀ x, 0<N.normalizer n (weightedChamberEigenfunction w c) x ∧
      N.normalizer n (weightedChamberEigenfunction w c) x<∞)
    (η : ℝ≥0 → ℝ) (law : ScalarDoobDensityLaw (Ioo l u) M.density N.density η h) :
    let updated := weightedRecursionWeights h (transformedDualSpeed h (scalarScaleDensity a b c k)) w
    (∀ x : interiorStrictChamber (Ioo l u) (n+2), weightedChamberEigenfunction updated c x=
      (ENNReal.ofReal (k/(h c)^2))^(n+1)*
        (scalarChamberFactor h x*N.normalizer n (weightedChamberEigenfunction w c) x)) ∧
    (∀ t x, ∫⁻ x', weightedChamberEigenfunction updated c x' ∂M.upper n t x=
      ((ENNReal.ofReal (η t))^(n+2)*fellerDoobEigenvalue rate t)*weightedChamberEigenfunction updated c x) ∧
    ∀ x : interiorStrictChamber (Ioo l u) (n+2), 0<weightedChamberEigenfunction updated c x ∧
      weightedChamberEigenfunction updated c x<∞ := by
  intro updated
  have hg := measurable_weightedChamberEigenfunction M.regular.isOpen M.regular.ordConnected M.anchor_mem w
    (by simpa only [Nat.add_sub_cancel] using hw)
  have hm : ContinuousOn (transformedDualSpeed h (scalarScaleDensity a b c k)) (Ioo l u) :=
    ((regular_scalarHTransformDrift M.regular hh hpos).scaleDensity_continuousOn M.anchor_mem (k/(h c)^2)).congr
      (fun y hy => (scalarScaleDensity_hTransform M.regular hh hpos (k := k) M.anchor_mem hy).symm)
  have hδ : 0<k/(h c)^2 := div_pos hk (sq_pos_of_pos (hpos c M.anchor_mem))
  have hmpos (y : ℝ) (hy : y∈Ioo l u) : 0≤transformedDualSpeed h (scalarScaleDensity a b c k) y := by
    rw [← scalarScaleDensity_hTransform M.regular hh hpos M.anchor_mem hy]
    exact (scalarScaleDensity_pos _ _ _ hδ y).le
  have hr (x : interiorStrictChamber (Ioo l u) (n+2)) : weightedChamberEigenfunction updated c x=
      (ENNReal.ofReal (k/(h c)^2))^(n+1)*(scalarChamberFactor h x*N.normalizer n (weightedChamberEigenfunction w c) x) := by
    have hd := weightedDet_recursion_normalizer M.regular.isOpen M.regular.ordConnected M.anchor_mem h _ w
      (fun y hy => (hpos y hy).le) hm hmpos (by simpa only [Nat.add_sub_cancel] using hw) hOld
      x.val x.property.2 x.property.1.monotone
    rw [twoRegular_recursion_normalizer_eq M N hh hpos hk w hw x] at hd
    change weightedChamberEigenfunction updated c x=_ at hd
    exact hd.trans (by ac_rfl)
  have hRet (t : ℝ≥0) := by
    letI := M.upper_finite n t
    exact eigenfunctionRecursion_transfer (M.upper n t) (N.upper n t)
      ((ENNReal.ofReal (η t))^(n+2)) (fellerDoobEigenvalue rate t) ((ENNReal.ofReal (k/(h c)^2))^(n+1))
      (scalarChamberFactor h) (N.normalizer n (weightedChamberEigenfunction w c))
      (weightedChamberEigenfunction updated c) (measurable_scalarChamberFactor h hh.continuousOn)
      (N.normalizer_measurable n _ hg) (scalarChamberFactor_positive_finite h hpos) hNorm
      ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (law.eigenvalue_positive t)) _,ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
      ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hδ) _,ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩ hr
      (doobKernelLaw_rows_of_scalarDensity M.regular.isOpen (M.upper n) (N.upper n) (M.upper_finite n)
        (M.upper_zero n) (N.upper_zero n) M.density N.density
        (fun t ht x => M.density_measurable n ht x) (fun t ht x => M.upper_density n ht x)
        (fun t ht x => N.upper_density n ht x) h hh.continuousOn hpos η law t)
      (N.normalizer_eigen n rate _ hg hEigen t)
  exact ⟨hr,fun t => (hRet t).1,(hRet 0).2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
