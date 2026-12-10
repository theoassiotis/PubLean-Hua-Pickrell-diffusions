module

public import InterlacingDiffusions.Kernel.ConfluentDoobDeterminantMeasurable
public import InterlacingDiffusions.Kernel.LampertiChamberJacobian
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob

/-! The positive-time strict Doob determinant is the h-transform of the
actual collision-killed chamber law. -/

@[expose] public section
noncomputable section

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A positive-time ambient determinant readout determines the literal
density on the interior observation subtype. -/
theorem interiorMeasure_eq_withDensity_of_map {I : Set ℝ} (hI : IsOpen I) {n : ℕ}
    (K : Measure (interiorStrictChamber I n)) (f : (Fin n → ℝ) → ℝ≥0∞)
    (hK : K.map Subtype.val = ((volume : Measure (Fin n → ℝ)).restrict
      (interiorStrictChamber I n)).withDensity f) :
    K = (interiorChamberReferenceMeasure volume I).withDensity (fun y => f y.val) := by
  let J := interiorStrictChamber I n
  have hJ : MeasurableSet J := (isOpen_interiorStrictChamber hI n).measurableSet
  let e := MeasurableEmbedding.subtype_coe hJ
  ext S hS
  have hW : MeasurableSet ((Subtype.val : J → Fin n → ℝ) '' S) := e.measurableSet_image.mpr hS
  have he : K S = (K.map Subtype.val) ((Subtype.val : J → Fin n → ℝ) '' S) := by
    rw [e.map_apply, e.injective.preimage_image]
  rw [he, hK, withDensity_apply _ hW, withDensity_apply _ hS,
    interiorChamberReferenceMeasure_volume hI, setLIntegral_subtype hJ,
    Measure.restrict_restrict hW, inter_eq_left.mpr (Subtype.coe_image_subset _ _)]

/-- The factor in the literal determinant and the nonnegative Doob ratio
agree on strictly positive finite real weights. -/
private theorem ofReal_doobFactor (rate : ℝ) (t : ℝ≥0) {H₀ H₁ : ℝ}
    (h₀ : 0 < H₀) (h₁ : 0 < H₁) (D : ℝ) :
    ENNReal.ofReal (Real.exp (-rate * (t : ℝ)) * H₁ * (D / H₀)) =
      ENNReal.ofReal D * ((fellerDoobEigenvalue rate t)⁻¹ * ENNReal.ofReal H₁ / ENNReal.ofReal H₀) := by
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le h₁.le),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_div_of_pos h₀,
    fellerDoobEigenvalue_inv]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- The exact strict determinant row is the h-transform of the given
actual chamber rows with their scalar Lebesgue density. -/
theorem strictDoobDeterminantKernel_eq_hTransform_of_killed_rows
    {I : Set ℝ} {n : ℕ} {p : ℝ≥0 → ℝ → ℝ → ℝ} (h : Fin n → ℝ → ℝ) (rate : ℝ)
    (μ : Measure (interiorStrictChamber I n)) [SFinite μ]
    {t : ℝ≥0} (K : Kernel (interiorStrictChamber I n) (interiorStrictChamber I n)) [IsSFiniteKernel K]
    (hp : Measurable (uncurry (p t)))
    (hMeas : Measurable (fun z : interiorStrictChamber I n => evaluationDeterminant h z.val))
    (hPos : ∀ z : interiorStrictChamber I n, 0 < evaluationDeterminant h z.val)
    (hRow : ∀ z, K z = μ.withDensity (fun y => ENNReal.ofReal (determinantKernel (p t) z.val y.val))) :
    densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t) =
      hTransform K (fellerDoobEigenvalue rate t) (fun z => ENNReal.ofReal (evaluationDeterminant h z.val)) := by
  let J := interiorStrictChamber I n
  let H (z : J) := ENNReal.ofReal (evaluationDeterminant h z.val)
  have hH : Measurable H := hMeas.ennreal_ofReal
  have hD := (measurable_determinantKernel_interior_of_scalar (I := I) (n := n) hp).ennreal_ofReal
  have hDoob := measurable_strictDoobDeterminantDensity_of_scalar h rate hp hMeas
  apply Kernel.ext_fun
  intro z f hf
  change (∫⁻ y, f y ∂densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t) z) =
    ∫⁻ y, f y ∂weightedKernel K (fellerDoobEigenvalue rate t)⁻¹ H H z
  have hw : Measurable (fun y : J => ((fellerDoobEigenvalue rate t)⁻¹ * H y / H z) * f y) :=
    ((measurable_const.mul hH).div_const _).mul hf
  have hd : Measurable (fun y : J => ENNReal.ofReal (determinantKernel (p t) z.val y.val)) :=
    hD.comp (measurable_const.prodMk measurable_id : Measurable (fun y : J => (z,y)))
  rw [lintegral_densityKernel μ hDoob z hf, lintegral_weightedKernel _ _ hH hH z hf,
    hRow z, lintegral_withDensity_eq_lintegral_mul μ hd hw]
  apply lintegral_congr
  intro y
  change ENNReal.ofReal (Real.exp (-rate * (t : ℝ)) * evaluationDeterminant h y.val *
    (determinantKernel (p t) z.val y.val / evaluationDeterminant h z.val)) * f y = _
  rw [ofReal_doobFactor rate t (hPos z) (hPos y), mul_assoc]
  rfl

/-- The literal killed eigenrelation on an actual chamber semigroup
discharges both positive-time Markov and Chapman–Kolmogorov premises. -/
theorem strictDoobDeterminantSemigroup_of_actualRows
    {I : Set ℝ} {n : ℕ} (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate : ℝ)
    (μ : Measure (interiorStrictChamber I n)) [SFinite μ]
    (K : ℝ≥0 → Kernel (interiorStrictChamber I n) (interiorStrictChamber I n))
    [∀ t, IsSFiniteKernel (K t)]
    (hp : ∀ t > 0, Measurable (uncurry (p t)))
    (hMeas : Measurable (fun z : interiorStrictChamber I n => evaluationDeterminant h z.val))
    (hPos : ∀ z : interiorStrictChamber I n, 0 < evaluationDeterminant h z.val)
    (hZero : K 0 = Kernel.id) (hAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (hRow : ∀ t > 0, ∀ z, K t z = μ.withDensity
      (fun y => ENNReal.ofReal (determinantKernel (p t) z.val y.val)))
    (hEigen : ∀ t z, (∫⁻ y, ENNReal.ofReal (evaluationDeterminant h y.val) ∂(K t z)) =
      fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h z.val)) :
    let D := fun t => densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
    (∀ t > 0, IsMarkovKernel (D t)) ∧ ∀ s t, 0 < s → 0 < t → D t ∘ₖ D s = D (s+t) := by
  intro D
  let H (z : interiorStrictChamber I n) := ENNReal.ofReal (evaluationDeterminant h z.val)
  have hH : Measurable H := hMeas.ennreal_ofReal
  have hHPos (z : interiorStrictChamber I n) : 0 < H z ∧ H z < ∞ :=
    ⟨ENNReal.ofReal_pos.mpr (hPos z), ENNReal.ofReal_lt_top⟩
  have hSemigroup := hTransform_semigroup K (fellerDoobEigenvalue rate) hH hHPos
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate) hZero hAdd hEigen
  have he (t : ℝ≥0) (ht : 0 < t) : D t = hTransform (K t) (fellerDoobEigenvalue rate t) H :=
    strictDoobDeterminantKernel_eq_hTransform_of_killed_rows h rate μ (K t) (hp t ht) hMeas hPos (hRow t ht)
  refine ⟨fun t ht => he t ht ▸ hSemigroup.2.1 t, ?_⟩
  intro s t hs ht
  rw [he t ht, he s hs, he (s+t) (add_pos hs ht)]
  exact (hSemigroup.2.2 s t).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
