module

/- Gaussian Hermitian entry density.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import CauchyMoments.HermitianCoordinates
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Literal Gaussian entry densities on the checked Hermitian entry
coordinate chart. Probability-law identification is kept explicit until
an exact pushforward equality has been proved. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory CauchyMoments
open scoped Topology ENNReal NNReal Matrix ComplexConjugate
namespace HuaPickrell.DysonReuse

/-- A finite product of nondegenerate real Gaussian laws has the literal
product density relative to product Lebesgue measure. -/
theorem pi_gaussianReal_eq_withDensity {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    (Measure.pi fun i => gaussianReal (m i) (v i)) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ∏ i, gaussianPDF (m i) (v i) (x i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  have hSet : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hSet]
  change (∫⁻ x, ∏ i, gaussianPDF (m i) (v i) (x i)
    ∂(Measure.pi fun _ : ι => (volume : Measure ℝ)).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hInt : Integrable (fun x : ι → ℝ => ∏ i, gaussianPDFReal (m i) (v i) (x i))
      (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) :=
    Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal (m i) (v i)).restrict)
  have hNonneg : ∀ x : ι → ℝ, 0 ≤ ∏ i, gaussianPDFReal (m i) (v i) (x i) :=
    fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  have hFun : (fun x : ι → ℝ => ∏ i, gaussianPDF (m i) (v i) (x i)) =
      fun x => ENNReal.ofReal (∏ i, gaussianPDFReal (m i) (v i) (x i)) := by
    funext x
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)).symm
  rw [hFun, ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNonneg),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ _))]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_of_var_ne_zero (m i) (hv i), withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal (m i) (v i)).restrict
    (Eventually.of_forall (gaussianPDFReal_nonneg _ _))


/-- Product-density theorem for integrable nonnegative real densities,
including the two-dimensional upper-entry pairs. -/
theorem pi_eq_withDensity_real_prod {ι E : Type*} [Fintype ι]
    [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    (ν : ι → Measure E) [∀ i, SigmaFinite (ν i)] (f : ι → E → ℝ)
    (hInt : ∀ i, Integrable (f i)) (hNonneg : ∀ i x, 0 ≤ f i x)
    (hDensity : ∀ i, ν i = volume.withDensity (fun x => ENNReal.ofReal (f i x))) :
    Measure.pi ν = (volume : Measure (ι → E)).withDensity
      (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ENNReal.ofReal (∏ i, f i (x i))
    ∂(Measure.pi fun _ : ι => (volume : Measure E)).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hi : Integrable (fun x : ι → E => ∏ i, f i (x i))
      (Measure.pi fun i => (volume : Measure E).restrict (s i)) :=
    Integrable.fintype_prod (fun i => (hInt i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
    (fun x => Finset.prod_nonneg (fun i _ => hNonneg i (x i)))), integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hNonneg i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [hDensity i, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hInt i).restrict (Eventually.of_forall (hNonneg i))

/-- Time-scaled Gaussian coordinate law with a literal diagonal source. -/
def denseGUEEntryCoordinateLaw (n : ℕ) (a : Fin n → ℝ) (t : ℝ) : Measure (HermitianCoordinates n) :=
  (Measure.pi fun i => gaussianReal (a i) (Real.toNNReal t)).prod
    (Measure.pi fun _ : HermitianUpperIndex n =>
      (gaussianReal 0 (Real.toNNReal (t/2))).prod (gaussianReal 0 (Real.toNNReal (t/2))))

instance denseGUEEntryCoordinateLaw_probability (n : ℕ) (a : Fin n → ℝ) (t : ℝ) :
    IsProbabilityMeasure (denseGUEEntryCoordinateLaw n a t) := by
  unfold denseGUEEntryCoordinateLaw
  infer_instance

/-- The literal product of scalar Gaussian densities on Hermitian entry coordinates. -/
def denseGUEEntryCoordinateDensity (n : ℕ) (a : Fin n → ℝ) (t : ℝ)
    (c : HermitianCoordinates n) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i, gaussianPDFReal (a i) (Real.toNNReal t) (c.1 i)) *
    ∏ p : HermitianUpperIndex n, gaussianPDFReal 0 (Real.toNNReal (t/2)) (c.2 p).1 *
      gaussianPDFReal 0 (Real.toNNReal (t/2)) (c.2 p).2)

/-- The same exact density on intrinsic Hermitian matrices. -/
def denseGUEEntryDensity (n : ℕ) (a : Fin n → ℝ) (t : ℝ)
    (H : HermitianMatrix n) : ℝ≥0∞ := denseGUEEntryCoordinateDensity n a t (hermitianToCoordinates H)

/-- The upper real/imaginary Gaussian pair has its exact product density. -/
theorem gaussianReal_prod_eq_withDensity (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).prod (gaussianReal 0 v) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p =>
        ENNReal.ofReal (gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2)) := by
  rw [gaussianReal_of_var_ne_zero 0 hv, prod_withDensity
    (measurable_gaussianPDF 0 v) (measurable_gaussianPDF 0 v)]
  congr 1
  funext p
  exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)).symm

/-- Exact product-coordinate density of the full time/source matrix law. -/
theorem denseGUEEntryCoordinateLaw_eq_withDensity (n : ℕ) (a : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    denseGUEEntryCoordinateLaw n a t =
      (volume : Measure (HermitianCoordinates n)).withDensity (denseGUEEntryCoordinateDensity n a t) := by
  have hv : Real.toNNReal t ≠ 0 := by positivity
  have hv₂ : Real.toNNReal (t/2) ≠ 0 := by positivity
  have hd := pi_gaussianReal_eq_withDensity a (fun _ => Real.toNNReal t) (fun _ => hv)
  have hq := pi_eq_withDensity_real_prod
    (fun _ : HermitianUpperIndex n => (gaussianReal 0 (Real.toNNReal (t/2))).prod
      (gaussianReal 0 (Real.toNNReal (t/2))))
    (fun (_ : HermitianUpperIndex n) (p : ℝ × ℝ) =>
      gaussianPDFReal 0 (Real.toNNReal (t/2)) p.1 * gaussianPDFReal 0 (Real.toNNReal (t/2)) p.2)
    (fun _ => (integrable_gaussianPDFReal 0 (Real.toNNReal (t/2))).mul_prod
      (integrable_gaussianPDFReal 0 (Real.toNNReal (t/2))))
    (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
    (fun _ => gaussianReal_prod_eq_withDensity _ hv₂)
  unfold denseGUEEntryCoordinateLaw
  rw [hd, hq, prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  funext c
  rw [denseGUEEntryCoordinateDensity, ENNReal.ofReal_mul
    (Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
  rfl


/-- Density transport by an actual measurable coordinate equivalence. -/
theorem map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs,
    lintegral_map (f := fun y => f (e.symm y)) (by fun_prop) e.measurable]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- Intrinsic Hermitian matrix law with independent Gaussian entries at
the physical Dyson time normalization and fixed diagonal source. -/
def denseGUEEntryLaw (n : ℕ) (a : Fin n → ℝ) (t : ℝ) : Measure (HermitianMatrix n) :=
  (denseGUEEntryCoordinateLaw n a t).map (hermitianCoordinateMeasurableEquiv n).symm

instance denseGUEEntryLaw_probability (n : ℕ) (a : Fin n → ℝ) (t : ℝ) :
    IsProbabilityMeasure (denseGUEEntryLaw n a t) := by
  unfold denseGUEEntryLaw
  infer_instance

theorem measurable_denseGUEEntryCoordinateDensity (n : ℕ) (a : Fin n → ℝ) (t : ℝ) :
    Measurable (denseGUEEntryCoordinateDensity n a t) := by
  unfold denseGUEEntryCoordinateDensity
  fun_prop

/-- Exact density with respect to the literal Hermitian entry measure. -/
theorem denseGUEEntryLaw_eq_withDensity (n : ℕ) (a : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    denseGUEEntryLaw n a t = (hermitianEntryMeasure n).withDensity (denseGUEEntryDensity n a t) := by
  rw [denseGUEEntryLaw, denseGUEEntryCoordinateLaw_eq_withDensity n a ht,
    map_withDensity_measurableEquiv _ _ _ (measurable_denseGUEEntryCoordinateDensity n a t)]
  rfl

end HuaPickrell.DysonReuse
