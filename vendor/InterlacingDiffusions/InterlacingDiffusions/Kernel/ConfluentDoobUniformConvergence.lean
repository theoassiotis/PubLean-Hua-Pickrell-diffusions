module

public import InterlacingDiffusions.Kernel.CoalescingDoobEntrance
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! Fixed-time convergence of normalized confluent determinant rows,
uniformly over Borel tests and after a common Markov restart. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions

private theorem lintegral_withDensity_le_add_overlap {A : Type*} [MeasurableSpace A]
    (μ : Measure A) {f m : A → ℝ≥0∞} (hm : Measurable m) (hle : ∀ z, m z ≤ f z)
    (hmfin : (∫⁻ z, m z ∂μ) ≠ ∞) (hf : (∫⁻ z, f z ∂μ) = 1)
    (g : A → ℝ≥0∞) (hg : ∀ z, g z ≤ 1) :
    (∫⁻ z, g z ∂μ.withDensity f) ≤
      (∫⁻ z, g z ∂μ.withDensity m) + (1 - ∫⁻ z, m z ∂μ) := by
  let d : A → ℝ≥0∞ := fun z => f z - m z
  have hSplit : μ.withDensity f = μ.withDensity m + μ.withDensity d := by
    rw [← withDensity_add_left hm]
    congr 1
    funext z
    exact (add_tsub_cancel_of_le (hle z)).symm
  have hd : (μ.withDensity d) univ = 1 - ∫⁻ z, m z ∂μ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_sub hm hmfin (ae_of_all _ hle)).trans (congrArg (· - ∫⁻ z, m z ∂μ) hf)
  rw [hSplit,lintegral_add_measure]
  apply add_le_add le_rfl
  rw [← hd]
  simpa only [lintegral_const,one_mul] using
    (lintegral_mono (μ := μ.withDensity d) hg :
      (∫⁻ z, g z ∂μ.withDensity d) ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂μ.withDensity d)

/-- Probability densities converging almost everywhere give uniform error
bounds for integrals against all tests with values in `[0,1]`. -/
theorem eventually_withDensity_lintegral_add_comparison_of_ae_tendsto
    {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {F : ℕ → A → ℝ≥0∞} {f : A → ℝ≥0∞}
    (hFM : ∀ j, Measurable (F j)) (hfM : Measurable f)
    (hF : ∀ j, (∫⁻ z, F j z ∂μ) = 1) (hf : (∫⁻ z, f z ∂μ) = 1)
    (hLim : ∀ᵐ z ∂μ, Tendsto (fun j => F j z) atTop (𝓝 (f z)))
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ g : A → ℝ≥0∞, (∀ z, g z ≤ 1) →
      (∫⁻ z, g z ∂μ.withDensity (F j)) ≤ (∫⁻ z, g z ∂μ.withDensity f) + δ ∧
        (∫⁻ z, g z ∂μ.withDensity f) ≤ (∫⁻ z, g z ∂μ.withDensity (F j)) + δ := by
  let m (j : ℕ) (z : A) := min (F j z) (f z)
  have hmM (j : ℕ) : Measurable (m j) := (hFM j).min hfM
  have hmLe (j : ℕ) (z : A) : m j z ≤ f z := min_le_right _ _
  have hmLeF (j : ℕ) (z : A) : m j z ≤ F j z := min_le_left _ _
  have hmFin (j : ℕ) : (∫⁻ z, m j z ∂μ) ≠ ∞ :=
    ne_of_lt ((lintegral_mono (hmLe j)).trans_lt (hf.symm ▸ ENNReal.one_lt_top))
  have hmLim : Tendsto (fun j => ∫⁻ z, m j z ∂μ) atTop (𝓝 1) := by
    rw [← hf]
    apply tendsto_lintegral_of_dominated_convergence f hmM (fun j => ae_of_all _ (hmLe j))
      (hf.trans_ne ENNReal.one_ne_top)
    exact hLim.mono fun z hz => by
      have hc : Tendsto (fun _ : ℕ => f z) atTop (𝓝 (f z)) := tendsto_const_nhds
      simpa only [m,min_self] using hz.min hc
  have hmMass (j : ℕ) : (∫⁻ z, m j z ∂μ) ≤ 1 := (lintegral_mono (hmLe j)).trans_eq hf
  have hErr : Tendsto (fun j => 1 - ∫⁻ z, m j z ∂μ) atTop (𝓝 0) :=
    (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top hmMass).mpr hmLim
  filter_upwards [hErr.eventually (gt_mem_nhds hδ)] with j hj
  intro g hg
  have hm_f := lintegral_mono' (withDensity_mono (ae_of_all μ (hmLe j))) (le_refl g)
  have hm_F := lintegral_mono' (withDensity_mono (ae_of_all μ (hmLeF j))) (le_refl g)
  exact ⟨(lintegral_withDensity_le_add_overlap μ (hmM j) (hmLeF j) (hmFin j) (hF j) g hg).trans
    (add_le_add hm_f hj.le),
    (lintegral_withDensity_le_add_overlap μ (hmM j) (hmLe j) (hmFin j) hf g hg).trans
      (add_le_add hm_F hj.le)⟩

/-- At each positive time, normalized strict Doob rows converge to the
confluent entrance uniformly over all Borel tests taking values in `[0,1]`. -/
theorem eventually_strictDoobDeterminant_lintegral_add_comparison
    {n : ℕ} {I : Set ℝ} (μ : Measure (interiorStrictChamber I n)) [SigmaFinite μ]
    (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate x : ℝ)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    {t : ℝ≥0} (ht : 0 < t)
    (hp : ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    (hg : Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)))
    [IsMarkovKernel (densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t))]
    [IsProbabilityMeasure (confluentDoobDeterminantMeasure μ p h rate x t)]
    {u : ℕ → interiorStrictChamber I n}
    (hu : Tendsto (fun j => (u j).val) atTop (coalescingStarts n x))
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ g : interiorStrictChamber I n → ℝ≥0∞, (∀ z, g z ≤ 1) →
      let K := densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
      let ν := confluentDoobDeterminantMeasure μ p h rate x t
      (∫⁻ z, g z ∂K (u j)) ≤ (∫⁻ z, g z ∂ν) + δ ∧
        (∫⁻ z, g z ∂ν) ≤ (∫⁻ z, g z ∂K (u j)) + δ := by
  let F j := strictDoobDeterminantDensity (I := I) p h rate t (u j)
  let f := confluentDoobDeterminantDensity (I := I) p h rate x t
  let ν := confluentDoobDeterminantMeasure μ p h rate x t
  let K := densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
  have hFM (j : ℕ) : Measurable (F j) := hg.of_uncurry_left
  have hLim (y : interiorStrictChamber I n) : Tendsto (fun j => F j y) atTop (𝓝 (f y)) :=
    tendsto_strictDoobDeterminantDensity_confluent p h rate x hh hW ht hp hu y
  have hfM : Measurable f := measurable_of_tendsto_metrizable hFM (tendsto_pi_nhds.mpr hLim)
  have hEq (j : ℕ) : K (u j) = μ.withDensity (F j) := densityKernel_apply μ hg _
  have hF (j : ℕ) : (∫⁻ z, F j z ∂μ) = 1 := by
    calc
      _ = (μ.withDensity (F j)) univ := by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      _ = K (u j) univ := by rw [hEq j]
      _ = 1 := measure_univ
  have hf : (∫⁻ z, f z ∂μ) = 1 := by
    calc
      _ = ν univ := by
        change _ = (μ.withDensity f) univ
        rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      _ = 1 := measure_univ
  filter_upwards [eventually_withDensity_lintegral_add_comparison_of_ae_tendsto μ hFM hfM hF hf
    (ae_of_all _ hLim) δ hδ] with j hj
  intro g hTest
  change (∫⁻ z, g z ∂K (u j)) ≤ (∫⁻ z, g z ∂ν) + δ ∧
    (∫⁻ z, g z ∂ν) ≤ (∫⁻ z, g z ∂K (u j)) + δ
  rw [hEq j]
  exact hj g hTest

/-- The strict Doob terminal laws converge uniformly on measurable
sets at each positive time. -/
theorem eventually_strictDoobDeterminant_measure_add_comparison
    {n : ℕ} {I : Set ℝ} (μ : Measure (interiorStrictChamber I n)) [SigmaFinite μ]
    (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate x : ℝ)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    {t : ℝ≥0} (ht : 0 < t)
    (hp : ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    (hg : Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)))
    [IsMarkovKernel (densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t))]
    [IsProbabilityMeasure (confluentDoobDeterminantMeasure μ p h rate x t)]
    {u : ℕ → interiorStrictChamber I n}
    (hu : Tendsto (fun j => (u j).val) atTop (coalescingStarts n x))
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ A : Set (interiorStrictChamber I n), MeasurableSet A →
      let K := densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
      let ν := confluentDoobDeterminantMeasure μ p h rate x t
      K (u j) A ≤ ν A + δ ∧ ν A ≤ K (u j) A + δ := by
  filter_upwards [eventually_strictDoobDeterminant_lintegral_add_comparison μ p h rate x
    hh hW ht hp hg hu δ hδ] with j hj
  intro A hA
  let g : interiorStrictChamber I n → ℝ≥0∞ := A.indicator 1
  have hTest (z : interiorStrictChamber I n) : g z ≤ 1 := by
    change A.indicator (1 : interiorStrictChamber I n → ℝ≥0∞) z ≤ 1
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz,Pi.one_apply]
    · rw [indicator_of_notMem hz]
      exact zero_le
  simpa only [g,lintegral_indicator_one hA] using hj g hTest

/-- The same error bound applies to every Borel event of a common
Markov restart, without loss in the tolerance. -/
theorem eventually_strictDoobDeterminant_restart_add_comparison
    {n : ℕ} {I : Set ℝ} (μ : Measure (interiorStrictChamber I n)) [SigmaFinite μ]
    (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate x : ℝ)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    {t : ℝ≥0} (ht : 0 < t)
    (hp : ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    (hg : Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)))
    [IsMarkovKernel (densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t))]
    [IsProbabilityMeasure (confluentDoobDeterminantMeasure μ p h rate x t)]
    {u : ℕ → interiorStrictChamber I n}
    (hu : Tendsto (fun j => (u j).val) atTop (coalescingStarts n x))
    (δ : ℝ≥0∞) (hδ : 0 < δ)
    {V : Type*} [MeasurableSpace V] (κ : Kernel (interiorStrictChamber I n) V) [IsMarkovKernel κ] :
    ∀ᶠ j in atTop, ∀ A : Set V, MeasurableSet A →
      let K := densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
      let ν := confluentDoobDeterminantMeasure μ p h rate x t
      ((K (u j)).bind κ) A ≤ (ν.bind κ) A + δ ∧
        (ν.bind κ) A ≤ ((K (u j)).bind κ) A + δ := by
  filter_upwards [eventually_strictDoobDeterminant_lintegral_add_comparison μ p h rate x
    hh hW ht hp hg hu δ hδ] with j hj
  intro A hA
  dsimp only
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _)]
  exact hj (fun z => κ z A) (fun z => (measure_mono (subset_univ _)).trans_eq measure_univ)

end InterlacingDiffusions
