module

public import InterlacingDiffusions.Kernel.ConfluentDoobLocalConcentration
public import InterlacingDiffusions.Kernel.ConfluentDoobUniformConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-! Uniqueness of an entrance into a strict determinant semigroup from
concentration at a common point and weak right continuity at positive times. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions

/-- At a fixed positive time, the strict determinant rows are uniformly
close to the confluent row over all events and all starts in a sufficiently
small ambient ball. -/
theorem exists_radius_strictDoobDeterminant_measure_add_comparison
    {n : ℕ} {I : Set ℝ} (μ : Measure (interiorStrictChamber I n)) [SigmaFinite μ]
    (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate x : ℝ)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    {t : ℝ≥0} (ht : 0 < t) (hp : ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    (hg : Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)))
    [IsMarkovKernel (densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t))]
    [IsProbabilityMeasure (confluentDoobDeterminantMeasure μ p h rate x t)]
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ r > 0, ∀ u : interiorStrictChamber I n, dist u.val (fun _ => x) < r →
      ∀ A, MeasurableSet A →
        let K := densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
        let ν := confluentDoobDeterminantMeasure μ p h rate x t
        K u A ≤ ν A + δ ∧ ν A ≤ K u A + δ := by
  let K := densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
  let ν := confluentDoobDeterminantMeasure μ p h rate x t
  let P (u : interiorStrictChamber I n) := ∀ A, MeasurableSet A →
    K u A ≤ ν A + δ ∧ ν A ≤ K u A + δ
  change ∃ r > 0, ∀ u : interiorStrictChamber I n, dist u.val (fun _ => x) < r → P u
  by_contra hNo
  have hBad (r : ℝ) (hr : 0 < r) :
      ∃ u : interiorStrictChamber I n, dist u.val (fun _ => x) < r ∧ ¬ P u := by
    by_contra hNone
    exact hNo ⟨r, hr, fun u hu => Classical.byContradiction (fun hU => hNone ⟨u, hu, hU⟩)⟩
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)
  choose u hu hBad using fun j => hBad (r j) (by dsimp [r]; positivity)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have huLim : Tendsto (fun j => (u j).val) atTop (coalescingStarts n x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, Eventually.of_forall fun j => (u j).property.1⟩
    exact (hr.eventually (Iio_mem_nhds hε)).mono fun j hj => (hu j).trans hj
  have hGood := eventually_strictDoobDeterminant_measure_add_comparison μ p h rate x
    hh hW ht hp hg huLim δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hGood
  exact hBad N (hN N le_rfl)

private theorem measure_bind_add_comparison_of_ball_comparison
    {A : Type*} [MeasurableSpace A] (η ν : Measure A) [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    (K : Kernel A A) [IsMarkovKernel K] {B : Set A} (hB : MeasurableSet B)
    (δ : ℝ≥0∞) {D : Set A} (hD : MeasurableSet D)
    (hNear : ∀ z ∈ B, K z D ≤ ν D + δ ∧ ν D ≤ K z D + δ) :
    (η.bind K) D ≤ ν D + δ + η Bᶜ ∧ ν D ≤ (η.bind K) D + δ + η Bᶜ := by
  let q : A → ℝ≥0∞ := Bᶜ.indicator 1
  have hq : Measurable q := measurable_const.indicator hB.compl
  have hqInt : ∫⁻ z, q z ∂η = η Bᶜ := lintegral_indicator_one hB.compl
  have hUpper (z : A) : K z D ≤ ν D + δ + q z := by
    by_cases hz : z ∈ B
    · exact ((hNear z hz).1).trans (le_self_add)
    · rw [show q z = 1 from indicator_of_mem hz _]
      exact ((measure_mono (subset_univ D)).trans_eq measure_univ).trans (le_add_left le_rfl)
  have hLower (z : A) : ν D ≤ K z D + δ + q z := by
    by_cases hz : z ∈ B
    · exact ((hNear z hz).2).trans (le_self_add)
    · rw [show q z = 1 from indicator_of_mem hz _]
      exact ((measure_mono (subset_univ D)).trans_eq measure_univ).trans (le_add_left le_rfl)
  rw [Measure.bind_apply hD (Kernel.aemeasurable K)]
  constructor
  · refine (lintegral_mono hUpper).trans_eq ?_
    rw [lintegral_add_right _ hq, hqInt, lintegral_const, measure_univ, mul_one]
  · have hb := lintegral_mono (μ := η) hLower
    rw [lintegral_const, measure_univ, mul_one, lintegral_add_right _ hq, hqInt,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hb
    exact hb

/-- A probability entrance concentrating at the common start has the literal
confluent event masses as the limits of its shifted marginals, at every
fixed positive increment. -/
theorem tendsto_confluentDoobDeterminant_event_mass_of_entrance_shift
    {n : ℕ} {I : Set ℝ} (μ : Measure (interiorStrictChamber I n)) [SigmaFinite μ]
    (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate x : ℝ)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    {t : ℝ≥0} (ht : 0 < t) (hp : ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    (hg : Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)))
    [IsMarkovKernel (densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t))]
    [IsProbabilityMeasure (confluentDoobDeterminantMeasure μ p h rate x t)]
    (η : ℝ≥0 → Measure (interiorStrictChamber I n)) (hη : ∀ s > 0, IsProbabilityMeasure (η s))
    (hZero : Tendsto (ambientConfluentEntranceProbability η x hη) (𝓝[Ioi 0] 0)
      (𝓝 (diracProba (fun _ => x))))
    (hMix : ∀ s > 0, (densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)) ∘ₘ η s =
      η (s+t))
    {D : Set (interiorStrictChamber I n)} (hD : MeasurableSet D) :
    Tendsto (fun s => η (s+t) D) (𝓝[Ioi 0] 0) (𝓝 (confluentDoobDeterminantMeasure μ p h rate x t D)) := by
  let V := interiorStrictChamber I n
  let ν := confluentDoobDeterminantMeasure μ p h rate x t
  let K := densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
  let F := 𝓝[Ioi (0 : ℝ≥0)] 0
  let z₀ : Fin n → ℝ := fun _ => x
  have hPos : ∀ᶠ s : ℝ≥0 in F, 0 < s := self_mem_nhdsWithin
  have hTail (r : ℝ) (hr : 0 < r) :
      Tendsto (fun s => η s {z : V | z.val ∈ (Metric.ball z₀ r)ᶜ}) F (𝓝 0) := by
    let B := Metric.ball z₀ r
    have hBc : IsClosed Bᶜ := Metric.isOpen_ball.isClosed_compl
    have hIn : z₀ ∈ B := Metric.mem_ball_self hr
    have hf : z₀ ∉ frontier Bᶜ := by
      intro hfront
      have hcl := frontier_subset_closure hfront
      rw [hBc.closure_eq] at hcl
      exact hcl hIn
    have hDirac (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hA0 : z₀ ∉ A) :
        (diracProba z₀ : Measure (Fin n → ℝ)) A = 0 := by
      rw [diracProba_toMeasure_apply' _ hA, indicator_of_notMem hA0]
    have hWeak := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hZero
      (hDirac (frontier Bᶜ) isClosed_frontier.measurableSet hf)
    rw [hDirac Bᶜ hBc.measurableSet (fun h => h hIn)] at hWeak
    exact hWeak.congr' (hPos.mono fun s hs =>
      ambientConfluentEntranceProbability_apply_pos η x hη hs hBc.measurableSet)
  change Tendsto (fun s => η (s+t) D) F (𝓝 (ν D))
  have hηFin (s : ℝ≥0) : η (s+t) D ≠ ∞ := by
    let : IsProbabilityMeasure (η (s+t)) := hη _ (add_pos_of_nonneg_of_pos zero_le ht)
    exact measure_ne_top _ _
  apply (ENNReal.tendsto_toReal_iff hηFin (measure_ne_top ν D)).mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ENNReal.ofReal (ε / 2)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos hε)
  have hδFin : δ ≠ ∞ := ENNReal.ofReal_ne_top
  have hδReal : δ.toReal = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
  obtain ⟨r, hr, hNear⟩ := exists_radius_strictDoobDeterminant_measure_add_comparison μ p h rate x
    hh hW ht hp hg δ hδ
  let B : Set V := Subtype.val ⁻¹' Metric.ball z₀ r
  have hBm : MeasurableSet B := measurable_subtype_coe Metric.isOpen_ball.measurableSet
  have hTail' : Tendsto (fun s => η s Bᶜ) F (𝓝 0) := hTail r hr
  filter_upwards [hPos, hTail'.eventually (Iio_mem_nhds hδ)] with s hs hSmall
  let : IsProbabilityMeasure (η s) := hη _ hs
  have hComp := measure_bind_add_comparison_of_ball_comparison (η s) ν K hBm δ hD
    (fun z hz => hNear z hz D hD)
  have hBind : (η s).bind K = η (s+t) := hMix s hs
  rw [hBind] at hComp
  have hOutFin : η s Bᶜ ≠ ∞ := measure_ne_top _ _
  have hUpper := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top ν D, hδFin⟩, hOutFin⟩) hComp.1
  have hLower := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hηFin s, hδFin⟩, hOutFin⟩) hComp.2
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν D, hδFin⟩) hOutFin,
    ENNReal.toReal_add (measure_ne_top ν D) hδFin, hδReal] at hUpper
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hηFin s, hδFin⟩) hOutFin,
    ENNReal.toReal_add (hηFin s) hδFin, hδReal] at hLower
  have hSmallReal : (η s Bᶜ).toReal < ε / 2 := by
    rw [← hδReal]
    exact (ENNReal.toReal_lt_toReal hOutFin hδFin).mpr hSmall
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- At positive times, a concentrated probability entrance with weakly
right-continuous ambient marginals equals the literal confluent determinant
entrance. Only the positive-time rows of the supplied kernel matter. -/
theorem confluentDoobDeterminant_entranceLaw_unique_of_weak_right
    {n : ℕ} {I : Set ℝ} (hI : IsOpen I) (μ : Measure (interiorStrictChamber I n)) [SigmaFinite μ]
    (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate x : ℝ)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hp : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    (hg : ∀ t > 0, Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)))
    (K : ℝ≥0 → Kernel (interiorStrictChamber I n) (interiorStrictChamber I n))
    (hK : ∀ t > 0, densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t) = K t)
    (hMarkov : ∀ t > 0, IsMarkovKernel (K t))
    (hν : ∀ t > 0, IsProbabilityMeasure (confluentDoobDeterminantMeasure μ p h rate x t))
    (η : ℝ≥0 → Measure (interiorStrictChamber I n)) (hη : ∀ s > 0, IsProbabilityMeasure (η s))
    (hEnter : IsKernelEntranceLaw K η)
    (hZero : Tendsto (ambientConfluentEntranceProbability η x hη) (𝓝[Ioi 0] 0)
      (𝓝 (diracProba (fun _ => x))))
    (hRight : ∀ t > 0, Tendsto (ambientConfluentEntranceProbability η x hη) (𝓝[Ioi t] t)
      (𝓝 (ambientConfluentEntranceProbability η x hη t))) :
    ∀ t > 0, η t = confluentDoobDeterminantMeasure μ p h rate x t := by
  intro t ht
  let V := interiorStrictChamber I n
  let ν := confluentDoobDeterminantMeasure μ p h rate x
  let G := densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
  let : IsMarkovKernel G := by
    change IsMarkovKernel (densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t))
    rw [hK t ht]
    exact hMarkov t ht
  let : IsProbabilityMeasure (ν t) := hν t ht
  have hMix (s : ℝ≥0) (hs : 0 < s) : G ∘ₘ η s = η (s+t) := by
    dsimp only [G]
    rw [hK t ht]
    exact hEnter s t hs ht
  have hWeak : Tendsto (fun s => ambientConfluentEntranceProbability η x hη (s+t)) (𝓝[Ioi 0] 0)
      (𝓝 (ambientConfluentEntranceProbability ν x hν t)) := by
    apply tendsto_of_forall_isOpen_le_liminf'
    intro A hA
    let D := (Subtype.val : V → Fin n → ℝ) ⁻¹' A
    have hDm : MeasurableSet D := measurable_subtype_coe hA.measurableSet
    have hSet := tendsto_confluentDoobDeterminant_event_mass_of_entrance_shift μ p h rate x hh hW ht
      (hp t ht) (hg t ht) η hη hZero hMix hDm
    have hEq (s : ℝ≥0) : (ambientConfluentEntranceProbability η x hη (s+t) : Measure (Fin n → ℝ)) A =
        η (s+t) D := ambientConfluentEntranceProbability_apply_pos _ _ _
          (add_pos_of_nonneg_of_pos zero_le ht) hA.measurableSet
    rw [ambientConfluentEntranceProbability_apply_pos ν x hν ht hA.measurableSet]
    exact ((hSet.congr' (Eventually.of_forall fun s => (hEq s).symm)).liminf_eq).ge
  have hShift : Tendsto (fun s : ℝ≥0 => s+t) (𝓝[Ioi 0] 0) (𝓝[Ioi t] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hCont : Continuous (fun s : ℝ≥0 => s+t) := continuous_id.add continuous_const
      simpa only [zero_add] using (hCont.continuousAt (x := (0 : ℝ≥0))).tendsto.mono_left nhdsWithin_le_nhds
    · exact (show ∀ᶠ s : ℝ≥0 in 𝓝[Ioi 0] 0, 0 < s from self_mem_nhdsWithin).mono
        fun s hs => lt_add_of_pos_left t hs
  have hEq := tendsto_nhds_unique ((hRight t ht).comp hShift) hWeak
  have hEmb : MeasurableEmbedding (Subtype.val : V → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber hI n).measurableSet
  apply hEmb.map_injective
  ext A hA
  rw [Measure.map_apply hEmb.measurable hA, Measure.map_apply hEmb.measurable hA]
  have hSet := congrArg (fun ρ : ProbabilityMeasure (Fin n → ℝ) => (ρ : Measure (Fin n → ℝ)) A) hEq
  rw [ambientConfluentEntranceProbability_apply_pos η x hη ht hA,
    ambientConfluentEntranceProbability_apply_pos ν x hν ht hA] at hSet
  exact hSet

end InterlacingDiffusions
