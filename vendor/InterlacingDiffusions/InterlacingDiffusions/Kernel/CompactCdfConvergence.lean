module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Continuity

/-! A family of compactly supported real laws has a weak limit if its
cumulative probabilities converge at a dense family of thresholds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace InterlacingDiffusions

/-- Cumulative masses of a finite real law are right-continuous. -/
theorem tendsto_measure_Iic_from_right (b : Measure ℝ) [IsFiniteMeasure b] (z : ℝ) :
    Tendsto (fun w => b (Iic w)) (𝓝[>] z) (𝓝 (b (Iic z))) := by
  have hInter : (⋂ w > z, Iic w) = Iic z := by
    ext v
    simp only [mem_iInter,mem_Iic]
    constructor
    · intro hv
      by_contra! hzv
      obtain ⟨w,hzw,hwv⟩ := exists_between hzv
      exact (not_le_of_gt hwv) (hv w hzw)
    · exact fun hv _ hw => hv.trans hw.le
  rw [← hInter]
  exact tendsto_measure_biInter_gt (fun _ _ => nullMeasurableSet_Iic)
    (fun _ _ _ hij => Iic_subset_Iic.mpr hij)
    ⟨z+1,by linarith,measure_ne_top _ _⟩

private theorem measure_eq_of_cdf_sandwich {D : Set ℝ} (hD : Dense D) (F : ℝ → ℝ≥0∞)
    (p q : Measure ℝ) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : ∀ z ∈ D, p (Iio z) ≤ F z ∧ F z ≤ p (Iic z))
    (hq : ∀ z ∈ D, q (Iio z) ≤ F z ∧ F z ≤ q (Iic z)) : p = q := by
  have aux (a b : Measure ℝ) [IsProbabilityMeasure b]
      (ha : ∀ z ∈ D, a (Iio z) ≤ F z)
      (hb : ∀ z ∈ D, F z ≤ b (Iic z)) (z : ℝ) : a (Iic z) ≤ b (Iic z) := by
    by_contra! hlt
    have hcont := tendsto_measure_Iic_from_right b z
    obtain ⟨r,hr,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hcont (Iio_mem_nhds hlt))
    obtain ⟨w,hw,hw'⟩ := hD.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hr)
    exact (not_lt_of_ge
      ((measure_mono (fun _ hx => hx.trans_lt hw'.1)).trans ((ha w hw).trans (hb w hw))))
      (hsmall hw')
  exact p.ext_of_Iic q fun z => le_antisymm
    (aux p q (fun w hw => (hp w hw).1) (fun w hw => (hq w hw).2) z)
    (aux q p (fun w hw => (hq w hw).1) (fun w hw => (hp w hw).2) z)

/-- Convergence at dense thresholds determines a unique weak limit on a compact
real carrier. The open and closed half-lines give bounds at possible atoms. -/
theorem exists_tendsto_probabilityMeasure_of_compact_cdf {S : Set ℝ}
    (hS : IsCompact S) {ι : Type*} {L : Filter ι} [NeBot L]
    (μ : ι → ProbabilityMeasure S) {D : Set ℝ} (hD : Dense D) (F : ℝ → ℝ≥0∞)
    (hCDF : ∀ z ∈ D, Tendsto (fun t => (μ t : Measure S) (Subtype.val ⁻¹' Iic z))
      L (𝓝 (F z))) :
    ∃ q : ProbabilityMeasure S, Tendsto μ L (𝓝 q) ∧
      ∀ z ∈ D, (q : Measure S) (Subtype.val ⁻¹' Iio z) ≤ F z ∧
        F z ≤ (q : Measure S) (Subtype.val ⁻¹' Iic z) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let M : Filter (ProbabilityMeasure S) := L.map μ
  have bound (p : ProbabilityMeasure S) (hp : ClusterPt p M) (z : ℝ) (hz : z ∈ D) :
      (p : Measure S) (Subtype.val ⁻¹' Iio z) ≤ F z ∧
        F z ≤ (p : Measure S) (Subtype.val ⁻¹' Iic z) := by
    let K := 𝓝 p ⊓ M
    let : NeBot K := hp
    have hId : Tendsto (fun x : ProbabilityMeasure S => x) K (𝓝 p) := by
      change map id K ≤ 𝓝 p
      rw [map_id]
      exact inf_le_left
    have hC : Tendsto (fun x : ProbabilityMeasure S =>
        (x : Measure S) (Subtype.val ⁻¹' Iic z)) M (𝓝 (F z)) := by
      simpa only [Tendsto, M, map_map, Function.comp_def] using hCDF z hz
    have hCK := hC.mono_left (inf_le_right : K ≤ M)
    refine ⟨?_,?_⟩
    · rw [← hCK.liminf_eq]
      refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hId
        (isOpen_Iio.preimage continuous_subtype_val)).trans ?_
      exact liminf_le_liminf (.of_forall fun x =>
        measure_mono (preimage_mono Iio_subset_Iic_self))
    · rw [← hCK.limsup_eq]
      exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hId
        (isClosed_Iic.preimage continuous_subtype_val)
  obtain ⟨q,hq⟩ := exists_clusterPt_of_compactSpace M
  refine ⟨q, le_nhds_of_unique_clusterPt (fun p hp => ?_), bound q hq⟩
  let e : S → ℝ := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hS.isClosed.measurableSet
  have hbound (p : ProbabilityMeasure S) (hp : ClusterPt p M) (z : ℝ) (hz : z ∈ D) :
      ((p : Measure S).map e) (Iio z) ≤ F z ∧
        F z ≤ ((p : Measure S).map e) (Iic z) := by
    rw [he.map_apply, he.map_apply]
    exact bound p hp z hz
  have hMp : IsProbabilityMeasure ((p : Measure S).map e) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
  have hMq : IsProbabilityMeasure ((q : Measure S).map e) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
  exact Subtype.ext (he.map_injective
    (@measure_eq_of_cdf_sandwich D hD F _ _ hMp hMq (hbound p hp) (hbound q hq)))

/-- Weak convergence of real laws supported on a fixed nonempty compact
set, together with the limiting cumulative bounds on that set. -/
theorem exists_tendsto_probabilityMeasure_of_supported_cdf {S : Set ℝ}
    (hS : IsCompact S) (s₀ : S) {ι : Type*} {L : Filter ι} [NeBot L]
    (μ : ι → ProbabilityMeasure ℝ) (hμ : ∀ t, ∀ᵐ x ∂(μ t : Measure ℝ), x ∈ S)
    {D : Set ℝ} (hD : Dense D) (F : ℝ → ℝ≥0∞)
    (hCDF : ∀ z ∈ D, Tendsto (fun t => (μ t : Measure ℝ) (Iic z)) L (𝓝 (F z))) :
    ∃ q : ProbabilityMeasure ℝ, Tendsto μ L (𝓝 q) ∧
      (∀ᵐ x ∂(q : Measure ℝ), x ∈ S) ∧
      ∀ z ∈ D, (q : Measure ℝ) (Iio z) ≤ F z ∧ F z ≤ (q : Measure ℝ) (Iic z) := by
  classical
  let f (x : ℝ) : S := if hx : x ∈ S then ⟨x,hx⟩ else s₀
  let e : S → ℝ := Subtype.val
  have hSmeas := hS.isClosed.measurableSet
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hSmeas
  have hf : Measurable f := he.measurable_comp_iff.1 (by
    have heq : e ∘ f = S.piecewise id (fun _ => s₀.val) := by
      funext x
      by_cases hx : x ∈ S <;> simp [e,f,hx]
    rw [heq]
    exact measurable_id.piecewise hSmeas measurable_const)
  let μs (t : ι) := (μ t).map f
  have hMap (t : ι) : (μs t).map e = μ t := by
    apply Subtype.ext
    change ((μ t : Measure ℝ).map f).map e = (μ t : Measure ℝ)
    rw [Measure.map_map he.measurable hf]
    calc
      _ = (μ t : Measure ℝ).map id :=
        Measure.map_congr ((hμ t).mono fun x hx => by simp [e,f,hx])
      _ = _ := Measure.map_id
  have hCDFs (z : ℝ) (hz : z ∈ D) :
      Tendsto (fun t => (μs t : Measure S) (Subtype.val ⁻¹' Iic z)) L (𝓝 (F z)) := by
    apply (hCDF z hz).congr
    intro t
    rw [← hMap t]
    exact he.map_apply _ _
  obtain ⟨qs,hqs,hbound⟩ := exists_tendsto_probabilityMeasure_of_compact_cdf hS μs hD F hCDFs
  refine ⟨qs.map e,?_,?_,?_⟩
  · exact ((ProbabilityMeasure.continuous_map continuous_subtype_val).continuousAt.tendsto.comp
      hqs).congr hMap
  · apply (ae_map_iff he.measurable.aemeasurable hSmeas).2
    exact ae_of_all _ fun x => x.property
  · intro z hz
    simp only [ProbabilityMeasure.toMeasure_map, he.map_apply]
    exact hbound z hz

end InterlacingDiffusions
