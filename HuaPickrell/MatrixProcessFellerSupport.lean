module

public import HuaPickrell.BoundaryLift
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Native generic norm upgrade for matrix Feller laws. The operator/one-point
and time-average proof is a receiving-project port of ISDE.Intertwiners.FellerKernel,
FellerMeasurability and FellerNormContinuity. Signed Riesz and annihilator density
are the receiving project's already checked BoundaryLift results. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped Interval NNReal ENNReal Topology ZeroAtInfty OnePoint

namespace HuaPickrell.MatrixProcessFellerSupport
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

structure PointwiseData (Q : MarkovSemigroup E) : Prop where
  maps : ∀ t, MapsC0 (Q.kernel t)
  time : ∀ (f : C₀(E, ℝ)) x, Continuous (fun t => kernelAction (Q.kernel t) f x)

variable {Q : MarkovSemigroup E} (hP : PointwiseData Q)

noncomputable def kernelLinear (t : Time) : C₀(E, ℝ) →ₗ[ℝ] C₀(E, ℝ) where
  toFun f := (hP.maps t f).choose
  map_add' f g := by
    let := Q.isMarkov t
    ext x
    simp only [(hP.maps t (f + g)).choose_spec, ZeroAtInftyContinuousMap.add_apply,
      (hP.maps t f).choose_spec, (hP.maps t g).choose_spec, kernelAction]
    exact integral_add (f.toBCF.integrable (μ := Q.kernel t x)) (g.toBCF.integrable (μ := Q.kernel t x))
  map_smul' r f := by
    ext x
    simp only [(hP.maps t (r • f)).choose_spec, ZeroAtInftyContinuousMap.smul_apply,
      (hP.maps t f).choose_spec, RingHom.id_apply, kernelAction]
    exact integral_smul r f

theorem norm_kernelLinear_le (t : Time) (f : C₀(E, ℝ)) : ‖kernelLinear hP t f‖ ≤ ‖f‖ := by
  let := Q.isMarkov t
  change ‖(kernelLinear hP t f).toBCF‖ ≤ ‖f.toBCF‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro x
  change ‖(hP.maps t f).choose x‖ ≤ ‖f.toBCF‖
  rw [(hP.maps t f).choose_spec]
  exact f.toBCF.norm_integral_le_norm (μ := Q.kernel t x)

noncomputable def PointwiseData.operator (t : Time) : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ) :=
  (kernelLinear hP t).mkContinuous 1 (fun f => by simpa using norm_kernelLinear_le hP t f)

@[simp] theorem PointwiseData.operator_apply (t : Time) (f : C₀(E, ℝ)) (x : E) :
    hP.operator t f x = kernelAction (Q.kernel t) f x := (hP.maps t f).choose_spec x

theorem PointwiseData.norm_operator_apply_le (t : Time) (f : C₀(E, ℝ)) :
    ‖hP.operator t f‖ ≤ ‖f‖ := norm_kernelLinear_le hP t f

theorem PointwiseData.operator_zero : hP.operator 0 = ContinuousLinearMap.id ℝ C₀(E, ℝ) := by
  ext f x
  rw [hP.operator_apply, Q.zero]
  exact integral_dirac' f x f.continuous.measurable.stronglyMeasurable

theorem PointwiseData.operator_add (s t : Time) :
    hP.operator (s + t) = (hP.operator s).comp (hP.operator t) := by
  let := Q.isMarkov s
  let := Q.isMarkov t
  ext f x
  rw [hP.operator_apply, Q.add, ContinuousLinearMap.comp_apply, hP.operator_apply]
  change (∫ y, f y ∂(Q.kernel t ∘ₖ Q.kernel s) x) = ∫ y, hP.operator t f y ∂Q.kernel s x
  simp_rw [hP.operator_apply]
  exact Kernel.integral_comp (f.toBCF.integrable (μ := (Q.kernel t ∘ₖ Q.kernel s) x))

theorem secondCountable_onePoint (E : Type*) [TopologicalSpace E] [T2Space E]
    [SecondCountableTopology E] [LocallyCompactSpace E] : SecondCountableTopology (OnePoint E) := by
  let c : E → OnePoint E := (↑)
  let K : CompactExhaustion E := CompactExhaustion.choice E
  let U (n : ℕ) := (c '' K n)ᶜ
  let B := (fun s : Set E => c '' s) '' countableBasis E ∪ range U
  have hBc : B.Countable := ((countable_countableBasis E).image _).union (countable_range _)
  have hB : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro S (⟨A, hA, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpenEmbedding_coe.isOpenMap A (isOpen_of_mem_countableBasis hA)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro z O hz hO
      cases z using OnePoint.rec with
      | infty =>
        obtain ⟨A, ⟨hAc, hAk⟩, hAO⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hO.mem_nhds hz)
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hAk
        refine ⟨U n, Or.inr (mem_range_self n), OnePoint.infty_notMem_image_coe, ?_⟩
        rw [← OnePoint.compl_image_coe] at hAO
        exact (compl_subset_compl.mpr (image_mono hn)).trans hAO
      | coe x =>
        have hx : x ∈ c ⁻¹' O := hz
        obtain ⟨A, hA, hxA, hAO⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open hx
          (hO.preimage OnePoint.continuous_coe)
        exact ⟨c '' A, Or.inl (mem_image_of_mem _ hA), mem_image_of_mem _ hxA, image_subset_iff.mpr hAO⟩
  exact ⟨⟨B, hBc, hB.eq_generateFrom⟩⟩

theorem norm_toOnePoint {E : Type*} [TopologicalSpace E] [T2Space E] (f : C₀(E, ℝ)) :
    ‖f.toOnePoint‖ = ‖f‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    cases x using OnePoint.rec with
    | infty => simp
    | coe x => exact f.toBCF.norm_coe_le_norm x
  · change ‖f.toBCF‖ ≤ ‖f.toOnePoint‖
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
      ContinuousMap.norm_coe_le_norm f.toOnePoint (x : OnePoint E)

theorem isometry_toOnePoint {E : Type*} [TopologicalSpace E] [T2Space E] :
    Isometry (ZeroAtInftyContinuousMap.toOnePoint : C₀(E, ℝ) → C(OnePoint E, ℝ)) := by
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← ZeroAtInftyContinuousMap.toOnePoint_sub, norm_toOnePoint]

variable [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]

theorem PointwiseData.aestronglyMeasurable_operator_toNNReal (f : C₀(E, ℝ)) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun t : ℝ => hP.operator t.toNNReal f) μ := by
  let := secondCountable_onePoint E
  let a (t : ℝ) : C₀(E, ℝ) := hP.operator t.toNNReal f
  apply isometry_toOnePoint.isEmbedding.aestronglyMeasurable_comp_iff.mp
  have hm : Measurable (fun t => (a t).toOnePoint) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    cases x using OnePoint.rec with
    | infty => exact measurable_const
    | coe x =>
      simpa only [a, ZeroAtInftyContinuousMap.toOnePoint_coe, hP.operator_apply, Function.comp_def] using
        (hP.time f x).measurable.comp continuous_real_toNNReal.measurable
  exact hm.aestronglyMeasurable

theorem intervalIntegrable_operator (f : C₀(E, ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => hP.operator s.toNNReal f) volume a b := by
  rw [intervalIntegrable_iff]
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ι a b)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono uIoc_subset_uIcc).trans_lt
      (isCompact_uIcc.measure_lt_top (μ := (volume : Measure ℝ)))).ne
  exact (integrable_const ‖f‖).mono' (hP.aestronglyMeasurable_operator_toNNReal f _)
    (Eventually.of_forall fun t => hP.norm_operator_apply_le t.toNNReal f)

noncomputable def timeIntegral (r : Time) (f : C₀(E, ℝ)) : C₀(E, ℝ) :=
  ∫ s in 0..(r : ℝ), hP.operator s.toNNReal f

theorem operator_timeIntegral (r t : Time) (f : C₀(E, ℝ)) :
    hP.operator t (timeIntegral hP r f) =
      ∫ s in (t : ℝ)..(t : ℝ)+(r : ℝ), hP.operator s.toNNReal f := by
  let u (s : ℝ) := hP.operator s.toNNReal f
  rw [timeIntegral, ← (hP.operator t).intervalIntegral_comp_comm (intervalIntegrable_operator hP f _ _)]
  have ht := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (r : ℝ)) u (t : ℝ)
  rw [zero_add, add_comm (r : ℝ) (t : ℝ)] at ht
  change (∫ s in 0..(r : ℝ), hP.operator t (u s)) = ∫ s in (t : ℝ)..(t : ℝ)+(r : ℝ), u s
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le r.coe_nonneg] at hs
  have hs₀ : 0 ≤ s := hs.1
  change hP.operator t (hP.operator s.toNNReal f) = hP.operator (s+(t : ℝ)).toNNReal f
  rw [Real.toNNReal_add hs₀ t.coe_nonneg, Real.toNNReal_coe, add_comm s.toNNReal,
    hP.operator_add, ContinuousLinearMap.comp_apply]

theorem norm_operator_timeIntegral_sub (r t : Time) (f : C₀(E, ℝ)) :
    ‖hP.operator t (timeIntegral hP r f) - timeIntegral hP r f‖ ≤ (t : ℝ) * (2 * ‖f‖) := by
  let u (s : ℝ) := hP.operator s.toNNReal f
  let a := (r : ℝ)
  let b := (t : ℝ)
  have hb₀ : 0 ≤ b := t.coe_nonneg
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_operator hP f 0 b) (intervalIntegrable_operator hP f b (b+a))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_operator hP f 0 a) (intervalIntegrable_operator hP f a (a+b))
  rw [show b+a = a+b by ring] at h₁
  have he : (∫ s in b..a+b, u s) - (∫ s in 0..a, u s) =
      (∫ s in a..a+b, u s) - (∫ s in 0..b, u s) := by
    calc
      _ = ((∫ s in 0..b, u s) + (∫ s in b..a+b, u s)) - (∫ s in 0..a, u s) - (∫ s in 0..b, u s) := by abel
      _ = ((∫ s in 0..a, u s) + (∫ s in a..a+b, u s)) - (∫ s in 0..a, u s) - (∫ s in 0..b, u s) := by
        rw [h₁, h₂]
      _ = _ := by abel
  have hbound (c d : ℝ) : ‖∫ s in c..d, u s‖ ≤ ‖f‖ * |d-c| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hP.norm_operator_apply_le _ _)
  rw [operator_timeIntegral, timeIntegral]
  change ‖(∫ s in b..b+a, u s) - (∫ s in 0..a, u s)‖ ≤ b * (2 * ‖f‖)
  rw [show b+a = a+b by ring, he]
  refine (norm_sub_le _ _).trans ((add_le_add (hbound a (a+b)) (hbound 0 b)).trans ?_)
  rw [add_sub_cancel_left, sub_zero, abs_of_nonneg hb₀]
  ring_nf
  exact le_rfl

theorem tendsto_dual_operator_zero (F : C₀(E, ℝ) →L[ℝ] ℝ) (f : C₀(E, ℝ)) :
    Tendsto (fun t => F (hP.operator t f)) (𝓝 0) (𝓝 (F f)) := by
  obtain ⟨μ, ν, hμ, hν, hF⟩ := BoundaryLift.exists_signed_measure_representation F
  let := hμ
  let := hν
  have ht (ρ : Measure E) [IsFiniteMeasure ρ] :
      Tendsto (fun t => ∫ x, hP.operator t f x ∂ρ) (𝓝 0) (𝓝 (∫ x, f x ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := ρ) (fun _ => ‖f‖)
      (Eventually.of_forall fun t => (hP.operator t f).continuous.measurable.aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun x =>
        ((hP.operator t f).toBCF.norm_coe_le_norm x).trans (hP.norm_operator_apply_le t f))
      (integrable_const _) (Eventually.of_forall fun x => ?_)
    simpa only [hP.operator_apply, Q.zero, kernelAction, Kernel.id_apply,
      integral_dirac] using (hP.time f x).tendsto 0
  simp_rw [hF]
  exact (ht μ).sub (ht ν)

def strongAtZeroSubmodule : Submodule ℝ C₀(E, ℝ) where
  carrier := {f | Tendsto (fun t => hP.operator t f) (𝓝 0) (𝓝 f)}
  zero_mem' := by simp
  add_mem' hf hg := by
    change Tendsto _ (𝓝 0) (𝓝 _) at hf hg ⊢
    simpa only [map_add] using hf.add hg
  smul_mem' r f hf := by
    change Tendsto _ (𝓝 0) (𝓝 _) at hf ⊢
    simpa only [map_smul] using hf.const_smul r

theorem timeIntegral_mem_strongAtZero (r : Time) (f : C₀(E, ℝ)) :
    timeIntegral hP r f ∈ strongAtZeroSubmodule hP := by
  change Tendsto (fun t => hP.operator t (timeIntegral hP r f)) (𝓝 0) (𝓝 (timeIntegral hP r f))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_operator_timeIntegral_sub hP r t f) ?_
  simpa only [NNReal.coe_zero, zero_mul] using (NNReal.continuous_coe.tendsto 0).mul_const (2 * ‖f‖)

theorem dense_strongAtZero : Dense (strongAtZeroSubmodule hP : Set C₀(E, ℝ)) := by
  apply BoundaryLift.submodule_dense_of_annihilator
  intro F hF
  ext f
  change F f = 0
  let u (s : ℝ) := hP.operator s.toNNReal f
  have hg (r : Time) : F (timeIntegral hP r f) = 0 := hF _ (timeIntegral_mem_strongAtZero hP r f)
  have hc : ContinuousAt (fun s => F (u s)) 0 := by
    have h : Tendsto Real.toNNReal (𝓝 (0 : ℝ)) (𝓝 (0 : Time)) := by
      simpa only [Real.toNNReal_zero] using continuous_real_toNNReal.tendsto 0
    simpa only [ContinuousAt, u, Function.comp_def, Real.toNNReal_zero, hP.operator_zero,
      ContinuousLinearMap.id_apply] using (tendsto_dual_operator_zero hP F f).comp h
  have hm : AEStronglyMeasurable (fun s => F (u s)) volume :=
    F.continuous.comp_aestronglyMeasurable (hP.aestronglyMeasurable_operator_toNNReal f volume)
  have hi : IntervalIntegrable (fun s => F (u s)) volume 0 0 := IntervalIntegrable.refl
  have hderiv := intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurableAtFilter hc
  have ht := hderiv.tendsto_slope_zero_right
  have hu₀ : F (u 0) = F f := by simp [u, hP.operator_zero]
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, hu₀] at ht
  have he : (fun s : ℝ => s⁻¹ • (∫ x in 0..s, F (u x))) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    change 0 < s at hs
    rw [F.intervalIntegral_comp_comm (intervalIntegrable_operator hP f 0 s)]
    have hv := hg s.toNNReal
    rw [timeIntegral, Real.coe_toNNReal s hs.le] at hv
    change s⁻¹ • F (∫ x in 0..s, hP.operator x.toNNReal f) = 0
    rw [hv, smul_zero]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

/-- The pointwise Feller condition is norm-strong at zero on each C₀ test. -/
theorem PointwiseData.tendsto_operator_zero_norm (f : C₀(E, ℝ)) :
    Tendsto (fun t => hP.operator t f) (𝓝 0) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp (dense_strongAtZero hP f)
    (ε / 3) (by positivity)
  have hdiff : ‖f-g‖ < ε/3 := by rwa [dist_eq_norm] at hdist
  have ht := Metric.tendsto_nhds.mp (show Tendsto (fun t => hP.operator t g) (𝓝 0) (𝓝 g) from hg)
    (ε/3) (by positivity)
  filter_upwards [ht] with t htg
  have hcon : dist (hP.operator t f) (hP.operator t g) < ε/3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (hP.norm_operator_apply_le t (f-g)).trans_lt hdiff
  have hgf : dist g f < ε/3 := by simpa only [dist_comm] using hdist
  have htriangle := (dist_triangle (hP.operator t f) (hP.operator t g) f).trans
    (add_le_add le_rfl (dist_triangle (hP.operator t g) g f))
  linarith


include hP in
/-- Native norm-C₀ Feller property, with the actual kernel family retained. -/
theorem PointwiseData.isFeller : IsFeller Q := by
  intro f
  exact ⟨fun t => hP.operator t f, fun t x => hP.operator_apply t f x,
    hP.tendsto_operator_zero_norm f⟩

end HuaPickrell.MatrixProcessFellerSupport
