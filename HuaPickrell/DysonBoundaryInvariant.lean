module

public import HuaPickrell.DysonBoundaryFlow

/-! Invariant-law conclusions of §5.2 from the deterministic flows. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ZeroAtInfty ProbabilityTheory CompactlySupported

namespace HuaPickrell.Dyson

theorem GaussianClock.invariant_map (C : GaussianClock) (ν : ProbabilityMeasure Boundary)
    (hν : IsInvariant C.boundarySemigroup ν) (t : Time) :
    (ν : Measure Boundary).map (C.flow t) = ν := by
  have hm : Measurable (C.flow t) := (C.continuous_flow_at t).measurable
  have h := hν t
  change Kernel.deterministic (C.flow t) hm ∘ₘ (ν : Measure Boundary) = ν at h
  rwa [Measure.deterministic_comp_eq_map hm] at h

/-- The drift in the total quadratic coordinate excludes any invariant
probability for the Dyson Brownian boundary flow. -/
theorem brownianBoundary_no_invariant :
    ¬ ∃ ν : ProbabilityMeasure Boundary, IsInvariant brownianClock.boundarySemigroup ν := by
  rintro ⟨ν, hν⟩
  let S (n : ℕ) : Set Boundary := {w | w.val.2.2.2 ≤ (n : ℝ)}
  have hMeas (n : ℕ) : MeasurableSet (S n) := measurableSet_le
    (show Continuous (fun w : Boundary => w.val.2.2.2) by fun_prop).measurable measurable_const
  have hzero (n : ℕ) : (ν : Measure Boundary) (S n) = 0 := by
    let t : Time := (n : Time) + 1
    have hpre : brownianClock.flow t ⁻¹' S n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have h : w.val.2.2.2 + ((n : ℝ) + 1) ≤ (n : ℝ) := by
        simpa [S, t, GaussianClock.flow, brownianClock, affineBoundaryPoint] using hw
      linarith [Boundary.delta_nonneg w]
    have h := congrArg (fun μ : Measure Boundary => μ (S n)) (brownianClock.invariant_map ν hν t)
    rw [Measure.map_apply
      (brownianClock.continuous_flow_at t).measurable
      (hMeas n), hpre, measure_empty] at h
    exact h.symm
  have hCover : (⋃ n, S n) = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨n, hn⟩ := exists_nat_ge w.val.2.2.2
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hu := measure_iUnion_le (μ := (ν : Measure Boundary)) S
  rw [hCover, measure_univ] at hu
  simp [hzero] at hu

/-- The pure Gaussian stationary point of the OU boundary flow. -/
def ouEquilibriumVariance (c : ℝ) : Time := ((2*c)⁻¹).toNNReal

@[simp] theorem ouEquilibriumVariance_coe {c : ℝ} (hc : 0 < c) :
    (ouEquilibriumVariance c : ℝ) = (2*c)⁻¹ :=
  Real.coe_toNNReal _ (inv_nonneg.mpr (by positivity))

theorem ornsteinUhlenbeck_flow_fixed {c : ℝ} (hc : 0 < c) (t : Time) :
    (ornsteinUhlenbeckClock c hc).flow t (gaussianPoint (ouEquilibriumVariance c)) =
      gaussianPoint (ouEquilibriumVariance c) := by
  change affineBoundaryPoint (ouScale c t) (ouVariance c t)
    (gaussianPoint (ouEquilibriumVariance c)) = _
  rw [affineBoundaryPoint_gaussianPoint]
  congr 1
  apply Subtype.ext
  change ((ouScale c t ^ 2 * ouEquilibriumVariance c + ouVariance c t : Time) : ℝ) =
    (ouEquilibriumVariance c : ℝ)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, ouVariance_coe hc, ouEquilibriumVariance_coe hc]
  ring

theorem tendsto_ouScale_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (ouScale c) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  apply NNReal.tendsto_coe.mp
  simpa only [ouScale_coe, NNReal.coe_zero, Function.comp_def] using
    Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_neg_of_pos hc))

theorem tendsto_ouVariance_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (ouVariance c) atTop (𝓝 (ouEquilibriumVariance c)) := by
  have hScale := NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_ouScale_atTop hc)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hScale.pow 2) |>.div_const (2*c)
  apply NNReal.tendsto_coe.mp
  simpa only [ouVariance_coe hc, ouEquilibriumVariance_coe hc, NNReal.coe_zero, Function.comp_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_div] using h

@[simp] theorem affineBoundaryPoint_zero (q : Time) (w : Boundary) :
    affineBoundaryPoint 0 q w = gaussianPoint q := by
  apply Subtype.ext
  change (_, _, _, _) = (_, _, _, _)
  simp

/-- All boundary paths of the OU flow converge to the stationary point. -/
theorem tendsto_ornsteinUhlenbeck_flow {c : ℝ} (hc : 0 < c) (w : Boundary) :
    Tendsto (fun t => (ornsteinUhlenbeckClock c hc).flow t w) atTop
      (𝓝 (gaussianPoint (ouEquilibriumVariance c))) := by
  have h := (tendsto_ouScale_atTop hc).prodMk_nhds
    ((tendsto_ouVariance_atTop hc).prodMk_nhds (tendsto_const_nhds (x := w)))
  have h' := (continuous_affineBoundaryPoint.continuousAt.tendsto.comp h)
  simpa only [Function.comp_def, affineBoundaryPoint_zero, GaussianClock.flow,
    ornsteinUhlenbeckClock] using h'

def ouEquilibrium (c : ℝ) : ProbabilityMeasure Boundary :=
  ⟨Measure.dirac (gaussianPoint (ouEquilibriumVariance c)), inferInstance⟩

theorem ornsteinUhlenbeckBoundary_unique_invariant {c : ℝ} (hc : 0 < c) :
    IsUniqueInvariant (ornsteinUhlenbeckClock c hc).boundarySemigroup (ouEquilibrium c) := by
  let C := ornsteinUhlenbeckClock c hc
  let w := gaussianPoint (ouEquilibriumVariance c)
  have hm (t : Time) : Measurable (C.flow t) :=
    (C.continuous_flow_at t).measurable
  constructor
  · intro t
    change Kernel.deterministic (C.flow t) (hm t) ∘ₘ Measure.dirac w = Measure.dirac w
    rw [Measure.deterministic_comp_eq_map (hm t), Measure.map_dirac' (hm t),
      ornsteinUhlenbeck_flow_fixed hc t]
  · intro ν hν
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let g := f.toBoundedContinuousFunction
    have hInt (t : Time) : (∫ z, f (C.flow t z) ∂(ν : Measure Boundary)) =
        ∫ z, f z ∂(ν : Measure Boundary) := by
      rw [← integral_map (f := fun z : Boundary => f z) (hm t).aemeasurable f.continuous.aestronglyMeasurable,
        C.invariant_map ν hν t]
    have hLim : Tendsto (fun t => ∫ z, f (C.flow t z) ∂(ν : Measure Boundary))
        atTop (𝓝 (∫ _ : Boundary, f w ∂(ν : Measure Boundary))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ : Boundary => ‖g‖)
      · exact Eventually.of_forall fun t => (f.continuous.measurable.comp (hm t)).aestronglyMeasurable
      · exact Eventually.of_forall fun t => Eventually.of_forall fun z => g.norm_coe_le_norm (C.flow t z)
      · exact integrable_const _
      · exact Eventually.of_forall fun z =>
          f.continuous.continuousAt.tendsto.comp (tendsto_ornsteinUhlenbeck_flow hc z)
    simp only [hInt, integral_const, probReal_univ, one_smul] at hLim
    have hEq := tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : Time => ∫ z, f z ∂(ν : Measure Boundary))
        atTop (𝓝 (∫ z, f z ∂(ν : Measure Boundary)))) hLim
    change (∫ z, f z ∂(ν : Measure Boundary)) = ∫ z, f z ∂Measure.dirac w
    rwa [integral_dirac]

end HuaPickrell.Dyson
