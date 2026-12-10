module

public import HuaPickrell.DysonBoundaryCoordinates
public import HuaPickrell.BoundaryTopology
public import HuaPickrell.MatrixProcessFellerSupport
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The deterministic boundary flows of §5.2 and their Feller property. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ZeroAtInfty ProbabilityTheory

namespace HuaPickrell.Dyson

/-- Positive dilation and nonnegative accumulated variance, with the two
composition laws of an affine Gaussian semigroup. -/
structure GaussianClock where
  scale : Time → Time
  variance : Time → Time
  continuous_scale : Continuous scale
  continuous_variance : Continuous variance
  scale_pos : ∀ t, 0 < scale t
  scale_zero : scale 0 = 1
  variance_zero : variance 0 = 0
  scale_add : ∀ t u, scale (t+u) = scale u * scale t
  variance_add : ∀ t u, variance (t+u) = scale u ^ 2 * variance t + variance u

/-- Standard Brownian time, with no dilation. -/
def brownianClock : GaussianClock where
  scale _ := 1
  variance t := t
  continuous_scale := continuous_const
  continuous_variance := continuous_id
  scale_pos _ := zero_lt_one
  scale_zero := rfl
  variance_zero := rfl
  scale_add _ _ := (one_mul _).symm
  variance_add _ _ := by simp

def ouScale (c : ℝ) (t : Time) : Time := (Real.exp (-c * (t : ℝ))).toNNReal

@[simp] theorem ouScale_coe (c : ℝ) (t : Time) :
    (ouScale c t : ℝ) = Real.exp (-c * (t : ℝ)) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

theorem ouScale_pos (c : ℝ) (t : Time) : 0 < ouScale c t := by
  exact Real.toNNReal_pos.mpr (Real.exp_pos _)

theorem continuous_ouScale (c : ℝ) : Continuous (ouScale c) :=
  continuous_real_toNNReal.comp (Real.continuous_exp.comp (NNReal.continuous_coe.const_mul (-c)))

@[simp] theorem ouScale_zero (c : ℝ) : ouScale c 0 = 1 := by
  apply Subtype.ext
  simp

theorem ouScale_add (c : ℝ) (t u : Time) : ouScale c (t+u) = ouScale c u * ouScale c t := by
  apply Subtype.ext
  change (ouScale c (t+u) : ℝ) = ((ouScale c u * ouScale c t : Time) : ℝ)
  simp only [ouScale_coe, NNReal.coe_add, NNReal.coe_mul, mul_add, Real.exp_add]
  exact mul_comm _ _

def ouVariance (c : ℝ) (t : Time) : Time :=
  ((1 - (ouScale c t : ℝ)^2) / (2*c)).toNNReal

theorem ouScale_le_one {c : ℝ} (hc : 0 < c) (t : Time) : ouScale c t ≤ 1 := by
  change (ouScale c t : ℝ) ≤ 1
  rw [ouScale_coe, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) t.coe_nonneg

theorem ouVariance_coe {c : ℝ} (hc : 0 < c) (t : Time) :
    (ouVariance c t : ℝ) = (1 - (ouScale c t : ℝ)^2) / (2*c) := by
  have ha : (ouScale c t : ℝ) ≤ 1 := ouScale_le_one hc t
  have hb : (ouScale c t : ℝ)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (ouScale c t).coe_nonneg ha 2
  exact Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hb) (by positivity))

theorem continuous_ouVariance (c : ℝ) : Continuous (ouVariance c) :=
  continuous_real_toNNReal.comp
    ((continuous_const.sub ((NNReal.continuous_coe.comp (continuous_ouScale c)).pow 2)).div_const _)

@[simp] theorem ouVariance_zero (c : ℝ) : ouVariance c 0 = 0 := by simp [ouVariance]

theorem ouVariance_add {c : ℝ} (hc : 0 < c) (t u : Time) :
    ouVariance c (t+u) = ouScale c u ^ 2 * ouVariance c t + ouVariance c u := by
  apply Subtype.ext
  change (ouVariance c (t+u) : ℝ) = ((ouScale c u ^ 2 * ouVariance c t + ouVariance c u : Time) : ℝ)
  simp only [ouVariance_coe hc, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, ouScale_add]
  ring

/-- The original clock of the stationary Dyson–Ornstein–Uhlenbeck process. -/
def ornsteinUhlenbeckClock (c : ℝ) (hc : 0 < c) : GaussianClock where
  scale := ouScale c
  variance := ouVariance c
  continuous_scale := continuous_ouScale c
  continuous_variance := continuous_ouVariance c
  scale_pos := ouScale_pos c
  scale_zero := ouScale_zero c
  variance_zero := ouVariance_zero c
  scale_add := ouScale_add c
  variance_add := ouVariance_add hc

def GaussianClock.flow (C : GaussianClock) (t : Time) (w : Boundary) : Boundary :=
  affineBoundaryPoint (C.scale t) (C.variance t) w

theorem GaussianClock.continuous_flow (C : GaussianClock) :
    Continuous (fun tw : Time × Boundary => C.flow tw.1 tw.2) :=
  continuous_affineBoundaryPoint.comp ((C.continuous_scale.comp continuous_fst).prodMk
    ((C.continuous_variance.comp continuous_fst).prodMk continuous_snd))

theorem GaussianClock.continuous_flow_at (C : GaussianClock) (t : Time) : Continuous (C.flow t) :=
  C.continuous_flow.comp (continuous_const.prodMk continuous_id)

@[simp] theorem GaussianClock.flow_zero (C : GaussianClock) (w : Boundary) : C.flow 0 w = w := by
  rw [GaussianClock.flow, C.scale_zero, C.variance_zero, affineBoundaryPoint_one_zero]

theorem GaussianClock.flow_add (C : GaussianClock) (t u : Time) (w : Boundary) :
    C.flow (t+u) w = C.flow u (C.flow t w) := by
  unfold GaussianClock.flow
  rw [C.scale_add, C.variance_add, affineBoundaryPoint_comp]

theorem isProperMap_affineBoundaryPoint (a q : Time) (ha : 0 < a) :
    IsProperMap (affineBoundaryPoint a q) := by
  have hcont : Continuous (affineBoundaryPoint a q) :=
    continuous_affineBoundaryPoint.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hcont, ?_⟩
  intro K hK
  obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn
    (show Continuous (fun w : Boundary => w.val.2.2.1) by fun_prop).continuousOn
  obtain ⟨R₂, hR₂⟩ := hK.exists_bound_of_continuousOn
    (show Continuous (fun w : Boundary => w.val.2.2.2) by fun_prop).continuousOn
  have haR : (0 : ℝ) < a := NNReal.coe_pos.mpr ha
  let R := max (R₁ / (a : ℝ)) (R₂ / (a : ℝ)^2)
  have hCompact := Boundary.isCompact_gamma1_delta_le R
  refine hCompact.of_isClosed_subset (hK.isClosed.preimage hcont) ?_
  intro w hw
  have h₁ : |(a : ℝ) * w.val.2.2.1| ≤ R₁ := by
    simpa only [Real.norm_eq_abs, affineBoundaryPoint] using hR₁ (affineBoundaryPoint a q w) hw
  have h₂ : |(a : ℝ)^2 * w.val.2.2.2 + (q : ℝ)| ≤ R₂ := by
    simpa only [Real.norm_eq_abs, affineBoundaryPoint] using hR₂ (affineBoundaryPoint a q w) hw
  rw [abs_mul, abs_of_nonneg a.coe_nonneg] at h₁
  refine ⟨((le_div_iff₀ haR).mpr ?_).trans (le_max_left _ _),
    ((le_div_iff₀ (sq_pos_of_pos haR)).mpr ?_).trans (le_max_right _ _)⟩
  · simpa only [mul_comm] using h₁
  · calc
      _ = (a : ℝ)^2 * w.val.2.2.2 := mul_comm _ _
      _ ≤ (a : ℝ)^2 * w.val.2.2.2 + (q : ℝ) := le_add_of_nonneg_right q.coe_nonneg
      _ ≤ _ := (le_abs_self _).trans h₂

/-- The boundary semigroup with deterministic transitions along the flow. -/
def GaussianClock.boundarySemigroup (C : GaussianClock) : MarkovSemigroup Boundary where
  kernel t := Kernel.deterministic (C.flow t) (C.continuous_flow_at t).measurable
  isMarkov _ := inferInstance
  zero := by
    rw [Kernel.id]
    congr 1
    exact funext C.flow_zero
  add t u := by
    rw [Kernel.deterministic_comp_deterministic]
    congr 1
    exact funext (C.flow_add t u)

@[simp] theorem GaussianClock.boundarySemigroup_kernel (C : GaussianClock) (t : Time)
    (w : Boundary) : C.boundarySemigroup.kernel t w = Measure.dirac (C.flow t w) := rfl

/-- The deterministic boundary kernels act strongly continuously on C₀. -/
theorem GaussianClock.boundarySemigroup_isFeller (C : GaussianClock) :
    IsFeller C.boundarySemigroup := by
  apply MatrixProcessFellerSupport.PointwiseData.isFeller
  constructor
  · intro t f
    have hp : IsProperMap (C.flow t) :=
      isProperMap_affineBoundaryPoint _ _ (C.scale_pos t)
    let e : CocompactMap Boundary Boundary :=
      ⟨⟨C.flow t, hp.continuous⟩, (isProperMap_iff_tendsto_cocompact.mp hp).2⟩
    refine ⟨f.comp e, fun w => ?_⟩
    rw [kernelAction, C.boundarySemigroup_kernel, integral_dirac]
    rfl
  · intro f w
    simp only [kernelAction, C.boundarySemigroup_kernel, integral_dirac]
    exact f.continuous.comp (C.continuous_flow.comp (continuous_id.prodMk continuous_const))

end HuaPickrell.Dyson
