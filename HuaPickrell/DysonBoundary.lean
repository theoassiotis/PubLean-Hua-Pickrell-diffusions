module

public import HuaPickrell.DysonBoundaryInvariant
public import HuaPickrell.DysonGaussianKernelsSemigroup
public import HuaPickrell.DysonGaussianKernelsFeller
public import HuaPickrell.DysonGaussianKernelsInvariant
public import HuaPickrell.DysonGaussianIdentification

/-! The unitary Dyson and Dyson–Ornstein–Uhlenbeck semigroups of §5.2,
intertwined at every finite rank and with their deterministic boundary lifts. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ProbabilityTheory ZeroAtInfty
open HuaPickrell.OrbitalBoundary
open InterlacingDiffusions

namespace HuaPickrell.Dyson

theorem GaussianClock.finiteCompatible (C : GaussianClock) :
    FiniteCompatible SpectralLink.kernel C.rowSemigroup :=
  fun k t => (C.adjacent k t).symm

/-- The finite Gaussian kernel on the closed chamber is determined by its
restriction to strict starts and continuity against `C₀` tests. -/
theorem GaussianClock.rowKernel_eq_of_strict (C : GaussianClock) (k : ℕ) (t : Time)
    (K : Kernel (Chamber (k+1)) (Chamber (k+1))) [IsMarkovKernel K]
    (hContinuous : ∀ f : C₀(Chamber (k+1), ℝ), Continuous (kernelAction K f))
    (hStrict : ∀ x : Chamber (k+1), Strict x → K x = (C.rowSemigroup k).kernel t x) :
    K = (C.rowSemigroup k).kernel t := by
  let := (C.rowSemigroup k).isMarkov t
  apply BoundaryHP.chamberKernel_ext_of_c0
  intro f x
  obtain ⟨g, hg, _⟩ := C.rowSemigroup_isFeller k f
  have hc : Continuous (kernelAction ((C.rowSemigroup k).kernel t) f) := by
    rw [← funext (hg t)]
    exact (g t).continuous
  have hEq := Continuous.ext_on (dense_setOf_strict (k+1)) (hContinuous f) hc (fun y hy => by
    unfold kernelAction
    rw [hStrict y hy])
  exact congrFun hEq x

theorem GaussianClock.boundaryIntertwines (C : GaussianClock) (k : ℕ) (t : Time) :
    (orbitalLink k).comp (C.boundarySemigroup.kernel t) =
      ((C.rowSemigroup k).kernel t).comp (orbitalLink k) := by
  ext w : 1
  rw [Kernel.comp_apply, Kernel.comp_apply, C.boundarySemigroup_kernel, Measure.dirac_bind (orbitalLink k).measurable]
  exact (rowGaussianKernel_boundary k (C.scale t) (C.variance t) w).symm

theorem GaussianClock.boundaryCompatible (C : GaussianClock) :
    BoundaryCompatible orbitalLink C.rowSemigroup C.boundarySemigroup := by
  intro k t f w
  let := C.boundarySemigroup.isMarkov t
  let := (C.rowSemigroup k).isMarkov t
  rw [← BoundaryLift.kernelAction_comp, ← BoundaryLift.kernelAction_comp,
    C.boundaryIntertwines k t]

/-- The deterministic boundary semigroup is the unique lift compatible
with all canonical orbital links. -/
theorem GaussianClock.unique_boundarySemigroup (C : GaussianClock) :
    ∃! Q : MarkovSemigroup Boundary, IsFeller Q ∧
      ∀ k t, (orbitalLink k).comp (Q.kernel t) = ((C.rowSemigroup k).kernel t).comp (orbitalLink k) := by
  refine ⟨C.boundarySemigroup, ⟨C.boundarySemigroup_isFeller, C.boundaryIntertwines⟩, ?_⟩
  intro Q hQ
  obtain ⟨_, _, h⟩ := BoundaryMatrix.boundaryClassificationInput orbitalLink
    BoundaryMatrix.orbitalLink_isBoundaryLink
  exact BoundaryLift.compatible_semigroup_unique h hQ.2 C.boundaryIntertwines

/-- Standard Brownian finite transition, with scalar variance equal to
elapsed physical time. -/
theorem brownianRow_kernel_strict (k : ℕ) (t : Time) (ht : 0 < t)
    (x : StrictY (k+1)) :
    (brownianClock.rowSemigroup k).kernel t ⟨x.val,x.property.monotone⟩ =
      (gaussianDyson (k+1) t x).map (fun y => (⟨y.val,y.property.monotone⟩ : Chamber (k+1))) := by
  have hx : dilateStrictRow (1 : Time) zero_lt_one x = x := by
    apply Subtype.ext
    funext i
    simp [dilateStrictRow]
  change rowGaussianKernel k 1 t ⟨x.val,x.property.monotone⟩ = _
  rw [rowGaussianKernel_eq_gaussianDyson_of_strict k 1 t zero_lt_one ht x, hx]

theorem ouVariance_pos {c : ℝ} (hc : 0 < c) {t : Time} (ht : 0 < t) :
    0 < ouVariance c t := by
  have ha : (ouScale c t : ℝ) < 1 := by
    rw [ouScale_coe, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (NNReal.coe_pos.mpr ht)
  have hs : (ouScale c t : ℝ)^2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ha (ouScale c t).coe_nonneg (by decide : 2 ≠ 0)
  exact Real.toNNReal_pos.mpr (div_pos (sub_pos.mpr hs) (by positivity))

/-- The OU Mehler transition is the Dyson Gaussian kernel at the dilated
source row and the accumulated variance. -/
theorem ornsteinUhlenbeckRow_kernel_strict (c : ℝ) (hc : 0 < c) (k : ℕ)
    (t : Time) (ht : 0 < t) (x : StrictY (k+1)) :
    ((ornsteinUhlenbeckClock c hc).rowSemigroup k).kernel t ⟨x.val,x.property.monotone⟩ =
      (gaussianDyson (k+1) (ouVariance c t) (dilateStrictRow (ouScale c t) (ouScale_pos c t) x)).map
        (fun y => (⟨y.val,y.property.monotone⟩ : Chamber (k+1))) :=
  rowGaussianKernel_eq_gaussianDyson_of_strict k (ouScale c t) (ouVariance c t)
    (ouScale_pos c t) (ouVariance_pos hc ht) x

/-- The unique finite-rank OU equilibrium is the ordered spectrum of the
centered Hermitian GUE with diagonal variance `1/(2*c)`. -/
theorem ornsteinUhlenbeckRow_equilibrium_entryLaw (c : ℝ) (hc : 0 < c) (k : ℕ) :
    (gaussianRowLaw k (ouEquilibriumVariance c) : Measure (Chamber (k+1))) =
      (DysonReuse.denseGUEEntryLaw (k+1) 0 (1 / (2*c))).map
        (orderedSpectrum ∘ MatrixProcess.nativeHermitianEquiv (k+1)) := by
  have hq : 0 < ouEquilibriumVariance c :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (by positivity))
  change (gaussianCorner k (ouEquilibriumVariance c) : Measure (Hermitian (k+1))).map
    orderedSpectrum = _
  rw [gaussianCorner_eq_denseGUEEntryLaw k (ouEquilibriumVariance c) hq,
    Measure.map_map (MatrixProcess.continuous_orderedSpectrum (k+1)).measurable
      (MatrixProcess.nativeHermitianEquiv (k+1)).measurable,
    ouEquilibriumVariance_coe hc, one_div]

/-- Proposition 5.5. The actual boundary transition is deterministic:
only the Gaussian residual grows, at rate one in the original clock. -/
theorem proposition55 (t : Time) (w : Boundary) :
    let z := brownianClock.flow t w
    brownianClock.boundarySemigroup.kernel t w = Measure.dirac z ∧
      z.val.1 = w.val.1 ∧ z.val.2.1 = w.val.2.1 ∧ z.val.2.2.1 = w.val.2.2.1 ∧
      z.gamma2 = w.gamma2 + (t : ℝ) := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [GaussianClock.flow, brownianClock, affineBoundaryPoint]
  · funext i
    simp [GaussianClock.flow, brownianClock, affineBoundaryPoint]
  · simp [GaussianClock.flow, brownianClock, affineBoundaryPoint]
  · simp [GaussianClock.flow, brownianClock]

theorem ouScale_sq_coe (c : ℝ) (t : Time) :
    (ouScale c t : ℝ)^2 = Real.exp (-2*c*(t : ℝ)) := by
  rw [ouScale_coe, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- At any positive damping, the boundary Mehler transition has the
deterministic coordinate solution displayed in §5.2. -/
theorem ornsteinUhlenbeck_boundary_coordinates (c : ℝ) (hc : 0 < c)
    (t : Time) (w : Boundary) :
    let C := ornsteinUhlenbeckClock c hc
    let z := C.flow t w
    C.boundarySemigroup.kernel t w = Measure.dirac z ∧
      z.val.1 = (fun i => Real.exp (-c*(t : ℝ)) * w.val.1 i) ∧
      z.val.2.1 = (fun i => Real.exp (-c*(t : ℝ)) * w.val.2.1 i) ∧
      z.val.2.2.1 = Real.exp (-c*(t : ℝ)) * w.val.2.2.1 ∧
      z.gamma2 = Real.exp (-2*c*(t : ℝ)) * w.gamma2 +
        (1 - Real.exp (-2*c*(t : ℝ))) / (2*c) := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [GaussianClock.flow, ornsteinUhlenbeckClock, affineBoundaryPoint]
  · funext i
    simp [GaussianClock.flow, ornsteinUhlenbeckClock, affineBoundaryPoint]
  · simp [GaussianClock.flow, ornsteinUhlenbeckClock, affineBoundaryPoint]
  · simp only [GaussianClock.flow, ornsteinUhlenbeckClock, gamma2_affineBoundaryPoint,
      ouVariance_coe hc, ouScale_sq_coe]

end HuaPickrell.Dyson
