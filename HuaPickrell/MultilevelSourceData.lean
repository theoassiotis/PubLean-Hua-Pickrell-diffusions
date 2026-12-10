module

public import HuaPickrell.MultilevelCoefficients
public import HuaPickrell.MultilevelDualDoob
public import HuaPickrell.MultilevelFibreSource
public import HuaPickrell.MultilevelScalarKernels
public import HuaPickrell.MultilevelTransitions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelProposition31Source
import Mathlib.Tactic

/-! The original unequal full-line source data for Hua–Pickrell. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

theorem hp_dual_affine (s : ℂ) (n : ℕ) :
    (fun x => deriv a x - drift s n x) =
      (fun x => ScalarGauge.dualSlope s n * x + ScalarGauge.dualIntercept s) := by
  funext x
  rw [(diffusion_hasDerivAt x).deriv]
  unfold drift ScalarGauge.dualSlope ScalarGauge.dualIntercept
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B r ω) inferInstance) (ℱ r) μ}
  (hNull : ∀ N : Set Ω, μ N = 0 → MeasurableSet[ℱ 0] N)

private theorem actualKM_map_of_affine {b : ℝ → ℝ} {c d : ℝ} {E : ScalarInteriorExhaustion whole 0}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b whole) (hb : b = fun x => c * x + d)
    {n : ℕ} {k : ℝ} (hk : 0 < k) (t : Time) (x : interiorStrictChamber whole n) :
    (actualFellerKMKernel F R hNull (mem_univ 0) hk t x).map (fullLineInteriorEquiv n) =
      interiorKM (ScalarGauge.density c d) n t (fullLineInteriorEquiv n x) := by
  subst b
  exact affine_actualKM_map F hNull hk t x

private theorem actualDoob_map_of_affine {b : ℝ → ℝ} {c d : ℝ} {E : ScalarInteriorExhaustion whole 0}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b whole) (hb : b = fun x => c * x + d)
    {n : ℕ} {k : ℝ} (hk : 0 < k) (t : Time) (rate : ℝ)
    (w : interiorStrictChamber whole n → ℝ≥0∞) (hw : Measurable w)
    (x : interiorStrictChamber whole n) :
    (actualFellerKMDoobKernel F R hNull (mem_univ 0) hk t (fellerDoobEigenvalue rate t) w x).map
        (fullLineInteriorEquiv n) =
      (interiorKM (ScalarGauge.density c d) n t (fullLineInteriorEquiv n x)).withDensity
        (fun y => ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) *
          w ((fullLineInteriorEquiv n).symm y) / w x) := by
  subst b
  exact affine_actualDoob_map F hNull hk t rate w hw x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 625000 in
theorem hp_lowerActual_eigen (s : ℂ) (n : ℕ) {E : ScalarInteriorExhaustion whole 0}
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n + 2) x) E hB ℱ hBa hind)
    {k : ℝ} (hk : 0 < k) (t : Time) (x : GTInteriorRow whole n) :
    (∫⁻ y, physicalLowerWeight s (n + 1) y ∂actualFellerKMKernel G
      (hp_fibre_regular s (n + 2)).dual hNull (mem_univ 0) hk t x) =
      fellerDoobEigenvalue (eigenvalue s (n + 2)) t * physicalLowerWeight s (n + 1) x := by
  let e := fullLineInteriorEquiv (n + 1)
  let R := hp_fibre_regular s (n + 2)
  change (∫⁻ y, lowerWeight s (n + 1) (e y) ∂
    actualFellerKMKernel G R.dual hNull (mem_univ 0) hk t x) = _
  rw [← lintegral_map (lowerWeight_measurable s (n + 1)) e.measurable,
    actualKM_map_of_affine hNull G R.dual (hp_dual_affine s (n + 2)) hk]
  exact lowerWeight_dualKM_eigen s (n + 1) t (e x)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 625000 in
theorem hp_lowerActual_kernel (s : ℂ) (n : ℕ) {E : ScalarInteriorExhaustion whole 0}
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n + 2) x) E hB ℱ hBa hind)
    {k : ℝ} (hk : 0 < k) (r t : Time) :
    (hpPhysicalTransitions s n).kernel r t =
      actualFellerKMDoobKernel G (hp_fibre_regular s (n + 2)).dual hNull (mem_univ 0) hk (t-r)
        (fellerDoobEigenvalue (eigenvalue s (n + 2)) (t-r)) (physicalLowerWeight s (n + 1)) := by
  ext1 x
  let e := fullLineInteriorEquiv (n + 1)
  let R := hp_fibre_regular s (n + 2)
  apply e.measurableEmbedding.map_injective
  rw [hpPhysicalTransitions_toInterior]
  change _ = (actualFellerKMDoobKernel G R.dual hNull (mem_univ 0) hk (t-r)
    (fellerDoobEigenvalue (eigenvalue s (n + 2)) (t-r)) (physicalLowerWeight s (n + 1)) x).map e
  rw [actualDoob_map_of_affine hNull G R.dual (hp_dual_affine s (n + 2)) hk _ _ _
    (measurable_physicalLowerWeight s (n + 1))]
  simp only [physicalLowerWeight, MeasurableEquiv.apply_symm_apply]
  exact (lowerWeight_dualDoob_eq_primalInterior s (n + 1) (t-r) (e x)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 625000 in
theorem hp_upperActual_kernel (s : ℂ) (n : ℕ) {E : ScalarInteriorExhaustion whole 0}
    (F : LifetimeScalarKernelFamily a (drift s (n + 2)) E hB ℱ hBa hind) (r t : Time) :
    (hpPhysicalTransitions s (n+1)).kernel r t =
      actualFellerKMDoobKernel F (hp_fibre_regular s (n + 2)) hNull (mem_univ 0) one_pos (t-r)
        (fellerDoobEigenvalue (eigenvalue s (n + 2)) (t-r)) (hpFibreNormalizer s (n + 1)) := by
  ext1 x
  let e := fullLineInteriorEquiv (n + 2)
  let R := hp_fibre_regular s (n + 2)
  let w := hpFibreNormalizer s (n + 1)
  have hw : Measurable w := by
    unfold w hpFibreNormalizer gtFibreNormalizer
    let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n + 1))
      (actualPhysicalDualSpeed_ne_top (I := whole) (a := a) (b := drift s (n + 2)) (c := 0) (k := 1))
    apply measurable_kernelNormalizer
    exact (measurable_physicalLowerWeight s (n + 1)).comp measurable_liveYProjection
  apply e.measurableEmbedding.map_injective
  rw [hpPhysicalTransitions_toInterior, primalInterior_eq_withDensity]
  change _ = (actualFellerKMDoobKernel F R hNull (mem_univ 0) one_pos (t-r)
    (fellerDoobEigenvalue (eigenvalue s (n + 2)) (t-r)) w x).map e
  have hb : drift s (n + 2) = fun x => ScalarGauge.primalSlope s (n + 2) * x + ScalarGauge.primalIntercept s := rfl
  rw [actualDoob_map_of_affine hNull F R hb one_pos _ _ _ hw]
  apply congrArg (Measure.withDensity (interiorKM (ScalarGauge.primalDensity s (n + 2))
    (n + 2) (t-r) (e x)))
  funext y
  rw [mul_div_assoc, mul_div_assoc, hpFibreNormalizer_ratio_interiorWeight s (n + 1) x (e.symm y)]
  rw [MeasurableEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Each adjacent pair satisfies the literal nonregular source hypotheses.
The two scalar lifetime families are the original families on one basis. -/
def hpNonregularSourceData (s : ℂ) (n : ℕ) (E : ScalarInteriorExhaustion whole 0)
    (F : LifetimeScalarKernelFamily a (drift s (n + 2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n + 2) x) E hB ℱ hBa hind) :
    GTNonregularSourceData B hB ℱ hBa hind (rowCoefficients s) (hpPhysicalTransitions s)
      (fun j => hpLowerLink s (j + 1)) n (rowRegularity s n) where
  left_inaccessible := rfl
  right_inaccessible := rfl
  charts := E
  primal := F
  dual := G
  null_complete := hNull
  dualL := ‖ScalarGauge.dualSlope s (n + 2)‖₊
  dual_drift_lipschitz := by
    change LipschitzOnWith _ (fun x => deriv a x - drift s (n + 2) x) whole
    rw [hp_dual_affine]
    exact (lipschitz_affine _ _).lipschitzOnWith
  rate := eigenvalue s (n + 2)
  lower_weight := physicalLowerWeight s (n + 1)
  lower_weight_measurable := measurable_physicalLowerWeight s (n + 1)
  lower_weight_pos_fin := fun x => lowerWeight_pos_finite s (n + 1) (fullLineInteriorEquiv (n + 1) x)
  lower_eigen := hp_lowerActual_eigen hNull s n G (one_div_pos.mpr (mul_pos (a_pos 0) one_pos))
  upper_normalizer_pos_fin := hpFibreNormalizer_pos_finite s (n + 1)
  lower_kernel := fun r t _ => hp_lowerActual_kernel hNull s n G
    (one_div_pos.mpr (mul_pos (a_pos 0) one_pos)) r t
  upper_kernel := fun r t _ => hp_upperActual_kernel hNull s n F r t
  lower_link := rfl

private theorem rankOnePrimal_interiorKM (s : ℂ) (t : Time) (x : Interior 1) :
    (ScalarGauge.primalInteriorSemigroup s 1).kernel t x =
      interiorKM (ScalarGauge.primalDensity s 1) 1 t x := by
  have hw (y : Interior 1) : interiorWeight 1 y = 1 := by
    unfold interiorWeight
    rw [vandermonde_eq_det, Matrix.det_fin_one]
    simp [Matrix.vandermonde]
  have he : eigenvalue s 1 = 0 := by simp [eigenvalue]
  rw [primalInterior_eq_withDensity]
  simp only [he, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, hw, mul_one, div_one]
  exact withDensity_one

include hNull in
theorem hp_rankOne_kernel (s : ℂ) {E : ScalarInteriorExhaustion whole 0}
    (F : LifetimeScalarKernelFamily a (drift s 1) E hB ℱ hBa hind)
    (r t : Time) :
    (hpPhysicalTransitions s 0).kernel r t =
      scalarBottomRowKernel (F.interiorTransition (hp_fibre_regular s 1) (t-r)) := by
  let R := hp_fibre_regular s 1
  have hb : drift s 1 = fun x => ScalarGauge.primalSlope s 1 * x + ScalarGauge.primalIntercept s := rfl
  rw [← actualFellerKMKernel_rankOne F R hNull (mem_univ 0) one_pos]
  ext1 x
  let e := fullLineInteriorEquiv 1
  apply e.measurableEmbedding.map_injective
  rw [hpPhysicalTransitions_toInterior, rankOnePrimal_interiorKM,
    actualKM_map_of_affine hNull F R hb one_pos]
  rfl

/-- The bottom original scalar diffusion satisfies the rank-one compatibility
on the very same Brownian driver, with no physical endpoint pushes. -/
theorem hpPhysicalBottomSource (s : ℂ) {E : ScalarInteriorExhaustion whole 0}
    (F : LifetimeScalarKernelFamily a (drift s 1) E hB ℱ hBa hind)
    (z : GTInteriorRow whole 0) :
    GTPhysicalBottomSource B hB ℱ hBa hind (hp_fibre_regular s 1) hNull z
      (hpPhysicalTransitions s 0) :=
  .nonregular F (mem_univ 0) one_pos (mem_univ 0)
    (affine_feller_endpoints (ScalarGauge.primalSlope s 1) (ScalarGauge.primalIntercept s)).1
    (affine_feller_endpoints (ScalarGauge.primalSlope s 1) (ScalarGauge.primalIntercept s)).2
    (fun r t _ => hp_rankOne_kernel hNull s F r t)

include hNull in
/-- The affine Hua–Pickrell coefficients produce both actual lifetime
families used by the adjacent reflected-array theorem. -/
theorem hpLiteralSourceAdjacent (s : ℂ) (n : ℕ) :
    GTLiteralSourceAdjacent (hB₀ := hB) (hBa₀ := hBa) (hind₀ := hind)
      (hpPhysicalTransitions s) (fun j => hpLowerLink s (j + 1)) (rowCoefficients s) n
      (rowRegularity s n) := by
  let R := hp_fibre_regular s (n + 2)
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected (mem_univ (0 : ℝ))
  have h (N : Set Ω) (_ : MeasurableSet N) := hNull N
  let F := (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind h R (mem_univ 0) E).some
  let G := (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind h R.dual (mem_univ 0) E).some
  exact .nonregular (hpNonregularSourceData hNull s n E F G)

/-- Select the conservative bottom lifetime on the original bottom driver. -/
theorem hpPhysicalBottomSource_of_basis (s : ℂ) (z : GTInteriorRow whole 0) :
    GTPhysicalBottomSource B hB ℱ hBa hind (hp_fibre_regular s 1) hNull z
      (hpPhysicalTransitions s 0) := by
  let R := hp_fibre_regular s 1
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected (mem_univ (0 : ℝ))
  let F := (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ => hNull N) R (mem_univ 0) E).some
  exact hpPhysicalBottomSource hNull s F z

end HuaPickrell.Multilevel
