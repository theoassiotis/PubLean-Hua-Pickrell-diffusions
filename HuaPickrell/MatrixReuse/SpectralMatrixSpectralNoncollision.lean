module


public import Mathlib.Analysis.Calculus.Deriv.Prod
public import HuaPickrell.MatrixReuse.SpectralLogVandermondeBarrier
public import HuaPickrell.MatrixReuse.SpectralMatrixSpectralCoordinates

@[expose] public section

/-! Matrix Spectral Noncollision for Hermitian matrix diffusions.
The Hermitian carrier is CauchyMoments.HermitianMatrix.
 -/


noncomputable section

/-! The logarithmic Vandermonde of the decreasing matrix spectrum
and its matrix-generator identity on the simple-spectrum locus. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace HuaPickrell.MatrixReuse.Finite

open HuaPickrell.MatrixReuse.Approximation
open LaguerreGeneral.Internal

theorem secondFDeriv_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f : F → G} {g : E → F} {z : E} (hf : ContDiffAt ℝ 2 f (g z))
    (hg : ContDiffAt ℝ 2 g z) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) z v w =
      fderiv ℝ (fderiv ℝ f) (g z) (fderiv ℝ g z v) (fderiv ℝ g z w) +
        fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z v w) := by
  have hNear : fderiv ℝ (f ∘ g) =ᶠ[𝓝 z] fun x => (fderiv ℝ f (g x)).comp (fderiv ℝ g x) := by
    filter_upwards [(hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))),
      hg.eventually (by norm_num)] with x hfx hgx
    exact ((hfx.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hgx.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hgf := hg.differentiableAt (by norm_num)
  have hDf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hC := ((hDf.hasFDerivAt.comp z hgf.hasFDerivAt).clm_comp hDg.hasFDerivAt).fderiv
  rw [hNear.fderiv_eq]
  change (fderiv ℝ (fun y => ((fderiv ℝ f ∘ g) y).comp (fderiv ℝ g y)) z) v w = _
  rw [hC]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

theorem clm_apply_eq_coordinate_sum {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : (I → ℝ) →L[ℝ] E) (x : I → ℝ) :
    L x = ∑ i, x i • L (Pi.single i 1) := by
  have h (i : I) : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  conv_lhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum, h, map_smul]

theorem hessian_sum_diagonal_covariance {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (H : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ) (s : J → I → ℝ) (v : I → ℝ)
    (hCov : ∀ i j, (∑ u, s u i * s u j) = if i = j then v i else 0) :
    (∑ u, H (s u) (s u)) = ∑ i, v i * H (Pi.single i 1) (Pi.single i 1) := by
  calc
    _ = ∑ u, ∑ i, ∑ j, (s u i * s u j) * H (Pi.single i 1) (Pi.single j 1) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [clm_apply_eq_coordinate_sum H (s u)]
      simp only [_root_.sum_apply, _root_.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [clm_apply_eq_coordinate_sum (H (Pi.single i 1)) (s u)]
      simp only [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, (∑ u, s u i * s u j) * H (Pi.single i 1) (Pi.single j 1) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp [hCov]

theorem portSpectralMatrixSpectralNoncollision_hasDerivAt_update {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun r => Function.update x i r) (Pi.single i 1) t := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id' t
  · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const t (x j)

theorem coordinate_deriv_eq_fderiv {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) (i : Fin N) (hf : ContDiffAt ℝ 2 f x) :
    deriv (fun r => f (Function.update x i r)) (x i) = fderiv ℝ f x (Pi.single i 1) := by
  have hdf : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact (hf.differentiableAt (by norm_num)).hasFDerivAt
  exact (hdf.comp_hasDerivAt (x i) (portSpectralMatrixSpectralNoncollision_hasDerivAt_update x i (x i))).deriv

theorem coordinate_deriv_two_eq_secondFDeriv {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) (i : Fin N) (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun r => f (Function.update x i r)) (x i) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1) := by
  let g (r : ℝ) := Function.update x i r
  let L : ℝ →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Pi.single i 1)
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp only [g, Function.update_self]
      exact contDiff_id
    · simp only [g, Function.update_of_ne hj]
      exact contDiff_const
  have hL : fderiv ℝ g = fun _ => L := funext fun r => (portSpectralMatrixSpectralNoncollision_hasDerivAt_update x i r).hasFDerivAt.fderiv
  have hgx : g (x i) = x := by simp [g]
  have hfx : ContDiffAt ℝ 2 f (g (x i)) := by rw [hgx]; exact hf
  have hF : ContDiffAt ℝ 2 (f ∘ g) (x i) := hfx.comp _ hg.contDiffAt
  have hF₂ := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD : deriv (deriv (f ∘ g)) (x i) =
      fderiv ℝ (fderiv ℝ (f ∘ g)) (x i) 1 1 := by
    have he := (hF₂.clm_apply (hasFDerivAt_const (1 : ℝ) (x i))).fderiv
    change fderiv ℝ (deriv (f ∘ g)) (x i) = _ at he
    rw [← fderiv_apply_one_eq_deriv, he]
    simp
  change iteratedDeriv 2 (f ∘ g) (x i) = _
  have h₂L : fderiv ℝ (fun _ : ℝ => L) (x i) = 0 := (hasFDerivAt_const L (x i)).fderiv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hD,
    secondFDeriv_comp hfx hg.contDiffAt, hgx, hL, h₂L]
  simp [L]



end HuaPickrell.MatrixReuse.Finite
