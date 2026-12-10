module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public import HuaPickrell.MatrixReuse.SpectralVandermondeTransform

@[expose] public section

/-! Log Vandermonde Barrier for Hermitian matrix diffusions.
The Hermitian carrier is CauchyMoments.HermitianMatrix.
 -/


noncomputable section

/-! The deterministic logarithmic Vandermonde barrier for the
unscaled finite-particle diffusion in arXiv:2408.00717v2. -/

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace HuaPickrell.MatrixReuse.Finite

open HuaPickrell.MatrixReuse.Approximation

/-- The logarithmic Vandermonde is smooth wherever the Vandermonde is positive. -/
theorem contDiffOn_log_descendingVandermonde (N : ℕ) :
    ContDiffOn ℝ ∞ (Real.log ∘ (descendingVandermonde : (Fin N → ℝ) → ℝ))
      {x | 0 < descendingVandermonde x} :=
  (contDiff_descendingVandermonde.contDiffOn.log fun _ hx => hx.ne')

theorem portSpectralLogVandermondeBarrier_contDiff_vandermondeCoordinate {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ ∞ (fun r : ℝ => descendingVandermonde (Function.update x i r)) := by
  apply contDiff_descendingVandermonde.comp
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact contDiff_id
  · simp only [Function.update_of_ne hj]
    exact contDiff_const

theorem portSpectralLogVandermondeBarrier_iteratedDeriv_two_log_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x : ℝ} (hx : f x ≠ 0) :
    iteratedDeriv 2 (Real.log ∘ f) x = iteratedDeriv 2 f x / f x - (deriv f x / f x) ^ 2 := by
  have hNear : ∀ᶠ y in 𝓝 x, f y ≠ 0 :=
    hf.continuous.continuousAt (isOpen_ne.mem_nhds hx)
  have h1 : deriv (Real.log ∘ f) =ᶠ[𝓝 x] (fun y => deriv f y / f y) := by
    filter_upwards [hNear] with y hy
    exact (((hf.differentiable (by norm_num)).differentiableAt : DifferentiableAt ℝ f y).hasDerivAt.log hy).deriv
  have htwo (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [htwo (Real.log ∘ f), htwo f, h1.deriv_eq]
  have hquot := ((hf.differentiable_deriv_two.differentiableAt :
    DifferentiableAt ℝ (deriv f) x).hasDerivAt.div
    ((hf.differentiable (by norm_num)).differentiableAt : DifferentiableAt ℝ f x).hasDerivAt hx).deriv
  change deriv (deriv f / f) x = _
  rw [hquot]
  field_simp [hx]

/-- The coordinate derivative of the logarithmic Vandermonde at a strictly
decreasing row, with the literal sum over the other coordinates. -/
theorem deriv_log_descendingVandermonde_coordinate {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictAnti x) (i : Fin N) :
    deriv (fun r => Real.log (descendingVandermonde (Function.update x i r))) (x i) =
      ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
  let f (r : ℝ) := descendingVandermonde (Function.update x i r)
  have hf : ContDiff ℝ ∞ f := portSpectralLogVandermondeBarrier_contDiff_vandermondeCoordinate x i
  have hfx : f (x i) = descendingVandermonde x := by simp [f]
  have hnonzero : f (x i) ≠ 0 := hfx ▸ (descendingVandermonde_pos hx).ne'
  have hlog : deriv (Real.log ∘ f) (x i) = deriv f (x i) / f (x i) :=
    ((hf.differentiable (by simp)).differentiableAt.hasDerivAt.log hnonzero).deriv
  change deriv (Real.log ∘ f) (x i) = _
  rw [hlog, hfx]
  change deriv (fun r => descendingVandermonde (Function.update x i r)) (x i) / descendingVandermonde x = _
  rw [deriv_descendingVandermonde_coordinate x hx.injective, mul_div_cancel_left₀ _ (descendingVandermonde_pos hx).ne']

/-- The second logarithmic coordinate derivative expressed through the
second derivative of the Vandermonde itself. -/
theorem iteratedDeriv_two_log_descendingVandermonde_coordinate {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictAnti x) (i : Fin N) :
    iteratedDeriv 2 (fun r => Real.log (descendingVandermonde (Function.update x i r))) (x i) =
      iteratedDeriv 2 (fun r => descendingVandermonde (Function.update x i r)) (x i) /
        descendingVandermonde x - (∑ j ∈ univ.erase i, (x i - x j)⁻¹) ^ 2 := by
  let f (r : ℝ) := descendingVandermonde (Function.update x i r)
  have hf : ContDiff ℝ 2 f := (portSpectralLogVandermondeBarrier_contDiff_vandermondeCoordinate x i).of_le (by simp)
  have hfx : f (x i) = descendingVandermonde x := by simp [f]
  have hnonzero : f (x i) ≠ 0 := hfx ▸ (descendingVandermonde_pos hx).ne'
  change iteratedDeriv 2 (Real.log ∘ f) (x i) = iteratedDeriv 2 f (x i) / descendingVandermonde x - _
  rw [portSpectralLogVandermondeBarrier_iteratedDeriv_two_log_comp hf hnonzero, hfx]
  change _ / _ - (deriv (fun r => descendingVandermonde (Function.update x i r)) (x i) /
    descendingVandermonde x) ^ 2 = _
  rw [deriv_descendingVandermonde_coordinate x hx.injective, mul_div_cancel_left₀ _ (descendingVandermonde_pos hx).ne']


theorem descendingVandermonde_eq_zero_of_not_injective {N : ℕ} (x : Fin N → ℝ)
    (hx : ¬Function.Injective x) : descendingVandermonde x = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hx
  rw [descendingVandermonde_eq_product]
  rcases lt_or_gt_of_ne hne with h | h
  · exact Finset.prod_eq_zero (mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (sub_eq_zero.mpr hij))
  · exact Finset.prod_eq_zero (mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (sub_eq_zero.mpr hij.symm))

end HuaPickrell.MatrixReuse.Finite
