module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerRankComparison

/-! Reverse comparison of the actual additive Euler law against the
Brownian skeleton. The same bounded damping factor is evaluated on the
drifted path. -/

@[expose] public section
noncomputable section

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem gaussian_euler_density_damped_upper {β : ℝ → ℝ} {L M : ℝ≥0}
    (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (q : ℕ → ℝ) (v : ℕ → ℝ≥0) (N : ℕ) (hv : ∀ i < N, 0 < v i) :
    Real.exp (-(M : ℝ) * |q N - q 0| - (L : ℝ) *
        (∑ i ∈ Finset.range N, (q (i + 1) - q i) ^ 2) - (M : ℝ) ^ 2 / 2 *
        (∑ i ∈ Finset.range N, (v i : ℝ))) *
      (∏ i ∈ Finset.range N, gaussianPDFReal (q i + β (q i) * (v i : ℝ)) (v i) (q (i + 1))) ≤
    ∏ i ∈ Finset.range N, gaussianPDFReal (q i) (v i) (q (i + 1)) := by
  let w := Real.exp (-(M : ℝ) * |q N - q 0| - (L : ℝ) *
    (∑ i ∈ Finset.range N, (q (i + 1) - q i) ^ 2) - (M : ℝ) ^ 2 / 2 *
    (∑ i ∈ Finset.range N, (v i : ℝ)))
  let g (μ : ℝ → ℝ) := ∏ i ∈ Finset.range N,
    gaussianPDFReal (q i + μ (q i) * (v i : ℝ)) (v i) (q (i + 1))
  let g₀ := ∏ i ∈ Finset.range N, gaussianPDFReal (q i) (v i) (q (i + 1))
  have h₀ : 0 < g₀ := Finset.prod_pos fun i hi => gaussianPDFReal_pos _ _ _ (hv i (Finset.mem_range.mp hi)).ne'
  have hp : 0 ≤ g β := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  have hl : w * g₀ ≤ g (fun x => -β x) := gaussian_euler_density_lower_bound hβ.neg
    (fun x => by change |-β x| ≤ _; rw [abs_neg]; exact hM x) q v N hv
  have hTwo : g β * g (fun x => -β x) ≤ g₀ * g₀ := by
    dsimp only [g,g₀]
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)) ?_
    intro i hi
    rw [gaussianPDFReal_euler_drift (q i) (q (i+1)) (β (q i)) (hv i (Finset.mem_range.mp hi)),
      gaussianPDFReal_euler_drift (q i) (q (i+1)) (-β (q i)) (hv i (Finset.mem_range.mp hi)),
      mul_mul_mul_comm,← Real.exp_add]
    have hEnergy := mul_nonneg (sq_nonneg (β (q i))) (NNReal.coe_nonneg (v i))
    exact mul_le_of_le_one_left (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      (Real.exp_le_one_iff.mpr (by nlinarith only [hEnergy]))
  change w * g β ≤ g₀
  apply le_of_mul_le_mul_right _ h₀
  calc
    w * g β * g₀ = g β * (w * g₀) := by ring
    _ ≤ g β * g (fun x => -β x) := mul_le_mul_of_nonneg_left hl hp
    _ ≤ g₀ * g₀ := hTwo

/-- Pointwise upper comparison with the same lower likelihood factor now
applied to the actual drifted density. -/
theorem eulerGaussianSkeleton_damped_density_le {β : ℝ → ℝ} {L M : ℝ≥0}
    (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    {N : ℕ} (x : ℝ) (v : Fin N → ℝ≥0) (hv : ∀ i, 0 < v i) (y : Fin N → ℝ) :
    eulerGaussianSkeletonLikelihoodLower L M x v y * eulerGaussianSkeletonDensity β N x v y ≤
      eulerGaussianSkeletonDensity (fun _ => 0) N x v y := by
  let z : Fin (N+1) → ℝ := Fin.cons x y
  let q (i : ℕ) := if h : i < N+1 then z ⟨i,h⟩ else x
  let u (i : ℕ) := if h : i < N then v ⟨i,h⟩ else 0
  have hq₀ : q 0 = x := by simp [q,z]
  have hq (i : Fin N) : q (i.val+1) = y i := by
    unfold q
    rw [dite_eq_left (Nat.succ_lt_succ i.isLt)]
    exact Fin.cons_succ _ _ _
  have hu (i : Fin N) : u i.val = v i := by simp [u,i.isLt]
  have huPos (i : ℕ) (hi : i < N) : 0 < u i := by simpa [u,hi] using hv ⟨i,hi⟩
  have hExt (i : Fin (N+1)) : q i.val = z i := by
    unfold q
    rw [dite_eq_left i.isLt]
  have hProd (b : ℝ → ℝ) : eulerGaussianSkeletonDensity b N x v y = ENNReal.ofReal
      (∏ i ∈ Finset.range N, gaussianPDFReal (q i + b (q i) * (u i : ℝ)) (u i) (q (i+1))) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
    simpa only [gaussianPDF_def,hq₀,hq,hu] using eulerGaussianSkeletonDensity_eq_prod_range b q u N
  have hQ : (∑ i ∈ Finset.range N, (q (i+1) - q i) ^ 2) = ∑ i : Fin N, (z i.succ - z i.castSucc)^2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [← hExt i.succ,← hExt i.castSucc]; rfl
  have hT : (∑ i ∈ Finset.range N, (u i : ℝ)) = ∑ i : Fin N, (v i : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hu]
  rw [hProd β,hProd (fun _ => 0)]
  have h := ENNReal.ofReal_le_ofReal (gaussian_euler_density_damped_upper hβ hM q u N huPos)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  simpa only [← hExt (Fin.last N),eulerGaussianSkeletonLikelihoodLower,z,hQ,hT,
    Fin.val_last,hq₀,zero_mul,add_zero] using h

/-- Reverse scalar comparison on every nonnegative Borel path test. -/
theorem lintegral_eulerGaussianSkeleton_damped_le {β : ℝ → ℝ} {L M : ℝ≥0}
    (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (N : ℕ) (x : ℝ) (v : Fin N → ℝ≥0) (hv : ∀ i, 0 < v i)
    (G : (Fin N → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ e, eulerGaussianSkeletonLikelihoodLower L M x v (eulerGaussianSkeleton β N x v e) *
      G (eulerGaussianSkeleton β N x v e) ∂Measure.pi (fun i => gaussianReal 0 (v i))) ≤
    ∫⁻ e, G (eulerGaussianSkeleton (fun _ => 0) N x v e) ∂Measure.pi (fun i => gaussianReal 0 (v i)) := by
  let F (y : Fin N → ℝ) := eulerGaussianSkeletonLikelihoodLower L M x v y * G y
  have hF : Measurable F := (measurable_eulerGaussianSkeletonLikelihoodLower L M x v).mul hG
  change (∫⁻ e, F (eulerGaussianSkeleton β N x v e) ∂Measure.pi _) ≤ _
  rw [lintegral_eulerGaussianSkeleton_eq_density hβ.continuous.measurable N x v (fun i => (hv i).ne') F hF,
    lintegral_eulerGaussianSkeleton_eq_density measurable_const N x v (fun i => (hv i).ne') G hG]
  apply lintegral_mono
  intro y
  dsimp [F]
  rw [← mul_assoc,mul_comm (eulerGaussianSkeletonDensity β N x v y)]
  exact mul_le_mul' (eulerGaussianSkeleton_damped_density_le hβ hM x v hv y) le_rfl

/-- The reverse comparison for arbitrary Borel tests of all coordinates of
the actual finite Brownian mesh. -/
theorem lintegral_brownianMesh_euler_rank_damped_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r N : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) (t : Fin (N + 1) → ℝ≥0) (ht : StrictMono t)
    (G : (Fin r → Fin N → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    let v (i : Fin N) := t i.succ - t i.castSucc
    let e (ω : Ω) (j : Fin r) := brownianMeshIncrements (B j) t ω
    let Y (ω : Ω) (j : Fin r) := eulerGaussianSkeleton β N (x j) v (e ω j)
    let Z (ω : Ω) (j : Fin r) := eulerGaussianSkeleton (fun _ => 0) N (x j) v (e ω j)
    (∫⁻ ω, (∏ j, eulerGaussianSkeletonLikelihoodLower L M (x j) v (Y ω j)) * G (Y ω) ∂P) ≤
      ∫⁻ ω, G (Z ω) ∂P := by
  dsimp only
  let v (i : Fin N) := t i.succ - t i.castSucc
  let S (b : ℝ → ℝ) (j : Fin r) := eulerGaussianSkeleton b N (x j) v
  let w (j : Fin r) (e : Fin N → ℝ) := eulerGaussianSkeletonLikelihoodLower L M (x j) v (S β j e)
  have hS {b : ℝ → ℝ} (hb : Measurable b) (j : Fin r) : Measurable (S b j) :=
    (measurable_eulerGaussianSkeleton hb N v).comp
      (show Measurable (fun e : Fin N → ℝ => (x j,e)) from measurable_const.prodMk measurable_id)
  have hw (j : Fin r) : Measurable (w j) := (measurable_eulerGaussianSkeletonLikelihoodLower L M (x j) v).comp
    (hS hβ.continuous.measurable j)
  let F (e : Fin r → Fin N → ℝ) := (∏ j, w j (e j)) * G (fun j => S β j (e j))
  let H (e : Fin r → Fin N → ℝ) := G (fun j => S (fun _ => 0) j (e j))
  have hF : Measurable F := (Finset.univ.measurable_prod fun j _ => (hw j).comp (measurable_pi_apply j)).mul
    (hG.comp (Measurable.of_eval fun j => (hS hβ.continuous.measurable j).comp (measurable_pi_apply j)))
  have hH : Measurable H := hG.comp (Measurable.of_eval fun j => (hS measurable_const j).comp (measurable_pi_apply j))
  have hLaw := brownianMeshIncrements_rank_hasLaw hB hInd t ht.monotone
  change (∫⁻ ω, F (fun j => brownianMeshIncrements (B j) t ω) ∂P) ≤
    ∫⁻ ω, H (fun j => brownianMeshIncrements (B j) t ω) ∂P
  rw [hLaw.lintegral_comp hF.aemeasurable,hLaw.lintegral_comp hH.aemeasurable]
  exact lintegral_pi_weighted_comparison _ r (S (fun _ => 0)) (S β) w
    (hS measurable_const) (hS hβ.continuous.measurable) hw
    (fun j Q hQ => lintegral_eulerGaussianSkeleton_damped_le hβ hM N (x j) v
      (fun i => tsub_pos_of_lt (ht Fin.castSucc_lt_succ)) Q hQ) G hG

end InterlacingDiffusions.Stochastic.ScalarStartLaw
