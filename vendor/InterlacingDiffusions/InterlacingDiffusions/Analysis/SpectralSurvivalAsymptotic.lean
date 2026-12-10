module

public import InterlacingDiffusions.Analysis.SpectralExponentialTail
public import InterlacingDiffusions.Analysis.SpectralSelectionOrder
public import InterlacingDiffusions.Analysis.SpectralSurvivalExpansion

/-! The finite-speed large-time survival asymptotic following (40) in
arXiv:1607.07182v3. The actual ground mode is selected by the scalar
spectral gap after the first block. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators

namespace InterlacingDiffusions

/-- The finite-speed Karlin–McGregor survival integral multiplied by
the inverse ground decay converges to the first determinant times its
integral. The convergence is uniform on compact interior sets of starts. -/
theorem tendstoUniformlyOn_spectral_survival_ground {n : ℕ}
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (I : Set ℝ) (hI : ∀ᵐ y ∂μ, y ∈ I)
    (lam : ℕ → ℝ) (hLam : StrictMono lam) (φ : ℕ → ℝ → ℝ)
    (q : ℝ → ℝ → ℝ → ℝ)
    (hSeries : ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k x*φ k y) (q t x y))
    (hMeas : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (hOrth : ∀ i j, ∫ y, φ i y*φ j y ∂μ = if i = j then 1 else 0)
    {s : ℝ} (hs : 0 < s)
    (hCont : ContinuousOn (uncurry (q (2*s))) (I ×ˢ I))
    {K : Set (Fin (n+1) → ℝ)} (hK : IsCompact K) (hInterior : ∀ x ∈ K, ∀ i, x i ∈ I) :
    TendstoUniformlyOn (fun t x => Real.exp ((∑ i : Fin (n+1), lam i.val)*t) *
      ∫ y, determinantKernel (q t) x y ∂orderedSpectralMeasure μ (n+1))
      (fun x => spectralDeterminant (fun i : Fin (n+1) => φ i.val) x *
        ∫ y, spectralDeterminant (fun i : Fin (n+1) => φ i.val) y ∂
          orderedSpectralMeasure μ (n+1)) atTop K := by
  let J := powersetCard ℕ (n+1)
  let first : J := powersetCard.ofFinEmbEquiv (Fin.valOrderEmb (n+1))
  let rate (j : J) := ∑ i : Fin (n+1), lam (powersetCard.ofFinEmbEquiv.symm j i)
  have hFirst (i : Fin (n+1)) : powersetCard.ofFinEmbEquiv.symm first i = i.val := by
    simp only [first,Equiv.symm_apply_apply]
    rfl
  have hGap (j : J) (hj : j ≠ first) : rate first + (lam (n+1) - lam n) ≤ rate j := by
    let emb : Fin (n+1) ↪o ℕ := powersetCard.ofFinEmbEquiv.symm j
    have hNe : (fun i => emb i) ≠ Fin.val := by
      intro h
      apply hj
      refine powersetCard.ofFinEmbEquiv.symm.injective ?_
      apply DFunLike.ext
      intro i
      exact (congrFun h i).trans (hFirst i).symm
    simpa only [rate,hFirst] using spectralSelection_gap_le hLam.monotone emb.strictMono hNe
  let mode (j : J) := spectralFeatureMinor φ j
  let b (j : J) := ∫ y, mode j y ∂orderedSpectralMeasure μ (n+1)
  let survival (t : ℝ) (x : Fin (n+1) → ℝ) :=
    ∫ y, determinantKernel (q t) x y ∂orderedSpectralMeasure μ (n+1)
  have hSquares (x : Fin (n+1) → ℝ) (hx : x ∈ K) :
      HasSum (fun j : J => (Real.exp (-rate j*s)*mode j x)^2)
        (determinantKernel (q (2*s)) x x) :=
    hasSum_spectralChamberExpansionCoefficient_sq I lam φ (q (2*s)) s
      (hSeries (2*s) (by positivity)) x (hInterior x hx)
  have hIntegral (t : ℝ) (ht : s ≤ t) (x : Fin (n+1) → ℝ) (hx : x ∈ K) :
      HasSum (fun j : J => Real.exp (-rate j*t)*mode j x*b j) (survival t x) :=
    (determinantKernel_spectral_survival_hasSum μ I hI lam φ q hSeries hMeas hLp hOrth
      (hs.trans_le ht) x (hInterior x hx)).2
  have hDiag : ContinuousOn (fun x => determinantKernel (q (2*s)) x x) K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : K => (Matrix.of (fun i j => q (2*s) (x.val i) (x.val j))).det)
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    have hPair : Continuous (fun x : K => (x.val i, x.val j)) :=
      ((continuous_apply i).comp continuous_subtype_val).prodMk
        ((continuous_apply j).comp continuous_subtype_val)
    exact hCont.domRestrict.comp (hPair.codRestrict (s := I ×ˢ I)
      (fun x => ⟨hInterior x.val x.property i,hInterior x.val x.property j⟩))
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn hDiag).bddAbove
  have hBound (x : Fin (n+1) → ℝ) (hx : x ∈ K) :
      (∑' j : J, (Real.exp (-rate j*s)*mode j x)^2) ≤ C := by
    rw [(hSquares x hx).tsum_eq]
    exact hC ⟨x,hx,rfl⟩
  have hBessel : Summable (fun j : J => (b j)^2) :=
    summable_sq_integral_spectralFeatureMinor μ φ hMeas hLp hOrth
  have h := tendstoUniformlyOn_exp_mul_of_spectral_hasSum rate first
    (sub_pos.mpr (hLam (Nat.lt_succ_self n))) hGap mode b
    (fun x hx => (hSquares x hx).summable) hBound hBessel survival hIntegral
  simpa only [rate,hFirst,mode,spectralFeatureMinor,b,survival] using h

end InterlacingDiffusions
