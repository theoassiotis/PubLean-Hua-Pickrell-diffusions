module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualContactCurvature
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualOwnCurvatureCost

/-! The actual per-shell owned quadratic curvature cost is dominated by
the source-facing normalized-fibre contact candidate, uniformly in the shell. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
open ScalarStartLaw

/-- A coefficient constant independent of the smoothing shell dominates the
literal owned cost at either adjacent tail contact. -/
theorem exists_ownCurvatureCost_le_contactCurvature
    {a b : ℝ → ℝ} {l u : ℝ} {m : ℕ} (E : ScalarTwoRegularExtension a b l u) :
    ∃ K : ℝ, 0<K ∧ ∀ (j : Fin (m+1)) (lower : Bool) (n : ℕ)
      (z : interlacingLiveSet {z : (Fin (m+2) → ℝ) × (Fin (m+2) → ℝ) | equalInterlaces z.1 z.2}
        (Ioo l u) (Ioo l u)),
      FiniteMixedEqualRawPrefixData.ownCurvatureCost E lower
        (if lower then j.succ else j.castSucc) j.succ n z.val ≤
        ENNReal.ofReal K*finiteMixedEqualLowerContactCurvature (1/(n+1 : ℝ)) lower j z := by
  have hc : ContinuousOn E.diffusion (Icc l u) :=
    E.regular.diffusion.continuousOn.mono (subset_univ _)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let K := 2*(|M|+1)
  have hB (t : ℝ) (ht : t∈Icc l u) : E.diffusion t≤|M|+1 := by
    have hm : |E.diffusion t|≤M := by simpa only [Real.norm_eq_abs] using hM t ht
    exact (le_abs_self _).trans (hm.trans (by linarith [le_abs_self M]))
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro j lower n z
  let i := if lower then j.succ else j.castSucc
  let gap := z.val.2 j.succ-(if lower=true then z.val.1 j.succ else z.val.1 j.castSucc)
  have hGap : softAbsoluteCurvature (1/(n+1 : ℝ))
      (FiniteMixedEqualRawPrefixData.ownGap lower i j.succ z.val) =
      softAbsoluteCurvature (1/(n+1 : ℝ)) gap := by
    cases lower
    · rfl
    · change softAbsoluteCurvature _ (z.val.1 j.succ-z.val.2 j.succ) =
        softAbsoluteCurvature _ (z.val.2 j.succ-z.val.1 j.succ)
      rw [show z.val.1 j.succ-z.val.2 j.succ=-(z.val.2 j.succ-z.val.1 j.succ) by ring]
      simp only [softAbsoluteCurvature,neg_sq]
  have hCoeff : E.diffusion (z.val.1 i)+E.diffusion (z.val.2 j.succ)≤K := by
    have h1 := hB _ (Ioo_subset_Icc_self (z.property.2.2.1 i))
    have h2 := hB _ (Ioo_subset_Icc_self (z.property.2.2.2 j.succ))
    dsimp [K]
    linarith
  have hReal : FiniteMixedEqualRawPrefixData.ownCurvatureRealCost E lower i j.succ n z.val ≤
      K*softAbsoluteCurvature (1/(n+1 : ℝ)) gap := by
    have he : FiniteMixedEqualRawPrefixData.ownCurvatureRealCost E lower i j.succ n z.val =
        softAbsoluteCurvature (1/(n+1 : ℝ)) gap*
          (E.diffusion (z.val.1 i)+E.diffusion (z.val.2 j.succ)) := by
      unfold FiniteMixedEqualRawPrefixData.ownCurvatureRealCost
      rw [hGap]
      ring
    rw [he,mul_comm K]
    exact mul_le_mul_of_nonneg_left hCoeff (softAbsoluteCurvature_nonneg _ _)
  have h := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_mul (by dsimp [K]; positivity : 0≤K)] at h
  exact h

/-- The genuine per-shell owned quadratic curvature cost has a finite
source-uniform inverse-upper-gap expectation under the actual normalized
finite mixed fibre. Both orientations and every shell are included. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_uniform_ownCurvatureCost
    {a b : ℝ → ℝ} {l u x₀ : ℝ} {m : ℕ}
    (E : ScalarTwoRegularExtension a b l u) (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (hx₀ : x₀∈Ioo l u)
    (h : interiorStrictChamber (Ioo l u) (m+2) → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0<h y ∧ h y<∞)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (m+2),
      0<actualFiniteMixedEqualNormalizer R h x ∧ actualFiniteMixedEqualNormalizer R h x<∞)
    (g : Fin (m+2) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (m+2), ENNReal.ofReal (evaluationDeterminant g x.val)=
      actualFiniteMixedEqualNormalizer R h x)
    (hg : ∀ j, ContDiffAt ℝ (m+1 : ℕ) (g j) x₀) (hW : derivativeDeterminant g x₀≠0) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∃ δ>0, ∀ x : interiorStrictChamber (Ioo l u) (m+2),
      (∀ i, |x.val i-x₀|≤δ) → ∀ (j : Fin (m+1)) (lower : Bool) (n : ℕ),
      (∫⁻ z, FiniteMixedEqualRawPrefixData.ownCurvatureCost E lower
        (if lower then j.succ else j.castSucc) j.succ n z.val
          ∂actualFiniteMixedEqualNormalizedLink R h x) ≤
            C*ENNReal.ofReal ((x.val j.succ-x.val j.castSucc)⁻¹) := by
  obtain ⟨C,hC,δ,hδ,hBound⟩ := exists_actualFiniteMixedEqualNormalizedLink_uniform_contactCurvature
    E R hx₀ h hh hPos hH g hDet hg hW
  obtain ⟨K,hK,hPoint⟩ := exists_ownCurvatureCost_le_contactCurvature (m := m) E
  refine ⟨ENNReal.ofReal K*C,by finiteness,δ,hδ,?_⟩
  intro x hx j lower n
  have hε : 0<(1/(n+1 : ℝ)) := by positivity
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal K*finiteMixedEqualLowerContactCurvature (1/(n+1 : ℝ)) lower j z
        ∂actualFiniteMixedEqualNormalizedLink R h x := lintegral_mono (fun z => hPoint j lower n z)
    _ = ENNReal.ofReal K*(∫⁻ z, finiteMixedEqualLowerContactCurvature (1/(n+1 : ℝ)) lower j z
        ∂actualFiniteMixedEqualNormalizedLink R h x) :=
      lintegral_const_mul _ (measurable_finiteMixedEqualLowerContactCurvature _ lower j hε)
    _ ≤ ENNReal.ofReal K*(C/ENNReal.ofReal (upper x.val j-InterlacingDiffusions.lower x.val j)) := by
      exact mul_le_mul_of_nonneg_left (hBound x hx j _ hε lower) bot_le
    _ = _ := by
      have hgap : 0<x.val j.succ-x.val j.castSucc := sub_pos.mpr (x.property.1 (by
        change j.val < j.val+1; omega))
      rw [ENNReal.ofReal_inv_of_pos hgap]
      simp only [div_eq_mul_inv,upper,InterlacingDiffusions.lower]
      ac_rfl

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
