module

public import InterlacingDiffusions.Analysis.ScalarLampertiInverse
public import InterlacingDiffusions.Stochastic.UnitDiffusionProductRule

/-! The actual discounted lower-coordinate function in a unit-noise
chart. Its lower derivatives are the physical derivatives multiplied
by the inverse-chart slope, and its upper derivatives vanish. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped NNReal Topology BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Discounted lower function in the common unit-noise chart.
The constant normalization is the physical initial lower function. -/
def lowerDiscountWeight (g : ℝ → ℝ) (H : (Y → ℝ) → ℝ) (rate h₀ : ℝ)
    (v : (Unit ⊕ (X ⊕ Y)) → ℝ) : ℝ :=
  (Real.exp (-rate*v (Sum.inl ())) / h₀) * H (fun j => g (v (Sum.inr (Sum.inr j))))

theorem contDiff_lowerDiscountWeight {g : ℝ → ℝ} {H : (Y → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H) (rate h₀ : ℝ) :
    ContDiff ℝ 2 (lowerDiscountWeight (X := X) g H rate h₀) := by
  apply ContDiff.mul
  · exact ((contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) (Sum.inl ()))).exp).div_const _
  · exact hH.comp (contDiff_pi.mpr fun j => hg.comp (contDiff_apply ℝ (fun _ => ℝ) _))

private theorem lowerDiscountWeight_update_Y (g : ℝ → ℝ) (H : (Y → ℝ) → ℝ)
    (rate h₀ : ℝ) (v : (Unit ⊕ (X ⊕ Y)) → ℝ) (j : Y) (r : ℝ) :
    lowerDiscountWeight g H rate h₀ (Function.update v (Sum.inr (Sum.inr j)) r) =
      (Real.exp (-rate*v (Sum.inl ())) / h₀) *
        H (Function.update (fun i => g (v (Sum.inr (Sum.inr i)))) j (g r)) := by
  unfold lowerDiscountWeight
  rw [Function.update_of_ne (by simp : Sum.inl () ≠ Sum.inr (Sum.inr j))]
  congr 2
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · rw [Function.update_of_ne hi,Function.update_of_ne (by simpa using hi)]

/-- The weight has zero first and second derivatives in every reflected
upper coordinate, before any use of the contact support. -/
theorem lowerDiscountWeight_upper_partials {g : ℝ → ℝ} {H : (Y → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H) (rate h₀ : ℝ)
    (v : (Unit ⊕ (X ⊕ Y)) → ℝ) (i : X) :
    vectorPartial (lowerDiscountWeight g H rate h₀) (Sum.inr (Sum.inl i)) v = 0 ∧
    vectorSecondPartial (lowerDiscountWeight g H rate h₀) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) v = 0 := by
  have hW := contDiff_lowerDiscountWeight (X := X) hg hH rate h₀
  have he : (fun r => lowerDiscountWeight g H rate h₀ (Function.update v (Sum.inr (Sum.inl i)) r)) =
      fun _ => lowerDiscountWeight g H rate h₀ v := by
    funext r
    simp [lowerDiscountWeight]
  rw [vectorPartial_eq_deriv_update _ (hW.differentiable (by norm_num)),
    vectorSecondPartial_diag_eq_deriv_deriv_update _ hW,he]
  simp

theorem lowerDiscountWeight_time_partial {g : ℝ → ℝ} {H : (Y → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H) (rate h₀ : ℝ)
    (v : (Unit ⊕ (X ⊕ Y)) → ℝ) :
    vectorPartial (lowerDiscountWeight g H rate h₀) (Sum.inl ()) v =
      -rate * lowerDiscountWeight g H rate h₀ v := by
  have hW := contDiff_lowerDiscountWeight (X := X) hg hH rate h₀
  rw [vectorPartial_eq_deriv_update _ (hW.differentiable (by norm_num))]
  let q := H (fun j => g (v (Sum.inr (Sum.inr j))))
  have he : (fun r => lowerDiscountWeight g H rate h₀ (Function.update v (Sum.inl ()) r)) =
      fun r => (Real.exp (-rate*r) / h₀)*q := by
    funext r
    simp [lowerDiscountWeight,q]
  have hd := ((((hasDerivAt_id (v (Sum.inl ()))).const_mul (-rate)).exp.div_const h₀).mul_const q).deriv
  simp only [id_eq] at hd
  rw [he,hd]
  dsimp only [lowerDiscountWeight,q]
  ring

/-- Exact inverse-coordinate chain rule for both derivatives that enter the
one-coordinate generator, at the same physical point. -/
theorem lowerDiscountWeight_lower_partials {g : ℝ → ℝ} {H : (Y → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H) (rate h₀ : ℝ)
    (v : (Unit ⊕ (X ⊕ Y)) → ℝ) (j : Y) :
    let y : Y → ℝ := fun i => g (v (Sum.inr (Sum.inr i)))
    let q := v (Sum.inr (Sum.inr j))
    let w := Real.exp (-rate*v (Sum.inl ())) / h₀
    vectorPartial (lowerDiscountWeight g H rate h₀) (Sum.inr (Sum.inr j)) v =
      w * (vectorPartial H j y * deriv g q) ∧
    vectorSecondPartial (lowerDiscountWeight g H rate h₀) (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j)) v =
      w * (vectorSecondPartial H j j y * (deriv g q)^2 +
        vectorPartial H j y * deriv (deriv g) q) := by
  intro y q w
  let p (r : ℝ) := H (Function.update y j r)
  have hp : ContDiff ℝ 2 p := hH.comp (contDiff_update _ y j)
  have hW := contDiff_lowerDiscountWeight (X := X) hg hH rate h₀
  have hdp (r : ℝ) : HasDerivAt p (deriv p r) r :=
    (hp.differentiable (by norm_num) r).hasDerivAt
  have hdg (r : ℝ) : HasDerivAt g (deriv g r) r :=
    (hg.differentiable (by norm_num) r).hasDerivAt
  have hddp (r : ℝ) : HasDerivAt (deriv p) (deriv (deriv p) r) r :=
    (hp.differentiable_deriv_two r).hasDerivAt
  have hddg (r : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) r) r :=
    (hg.differentiable_deriv_two r).hasDerivAt
  have he : (fun r => lowerDiscountWeight g H rate h₀ (Function.update v (Sum.inr (Sum.inr j)) r)) =
      fun r => w * p (g r) := funext (lowerDiscountWeight_update_Y g H rate h₀ v j)
  have hder (r : ℝ) : deriv (fun s => w * p (g s)) r = w * (deriv p (g r) * deriv g r) :=
    (((hdp (g r)).comp r (hdg r)).const_mul w).deriv
  have hSecond : deriv (fun r => w * (deriv p (g r) * deriv g r)) q =
      w * (deriv (deriv p) (g q) * (deriv g q)^2 + deriv p (g q) * deriv (deriv g) q) := by
    have h := (((hddp (g q)).comp q (hdg q)).mul (hddg q)).const_mul w
    simpa only [Pi.mul_apply,Function.comp_apply,pow_two,mul_assoc] using h.deriv
  rw [vectorPartial_eq_deriv_update _ (hW.differentiable (by norm_num)),he,hder,
    vectorSecondPartial_diag_eq_deriv_deriv_update _ hW,he,funext hder,hSecond,
    vectorPartial_eq_deriv_update _ (hH.differentiable (by norm_num)),
    vectorSecondPartial_diag_eq_deriv_deriv_update _ hH]
  exact ⟨rfl,rfl⟩

/-- On the physical chart, the full unit-noise generator of the
discounted lower weight is the actual discounted physical generator
minus its eigenvalue multiple. The upper drift can be arbitrary. -/
theorem lowerDiscountWeight_unitItoGenerator_eq_physical
    {a d : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a d I)
    {c : ℝ} (hc : c ∈ I) {g : ℝ → ℝ} {H : (Y → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H) (rate h₀ : ℝ)
    (v : (Unit ⊕ (X ⊕ Y)) → ℝ) (y : Y → ℝ) (hy : ∀ j, y j ∈ I)
    (hv : ∀ j, v (Sum.inr (Sum.inr j)) = scalarLampertiPrimitive a c (y j))
    (hgEq : ∀ j, g =ᶠ[𝓝 (scalarLampertiPrimitive a c (y j))] scalarLampertiInverse a I c)
    (β : X ⊕ Y → ℝ) (hβ : ∀ j, β (Sum.inr j) =
      scalarDiffusionGenerator a d (scalarLampertiPrimitive a c) (y j)) :
    unitItoGenerator β (lowerDiscountWeight g H rate h₀) v =
      (Real.exp (-rate*v (Sum.inl ())) / h₀) *
        ((∑ j, (a (y j)*vectorSecondPartial H j j y + d (y j)*vectorPartial H j y)) - rate*H y) := by
  let w := Real.exp (-rate*v (Sum.inl ())) / h₀
  have hY : (fun j => g (v (Sum.inr (Sum.inr j)))) = y := by
    funext j
    rw [hv,(hgEq j).self_of_nhds,R.lampertiInverse_lamperti hc (hy j)]
  have hWeight : lowerDiscountWeight g H rate h₀ v = w * H y := by
    rw [lowerDiscountWeight,hY]
  have hTerm (j : Y) :
      β (Sum.inr j)*vectorPartial (lowerDiscountWeight g H rate h₀) (Sum.inr (Sum.inr j)) v +
        (1/2 : ℝ)*vectorSecondPartial (lowerDiscountWeight g H rate h₀)
          (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j)) v =
        w * (a (y j)*vectorSecondPartial H j j y + d (y j)*vectorPartial H j y) := by
    obtain ⟨h₁,h₂⟩ := lowerDiscountWeight_lower_partials hg hH rate h₀ v j
    rw [h₁,h₂,hY,hv,(hgEq j).deriv_eq,(hgEq j).deriv.deriv_eq,hβ]
    have he := R.lampertiInverse_generator_image hc (hy j)
    have hs : (deriv (scalarLampertiInverse a I c) (scalarLampertiPrimitive a c (y j)))^2 = 2*a (y j) := by
      rw [(R.hasDerivAt_lampertiInverse_image hc (hy j)).deriv,
        Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive _ (hy j)).le)]
    rw [hs]
    dsimp only [w]
    linear_combination (Real.exp (-rate*v (Sum.inl ())) / h₀ * vectorPartial H j y) * he
  unfold unitItoGenerator
  rw [lowerDiscountWeight_time_partial hg hH,hWeight,Fintype.sum_sum_type]
  have hZero₁ (i : X) := (lowerDiscountWeight_upper_partials hg hH rate h₀ v i).1
  have hZero₂ (i : X) := (lowerDiscountWeight_upper_partials hg hH rate h₀ v i).2
  simp only [hZero₁,hZero₂,mul_zero,add_zero,Finset.sum_const_zero,hTerm,zero_add,← Finset.mul_sum]
  dsimp only [w]
  ring

/-- The log-weight derivative entering the Doob drift is the actual
physical lower derivative multiplied by the original noise coefficient. -/
theorem lowerDiscountWeight_logDerivative_eq_physical
    {a d : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a d I)
    {c : ℝ} (hc : c ∈ I) {g : ℝ → ℝ} {H : (Y → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H) (rate h₀ : ℝ) (hh₀ : h₀ ≠ 0)
    (v : (Unit ⊕ (X ⊕ Y)) → ℝ) (y : Y → ℝ) (hy : ∀ j, y j ∈ I)
    (hv : ∀ j, v (Sum.inr (Sum.inr j)) = scalarLampertiPrimitive a c (y j))
    (hgEq : ∀ j, g =ᶠ[𝓝 (scalarLampertiPrimitive a c (y j))] scalarLampertiInverse a I c)
    (hHy : H y ≠ 0) (j : Y) :
    vectorPartial (lowerDiscountWeight g H rate h₀) (Sum.inr (Sum.inr j)) v /
        lowerDiscountWeight g H rate h₀ v = Real.sqrt (2*a (y j))*vectorPartial H j y / H y := by
  have hY : (fun j => g (v (Sum.inr (Sum.inr j)))) = y := by
    funext j
    rw [hv,(hgEq j).self_of_nhds,R.lampertiInverse_lamperti hc (hy j)]
  have h := (lowerDiscountWeight_lower_partials hg hH rate h₀ v j).1
  rw [h,lowerDiscountWeight,hY,hv,(hgEq j).deriv_eq,(R.hasDerivAt_lampertiInverse_image hc (hy j)).deriv]
  field_simp [hh₀,hHy,Real.exp_ne_zero]

end InterlacingDiffusions.Stochastic
