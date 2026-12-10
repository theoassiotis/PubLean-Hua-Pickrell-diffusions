module

public import InterlacingDiffusions.Analysis.LaplaceUniqueness

/-! Recovery of continuity in a parameter from positive Laplace
moment continuity and locally uniform continuity in time. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option quotPrecheck false
open Filter MeasureTheory Set
open scoped Topology NNReal Polynomial

namespace InterlacingDiffusions

/-- Exponentiated positive time, valued in the compact unit interval. -/
def laplaceTimePoint (t : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-max t 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

theorem continuous_laplaceTimePoint : Continuous laplaceTimePoint :=
  ((continuous_neg.comp (continuous_id.max continuous_const)).rexp.subtype_mk _)

variable {X : Type*} [TopologicalSpace X]
  (u : ℝ → X → ℝ) (M : ℝ≥0)
  (hu : ∀ x, Measurable (fun t => u t x))
  (hM : ∀ t x, ‖u t x‖ ≤ (M : ℝ))
  (hMom : ∀ n : ℕ,
    Continuous (fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ)+1)*t) * u t x))

include hu hM hMom in
/-- Any continuous observable of exponentiated time can be inserted
into the rate-one Laplace integral. Polynomial observables are the
integer-rate Laplace moments, and the bound is uniform in the parameter. -/
theorem continuous_laplaceObservable_of_moments (φ : C(Icc (0 : ℝ) 1, ℝ)) :
    Continuous (fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (φ (laplaceTimePoint t) * u t x)) := by
  let H (f : C(Icc (0 : ℝ) 1, ℝ)) (x : X) :=
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (f (laplaceTimePoint t) * u t x)
  have hInt (f : C(Icc (0 : ℝ) 1, ℝ)) (x : X) :
      IntegrableOn (fun t => Real.exp (-t) * (f (laplaceTimePoint t) * u t x)) (Ioi (0 : ℝ)) := by
    apply (integrableOn_exp_neg_Ioi 0).mul_bdd (c := ‖f‖ * (M : ℝ))
      (((f.continuous.comp continuous_laplaceTimePoint).measurable.mul (hu x)).aestronglyMeasurable)
    exact ae_of_all _ (fun t => by
      change ‖f (laplaceTimePoint t) * u t x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (hM t x) (norm_nonneg _) (norm_nonneg _))
  have hLip (f g : C(Icc (0 : ℝ) 1, ℝ)) (x : X) :
      dist (H f x) (H g x) ≤ (M : ℝ) * dist f g := by
    rw [dist_eq_norm,dist_eq_norm,← integral_sub (hInt f x) (hInt g x)]
    have hB : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖Real.exp (-t) * (f (laplaceTimePoint t) * u t x) -
          Real.exp (-t) * (g (laplaceTimePoint t) * u t x)‖ ≤
          Real.exp (-t) * ((M : ℝ) * ‖f-g‖) := by
      apply ae_of_all
      intro t
      rw [← mul_sub,← sub_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [mul_comm (M : ℝ)]
      exact mul_le_mul ((f-g).norm_coe_le_norm _) (hM t x) (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ((M : ℝ) * ‖f-g‖) :=
        norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).mul_const _) hB
      _ = _ := by rw [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul]
  have hPoly (p : ℝ[X]) : Continuous (H (p.toContinuousMapOn (Icc (0 : ℝ) 1))) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have he : H ((p+q).toContinuousMapOn (Icc (0 : ℝ) 1)) =
          fun x => H (p.toContinuousMapOn (Icc (0 : ℝ) 1)) x +
            H (q.toContinuousMapOn (Icc (0 : ℝ) 1)) x := by
        funext x
        dsimp only [H]
        rw [← integral_add (hInt (p.toContinuousMapOn _) x) (hInt (q.toContinuousMapOn _) x)]
        apply integral_congr_ae
        exact ae_of_all _ fun t => by
          change Real.exp (-t) * ((p+q).eval _ * u t x) =
            Real.exp (-t) * (p.eval _ * u t x) + Real.exp (-t) * (q.eval _ * u t x)
          rw [Polynomial.eval_add]
          ring
      rw [he]
      exact hp.add hq
    | monomial n c =>
      have he : H ((Polynomial.monomial n c).toContinuousMapOn (Icc (0 : ℝ) 1)) =
          fun x => c * ∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ)+1)*t) * u t x := by
        funext x
        dsimp only [H]
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have ht' : 0 < t := ht
        change Real.exp (-t) * ((Polynomial.monomial n c).eval (Real.exp (-max t 0)) * u t x) =
          c * (Real.exp (-((n : ℝ)+1)*t) * u t x)
        rw [Polynomial.eval_monomial,max_eq_left ht'.le]
        have he : Real.exp (-t) * Real.exp (-t)^n = Real.exp (-((n : ℝ)+1)*t) := by
          rw [← Real.exp_nat_mul,← Real.exp_add]
          congr 1
          ring
        calc
          _ = c * (Real.exp (-t) * Real.exp (-t)^n) * u t x := by ring
          _ = _ := by rw [he]; ring
      rw [he]
      exact continuous_const.mul (hMom n)
  change Continuous (H φ)
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  let δ := ε/(3*((M : ℝ)+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδM : (M : ℝ)*δ ≤ ε/3 := by
    dsimp only [δ]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ)<3)]
    nlinarith only [hε]
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp
    (continuousMap_mem_polynomialFunctions_closure (0 : ℝ) 1 φ) δ hδ
  change g ∈ (polynomialFunctions (Icc (0 : ℝ) 1) : Set C(Icc (0 : ℝ) 1, ℝ)) at hg
  rw [polynomialFunctions_coe] at hg
  obtain ⟨p,rfl⟩ := hg
  let g := p.toContinuousMapOn (Icc (0 : ℝ) 1)
  have hdφ : dist φ g < δ := by
    simpa only [g,Polynomial.toContinuousMapOnAlgHom_apply] using hd
  have hx (y : X) : dist (H φ y) (H g y) ≤ ε/3 :=
    (hLip φ g y).trans ((mul_le_mul_of_nonneg_left hdφ.le M.coe_nonneg).trans hδM)
  filter_upwards [Metric.continuousAt_iff'.mp (hPoly p).continuousAt (ε/3) (by positivity)]
    with y hy
  have hTri := dist_triangle (H φ y) (H g y) (H φ x)
  have hTri' := dist_triangle (H g y) (H g x) (H φ x)
  rw [dist_comm (H g x) (H φ x)] at hTri'
  linarith only [hTri,hTri',hx x,hx y,hy]


include hu hM hMom in
/-- Recover a fixed positive-time observation by localizing continuous
observables of exponentiated time. The temporal approximation is uniform
over the parameter space. -/
theorem continuous_of_laplace_moments {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hEqui : ∀ ε > 0, ∃ δ > 0, ∀ t > 0, dist t t₀ < δ →
      ∀ x, ‖u t x-u t₀ x‖ ≤ ε) :
    Continuous (u t₀) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨δ,hδ,hNear⟩ := hEqui (ε/3) (by positivity)
  let c := laplaceTimePoint t₀
  have hc : (c : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hLog : ContinuousAt (fun y : ℝ => -Real.log y) (c : ℝ) := (Real.continuousAt_log hc).neg
  obtain ⟨η,hη,hηNear⟩ := Metric.continuousAt_iff.mp hLog δ hδ
  let φ : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun z => max 0 (1 - dist (z : ℝ) (c : ℝ) / η),
      continuous_const.max (continuous_const.sub ((continuous_subtype_val.dist continuous_const).div_const _))⟩
  have hφ₀ (z : Icc (0 : ℝ) 1) : 0 ≤ φ z := le_max_left _ _
  have hφ₁ (z : Icc (0 : ℝ) 1) : φ z ≤ 1 := by
    change max 0 (1 - dist (z : ℝ) (c : ℝ) / η) ≤ 1
    exact max_le (by norm_num) (sub_le_self _ (div_nonneg dist_nonneg hη.le))
  have hInv (t : ℝ) (ht : 0 < t) : -Real.log ((laplaceTimePoint t : Icc (0 : ℝ) 1) : ℝ) = t := by
    simp [laplaceTimePoint,max_eq_left ht.le]
  have hφNear (t : ℝ) (ht : 0 < t) (hφ : 0 < φ (laplaceTimePoint t)) : dist t t₀ < δ := by
    change 0 < max 0 (1 - dist ((laplaceTimePoint t : Icc (0 : ℝ) 1) : ℝ) (c : ℝ) / η) at hφ
    have h := (lt_max_iff.mp hφ).resolve_left (lt_irrefl _)
    have h' : dist ((laplaceTimePoint t : Icc (0 : ℝ) 1) : ℝ) (c : ℝ) < η := by
      apply (div_lt_one hη).mp
      linarith only [h]
    have hLogNear := hηNear h'
    rw [hInv t ht,show -Real.log (c : ℝ) = t₀ from hInv t₀ ht₀] at hLogNear
    exact hLogNear
  let w (t : ℝ) := Real.exp (-t) * φ (laplaceTimePoint t)
  let J := Ioi (0 : ℝ)
  let Z := ∫ t in J, w t
  have hwc : Continuous w :=
    (Real.continuous_exp.comp continuous_neg).mul (φ.continuous.comp continuous_laplaceTimePoint)
  have hw₀ (t : ℝ) : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (hφ₀ _)
  have hw₁ (t : ℝ) : w t ≤ Real.exp (-t) :=
    mul_le_of_le_one_right (Real.exp_pos _).le (hφ₁ _)
  have hwI : IntegrableOn w J :=
    (integrableOn_exp_neg_Ioi 0).mono' hwc.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hw₀ t)]
      exact hw₁ t)
  have hZ : 0 < Z := by
    apply (integral_pos_iff_support_of_nonneg hw₀ hwI).mpr
    have hO : IsOpen (Function.support w) := hwc.isOpen_support
    rw [Measure.restrict_apply hO.measurableSet]
    apply (hO.inter isOpen_Ioi).measure_pos volume
    refine ⟨t₀,?_,ht₀⟩
    change Real.exp (-t₀) * φ (laplaceTimePoint t₀) ≠ 0
    have hφc : φ c = 1 := by
      change max 0 (1-dist (c : ℝ) (c : ℝ)/η) = 1
      simp
    rw [hφc,mul_one]
    exact (Real.exp_pos _).ne'
  let A (x : X) := (∫ t in J, w t * u t x)/Z
  have hA : Continuous A := by
    have h := continuous_laplaceObservable_of_moments u M hu hM hMom φ
    simpa only [A,w,J,mul_assoc] using h.div_const Z
  have huI (x : X) : IntegrableOn (fun t => w t * u t x) J :=
    hwI.mul_bdd (hu x).aestronglyMeasurable (ae_of_all _ fun t => hM t x)
  have hAapprox (x : X) : dist (A x) (u t₀ x) ≤ ε/3 := by
    rw [dist_eq_norm]
    change ‖(∫ t in J, w t * u t x)/Z-u t₀ x‖ ≤ ε/3
    have hSub : (∫ t in J, w t * u t x)/Z-u t₀ x =
        ((∫ t in J, w t * u t x)-u t₀ x*Z)/Z := by field_simp
    rw [hSub,show u t₀ x * Z = ∫ t in J, w t * u t₀ x by
      rw [integral_mul_const]; exact mul_comm _ _,
      ← integral_sub (huI x) (hwI.mul_const _),norm_div,Real.norm_of_nonneg hZ.le]
    apply (div_le_iff₀ hZ).mpr
    have hB : ∀ᵐ t ∂volume.restrict J, ‖w t * u t x - w t * u t₀ x‖ ≤ ε/3 * w t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (hw₀ t),mul_comm (ε/3)]
      rcases (hφ₀ (laplaceTimePoint t)).eq_or_lt with h0 | hpos
      · simp only [w,← h0,mul_zero,zero_mul,le_refl]
      · exact mul_le_mul_of_nonneg_left (hNear t ht (hφNear t ht hpos) x) (hw₀ t)
    exact (norm_integral_le_of_norm_le (hwI.const_mul (ε/3)) hB).trans_eq (integral_const_mul _ _)
  filter_upwards [Metric.continuousAt_iff'.mp hA.continuousAt (ε/3) (by positivity)]
    with y hy
  have hTri := dist_triangle (u t₀ y) (A y) (u t₀ x)
  have hTri' := dist_triangle (A y) (A x) (u t₀ x)
  rw [dist_comm (u t₀ y) (A y)] at hTri
  linarith only [hTri,hTri',hAapprox x,hAapprox y,hy]

end InterlacingDiffusions
