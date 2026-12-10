module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining
public import InterlacingDiffusions.Analysis.ActualRankTwoScalarDynkin
public import InterlacingDiffusions.Analysis.BlockProductTests

/-! Scalar product tests on strictly ordered disjoint supports under the
actual rank-two killed chamber semigroup. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "J" => interiorStrictChamber I 2
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "K" => actualFellerKMKernel (n := 2) F R hNull hc hk

set_option maxHeartbeats 900000 in
/-- Ordered scalar product tests integrate to the determinant of the two
actual scalar actions, with no extra factor of two. -/
theorem actualFellerKMKernel_integral_ordered_product
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (Cf Cg : ℝ) (hfB : ∀ y, ‖f y‖ ≤ Cf) (hgB : ∀ y, ‖g y‖ ≤ Cg)
    (hfI : ∀ y, f y ≠ 0 → y ∈ I) (hgI : ∀ y, g y ≠ 0 → y ∈ I)
    (hOrder : ∀ x y, f x ≠ 0 → g y ≠ 0 → x < y)
    (x : J) (t : ℝ≥0) :
    let X (i : Fin 2) : I := ⟨x.val i,x.property.2 i⟩
    let A (u : ℝ → ℝ) (i : Fin 2) := actualScalarTestAction F R u (t : ℝ) (X i)
    (∫ y : J, f (y.val 0)*g (y.val 1) ∂K t x) = A f 0*A g 1-A g 0*A f 1 := by
  intro X A
  by_cases ht : t = 0
  · have hCross : g (x.val 0)*f (x.val 1) = 0 := by
      by_contra h
      exact (not_lt_of_gt (x.property.1 (show (0 : Fin 2) < 1 by decide)))
        (hOrder (x.val 1) (x.val 0) (right_ne_zero_of_mul h) (left_ne_zero_of_mul h))
    simp [ht,A,X,actualScalarTestAction,F.kernel_zero R,hCross,Kernel.id_apply,integral_dirac]
  have ht' : 0 < t := bot_lt_iff_ne_bot.mpr ht
  let q : J × ScalarPositiveTime := (x,⟨t,ht'⟩)
  let d (v : I × ScalarPositiveTime) (y : ℝ) := p v.2.val v.1.val y
  have hMeas : Measurable (Function.uncurry d) :=
    actualLifetimeRegularDensity_measurable F R hNull hc hk
  have hNonneg (v : I × ScalarPositiveTime) (y : ℝ) : 0 ≤ d v y :=
    (actualLifetimeRegularDensity_properties F R hNull hc hk v.2.property).2.1 v.1 y
  have hRows (v : I × ScalarPositiveTime) := (actualLifetimeRegularDensity_properties F R hNull hc hk v.2.property).1 v.1
  have hPositive := (lifetimeKMPositiveKernel_properties_of_regular d F R hc
    (fun N _ hN => hNull N hN) hMeas hNonneg (fun v => (hRows v).2) q).1
  let μ : Measure (Fin 2 → ℝ) := volume.restrict J
  have hμ : μ ≤ (Measure.pi (fun _ : Fin 2 => volume)).restrict (strictChamber 2) := by
    rw [← volume_pi]
    exact Measure.restrict_mono_set _ (fun z hz => hz.1)
  have hDpos : ∀ᵐ y ∂μ, 0 ≤ determinantKernel (p t) x.val y := by
    filter_upwards [hPositive.filter_mono (ae_mono hμ)] with y hy
    have he (i : Fin 2) (u : ℝ) : realStartDensity d q.2 (x.val i) u = p t (x.val i) u :=
      realStartDensity_of_mem d q.2 (X i) u
    change 0 ≤ (Matrix.of fun i j => realStartDensity d q.2 (x.val i) (y j)).det at hy
    simpa only [determinantKernel,he] using hy
  let H (y : Fin 2 → ℝ) := f (y 0)*g (y 1)
  have hHm : Measurable H := (hf.comp (measurable_pi_apply 0)).mul (hg.comp (measurable_pi_apply 1))
  obtain ⟨hd,hMap⟩ := actualFellerKMKernel_map_physicalDensity F R hNull hc hk ht' x
  have hRowInt : (∫ y : J, f (y.val 0)*g (y.val 1) ∂K t x) =
      ∫ y : Fin 2 → ℝ, determinantKernel (p t) x.val y * H y := by
    calc
      _ = ∫ y, H y ∂Measure.map Subtype.val (K t x) :=
        (integral_map measurable_subtype_coe.aemeasurable hHm.aestronglyMeasurable).symm
      _ = ∫ y, determinantKernel (p t) x.val y * H y ∂μ := by
        rw [hMap,integral_withDensity_eq_integral_toReal_smul hd
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (hDpos.mono fun y hy => by
          change (ENNReal.ofReal (determinantKernel (p t) x.val y)).toReal • H y = _
          rw [ENNReal.toReal_ofReal hy,smul_eq_mul])
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        have hH0 : H y = 0 := by
          by_contra h
          have hy0 := left_ne_zero_of_mul h
          have hy1 := right_ne_zero_of_mul h
          apply hy
          exact ⟨Fin.strictMono_iff_lt_succ.mpr (fun i => by
            fin_cases i
            exact hOrder _ _ hy0 hy1),fun i => by
              fin_cases i
              · exact hfI _ hy0
              · exact hgI _ hy1⟩
        rw [hH0,mul_zero]
  rw [hRowInt]
  let u (i : Fin 2) (y : ℝ) := if i = 0 then f y else g y
  let V (i _ : Fin 2) (y : ℝ) := p t (x.val i) y
  have hUv (i j : Fin 2) : Integrable (fun y => u j y*V i j y) volume := by
    have hi : Integrable (p t (x.val i)) volume := (hRows (X i,q.2)).1
    by_cases hj : j = 0
    · simpa only [u,V,hj,ite_true] using
        (hi.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hfB))
    · simpa only [u,V,hj,ite_false] using
        (hi.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hgB))
  have hColumns := integral_productTest_det_columns_pi (fun _ : Fin 2 => volume) u V hUv
  have hRaw (y : Fin 2 → ℝ) :
      (∏ j, u j (y j)) * (Matrix.of fun i j => V i j (y j)).det =
        determinantKernel (p t) x.val y * H y := by
    simp [Fin.prod_univ_two,u,V,determinantKernel,H,mul_comm]
  simp_rw [hRaw,← volume_pi] at hColumns
  rw [hColumns, Matrix.det_fin_two]
  have he (i j : Fin 2) :
      (∫ y, u j y * V i j y) = A (u j) i := by
    change (∫ y, u j y * p t (x.val i) y) = ∫ y, u j y ∂F.kernel R (X i,(t:ℝ).toNNReal)
    have hrow : F.kernel R (X i,t) = volume.withDensity (fun y => ENNReal.ofReal (p t (x.val i) y)) :=
      (hRows (X i,q.2)).2
    rw [Real.toNNReal_coe,hrow]
    have hdens : Measurable (p t (x.val i)) :=
      hMeas.comp (measurable_const.prodMk measurable_id : Measurable (fun y : ℝ => ((X i,q.2),y)))
    rw [integral_withDensity_eq_integral_toReal_smul hdens.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y => by
      change u j y * p t (x.val i) y = (ENNReal.ofReal (p t (x.val i) y)).toReal • u j y
      rw [ENNReal.toReal_ofReal (hNonneg (X i,q.2) _),smul_eq_mul,mul_comm])
  simp only [Matrix.of_apply,he]
  simp [u]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
