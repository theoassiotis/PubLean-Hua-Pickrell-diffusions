module

public import InterlacingDiffusions.Analysis.VandermondeContactStrip
public import LaguerreEvolution.Internal.SoftAbsoluteCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Uniform square-root curvature bounds for actual Vandermonde fibres.
The smoothing scale disappears by FTC for the literal bounded slope. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

theorem continuous_softAbsoluteCurvature (ε : ℝ) (hε : 0<ε) :
    Continuous (softAbsoluteCurvature ε) := by
  exact continuous_const.div ((((continuous_id.pow 2).add continuous_const).sqrt).pow 3)
    (fun x => pow_ne_zero _ (softAbsolute_radius_pos ε x hε).ne')

/-- Actual curvature mass is bounded by two on every real interval,
uniformly in the positive smoothing scale and the location of the wall. -/
theorem integral_softAbsoluteCurvature_shift_le_two (ε wall a b : ℝ) (hε : 0<ε) :
    (∫ t in a..b, softAbsoluteCurvature ε (t-wall))≤2 := by
  have hc : Continuous (fun t => softAbsoluteCurvature ε (t-wall)) :=
    (continuous_softAbsoluteCurvature ε hε).comp (continuous_id.sub continuous_const)
  have hd (t : ℝ) : HasDerivAt (fun t => softAbsoluteSlope ε (t-wall))
      (softAbsoluteCurvature ε (t-wall)) t := by
    simpa only [Function.comp_def,id_eq,mul_one] using (hasDerivAt_softAbsoluteSlope ε (t-wall) hε).comp t
      ((hasDerivAt_id t).sub_const wall)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable a b)]
  have ha := abs_le.mp (softAbsoluteSlope_abs_le_one ε (a-wall) hε)
  have hb := abs_le.mp (softAbsoluteSlope_abs_le_one ε (b-wall) hε)
  linarith

/-- Conditional root-product curvature estimate, uniform in ε. -/
theorem integral_contactRootProduct_curvature_le {m : ℕ} {roots : Fin m → ℝ}
    {a b : ℝ} (hab : a<b) (hr : ∀ j, roots j≤a ∨ b≤roots j)
    (ε wall : ℝ) (hε : 0<ε) :
    (∫ t in a..b, softAbsoluteCurvature ε (t-wall)*contactRootProduct roots t) ≤
      ((4 : ℝ)*4^m/(b-a))*(∫ t in a..b, contactRootProduct roots t) := by
  let Q := ∫ t in a..b, contactRootProduct roots t
  let K := (2*(4 : ℝ)^m*Q)/(b-a)
  have hQ : 0≤Q := intervalIntegral.integral_nonneg_of_forall hab.le (contactRootProduct_nonneg roots)
  have hK : 0≤K := by dsimp [K]; positivity
  have hpoint (t : ℝ) (ht : t∈Icc a b) : contactRootProduct roots t≤K := by
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    simpa only [mul_comm] using contactRootProduct_mul_gap_le_integral hab.le hr ht
  have hc : Continuous (fun t => softAbsoluteCurvature ε (t-wall)) :=
    (continuous_softAbsoluteCurvature ε hε).comp (continuous_id.sub continuous_const)
  have h := intervalIntegral.integral_mono_on (μ := volume) hab.le
    ((hc.mul (continuous_contactRootProduct roots)).intervalIntegrable a b)
    ((hc.mul continuous_const).intervalIntegrable a b)
    (fun t ht => mul_le_mul_of_nonneg_left (hpoint t ht) (softAbsoluteCurvature_nonneg _ _))
  calc
    _ ≤ ∫ t in a..b, softAbsoluteCurvature ε (t-wall)*K := h
    _ = K*(∫ t in a..b, softAbsoluteCurvature ε (t-wall)) := by
      rw [intervalIntegral.integral_mul_const,mul_comm]
    _ ≤ K*2 := mul_le_mul_of_nonneg_left (integral_softAbsoluteCurvature_shift_le_two ε wall a b hε) hK
    _ = _ := by dsimp [K,Q]; ring

/-- The same bound for an actual varying-coordinate Vandermonde slice. -/
theorem integral_abs_vandermonde_insertNth_curvature_le {m : ℕ} (roots : Fin m → ℝ)
    (i : Fin (m+1)) {a b : ℝ} (hab : a<b) (hr : ∀ j, roots j≤a ∨ b≤roots j)
    (ε wall : ℝ) (hε : 0<ε) :
    (∫ t in a..b, softAbsoluteCurvature ε (t-wall)*|vandermonde (i.insertNth t roots)|) ≤
      ((4 : ℝ)*4^m/(b-a))*(∫ t in a..b, |vandermonde (i.insertNth t roots)|) := by
  simp_rw [abs_vandermonde_insertNth]
  have he (t : ℝ) : softAbsoluteCurvature ε (t-wall)*(|vandermonde roots| * contactRootProduct roots t) =
      |vandermonde roots| * (softAbsoluteCurvature ε (t-wall)*contactRootProduct roots t) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (integral_contactRootProduct_curvature_le hab hr ε wall hε)
    (abs_nonneg (vandermonde roots))
  convert h using 1 <;> ring

private theorem lintegral_ofReal_Icc_eq_intervalIntegral (f : ℝ → ℝ) (hf : Continuous f)
    (hn : ∀ t, 0≤f t) {a b : ℝ} (hab : a≤b) :
    (∫⁻ t in Icc a b, ENNReal.ofReal (f t)) = ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_compact isCompact_Icc)
    (Filter.Eventually.of_forall hn),integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]

/-- Tonelli transfers the slice bound to the actual coordinate Lebesgue
box. The wall can be placed at either endpoint, or anywhere else. -/
theorem lintegral_abs_vandermonde_box_curvature_le {m : ℕ} (a b : Fin (m+1) → ℝ)
    (i : Fin (m+1)) (hgap : a i<b i) (hOrder : ∀ j k, j<k → b j≤a k)
    (ε wall : ℝ) (hε : 0<ε) :
    (∫⁻ z in Icc a b, ENNReal.ofReal (softAbsoluteCurvature ε (z i-wall))*ENNReal.ofReal |vandermonde z|) ≤
      ENNReal.ofReal ((4 : ℝ)*4^m/(b i-a i))*(∫⁻ z in Icc a b, ENNReal.ofReal |vandermonde z|) := by
  have hc := continuous_softAbsoluteCurvature ε hε
  have hf : Measurable (fun z : Fin (m+1) → ℝ =>
      ENNReal.ofReal (softAbsoluteCurvature ε (z i-wall))*ENNReal.ofReal |vandermonde z|) :=
    ((hc.comp ((continuous_apply i).sub continuous_const)).measurable.ennreal_ofReal).mul
      continuous_vandermonde.abs.measurable.ennreal_ofReal
  rw [lintegral_Icc_fin_succAbove _ _ i _ hf,
    lintegral_Icc_fin_succAbove _ _ i _ continuous_vandermonde.abs.measurable.ennreal_ofReal]
  calc
    _ ≤ ∫⁻ roots in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ENNReal.ofReal ((4 : ℝ)*4^m/(b i-a i))*
          (∫⁻ t in Icc (a i) (b i), ENNReal.ofReal |vandermonde (i.insertNth t roots)|) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro roots hRoots
      have hOutside (j : Fin m) : roots j≤a i ∨ b i≤roots j := by
        rcases lt_or_gt_of_ne (Fin.succAbove_ne i j) with hj|hj
        · exact Or.inl ((hRoots.2 j).trans (hOrder _ _ hj))
        · exact Or.inr ((hOrder _ _ hj).trans (hRoots.1 j))
      have hContV : Continuous (fun t => |vandermonde (i.insertNth t roots)|) := by
        simp_rw [abs_vandermonde_insertNth]
        exact (continuous_contactRootProduct roots).const_mul _
      simp_rw [Fin.insertNth_apply_same,
        ← ENNReal.ofReal_mul (softAbsoluteCurvature_nonneg ε _)]
      have hProdCont : Continuous (fun t => softAbsoluteCurvature ε (t-wall)*|vandermonde (i.insertNth t roots)|) :=
        ((continuous_softAbsoluteCurvature ε hε).comp (continuous_id.sub continuous_const)).mul hContV
      rw [lintegral_ofReal_Icc_eq_intervalIntegral
        (fun t => softAbsoluteCurvature ε (t-wall)*|vandermonde (i.insertNth t roots)|) hProdCont
        (fun t => mul_nonneg (softAbsoluteCurvature_nonneg _ _) (abs_nonneg _)) hgap.le,
        lintegral_ofReal_Icc_eq_intervalIntegral _ hContV (fun _ => abs_nonneg _) hgap.le]
      have h := ENNReal.ofReal_le_ofReal (integral_abs_vandermonde_insertNth_curvature_le roots i hgap hOutside ε wall hε)
      simpa only [ENNReal.ofReal_mul (by positivity : 0≤(4 : ℝ)*4^m/(b i-a i))] using h
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Actual positive Vandermonde fibre curvature, with no remaining
regularization scale on the right hand side. -/
theorem lintegral_vandermonde_fibre_curvature_le {m : ℕ} (x : Fin (m+2) → ℝ)
    (hx : StrictMono x) (i : Fin (m+1)) (ε wall : ℝ) (hε : 0<ε) :
    (∫⁻ y in fibre x, ENNReal.ofReal (softAbsoluteCurvature ε (y i-wall))*ENNReal.ofReal (vandermonde y)) ≤
      ENNReal.ofReal ((4 : ℝ)*4^m/(upper x i-lower x i))*
        ENNReal.ofReal (vandermonde x / ((m+1).factorial : ℝ)) := by
  have hfull : (∫⁻ y in fibre x, ENNReal.ofReal |vandermonde y|) =
      ENNReal.ofReal (vandermonde x / ((m+1).factorial : ℝ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_vandermonde_fibre x).abs)
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]
    congr 1
    calc
      _ = ∫ y in fibre x, vandermonde y := by
        apply setIntegral_congr_fun (measurableSet_fibre x)
        intro y hy
        exact abs_of_nonneg (vandermonde_nonneg (monotone_of_mem_fibre hx.monotone hy))
      _ = _ := integral_vandermonde_fibre x hx
  have h := lintegral_abs_vandermonde_box_curvature_le (lower x) (upper x) i
    (hx (by change i.val < i.val + 1; omega))
    (fun j k hjk => hx.monotone (by change j.val+1≤k.val; exact hjk)) ε wall hε
  change (∫⁻ y in fibre x, _*ENNReal.ofReal |vandermonde y|)≤_ at h
  change _ ≤ ENNReal.ofReal ((4 : ℝ)*4^m/(upper x i-lower x i)) *
    (∫⁻ y in fibre x, ENNReal.ofReal |vandermonde y|) at h
  rw [hfull] at h
  refine le_trans ?_ h
  apply lintegral_mono
  intro y
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (le_abs_self _)) bot_le

end InterlacingDiffusions
