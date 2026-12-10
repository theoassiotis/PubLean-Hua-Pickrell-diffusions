module

public import InterlacingDiffusions.BrownianLink
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Endpoint strips for a conditional Vandermonde factor. Other ordered
coordinates lie outside the coordinate interval, so every root factor has a
uniform comparison on its middle half. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped BigOperators ENNReal

namespace InterlacingDiffusions

/-- The varying-coordinate part of the absolute Vandermonde. -/
def contactRootProduct {m : ℕ} (roots : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∏ j, |t-roots j|

theorem continuous_contactRootProduct {m : ℕ} (roots : Fin m → ℝ) :
    Continuous (contactRootProduct roots) := by
  exact continuous_finsetProd _ fun j _ => (continuous_id.sub continuous_const).abs

theorem contactRootProduct_nonneg {m : ℕ} (roots : Fin m → ℝ) (t : ℝ) :
    0≤contactRootProduct roots t := Finset.prod_nonneg fun _ _ => abs_nonneg _

/-- Each root outside the coordinate interval loses at most a factor four
when its argument moves to the middle half of that interval. -/
theorem abs_sub_le_four_mul_middle {a b r t s : ℝ} (hab : a≤b)
    (hr : r≤a ∨ b≤r) (ht : t∈Icc a b)
    (hs : s∈Icc (a+(b-a)/4) (b-(b-a)/4)) :
    |t-r|≤4*|s-r| := by
  rcases ht with ⟨ht1,ht2⟩
  rcases hs with ⟨hs1,hs2⟩
  rcases hr with hr|hr
  · rw [abs_of_nonneg (by linarith : 0≤t-r),abs_of_nonneg (by linarith : 0≤s-r)]
    linarith
  · rw [abs_of_nonpos (by linarith : t-r≤0),abs_of_nonpos (by linarith : s-r≤0)]
    linarith

theorem contactRootProduct_le_middle {m : ℕ} {roots : Fin m → ℝ} {a b t s : ℝ}
    (hab : a≤b) (hr : ∀ j, roots j≤a ∨ b≤roots j) (ht : t∈Icc a b)
    (hs : s∈Icc (a+(b-a)/4) (b-(b-a)/4)) :
    contactRootProduct roots t≤(4 : ℝ)^m*contactRootProduct roots s := by
  have hp : (∏ j, |t-roots j|) ≤ ∏ j, 4*|s-roots j| :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => abs_sub_le_four_mul_middle hab (hr j) ht hs)
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,contactRootProduct] using hp

/-- A genuine pointwise bound by the full interval mass, uniform over all
positions of the roots outside the interval. -/
theorem contactRootProduct_mul_gap_le_integral {m : ℕ} {roots : Fin m → ℝ} {a b t : ℝ}
    (hab : a≤b) (hr : ∀ j, roots j≤a ∨ b≤roots j) (ht : t∈Icc a b) :
    (b-a)*contactRootProduct roots t ≤
      2*(4 : ℝ)^m*(∫ s in a..b, contactRootProduct roots s) := by
  let A := a+(b-a)/4
  let B := b-(b-a)/4
  have hAB : A≤B := by dsimp [A,B]; linarith
  have hc := continuous_contactRootProduct roots
  have hmono := intervalIntegral.integral_mono_on hAB
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => contactRootProduct roots t) volume A B)
    (hc.intervalIntegrable A B |>.const_mul ((4 : ℝ)^m))
    (fun s hs => contactRootProduct_le_middle hab hr ht hs)
  simp only [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hmono
  have hsub : (∫ s in A..B, contactRootProduct roots s)≤∫ s in a..b, contactRootProduct roots s :=
    intervalIntegral.integral_mono_interval (by dsimp [A]; linarith) hAB (by dsimp [B]; linarith)
      (Filter.Eventually.of_forall (contactRootProduct_nonneg roots)) (hc.intervalIntegrable a b)
  have hp : 0≤(4 : ℝ)^m := by positivity
  have hm := mul_le_mul_of_nonneg_left hsub hp
  dsimp [A,B] at hmono
  nlinarith

/-- Any subinterval has mass bounded by its length times a uniform multiple
of the full mass. This includes strips touching either endpoint. -/
theorem integral_contactRootProduct_subinterval_le {m : ℕ} {roots : Fin m → ℝ} {a b c d : ℝ}
    (hab : a<b) (hr : ∀ j, roots j≤a ∨ b≤roots j)
    (hac : a≤c) (hcd : c≤d) (hdb : d≤b) :
    (∫ t in c..d, contactRootProduct roots t) ≤
      (2*(4 : ℝ)^m*((d-c)/(b-a)))*(∫ t in a..b, contactRootProduct roots t) := by
  let Q := ∫ t in a..b, contactRootProduct roots t
  let K := (2*(4 : ℝ)^m*Q)/(b-a)
  have hc := continuous_contactRootProduct roots
  have hpoint (t : ℝ) (ht : t∈Icc c d) : contactRootProduct roots t≤K := by
    exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (by
      simpa only [mul_comm] using contactRootProduct_mul_gap_le_integral hab.le hr ⟨hac.trans ht.1,ht.2.trans hdb⟩)
  have h := intervalIntegral.integral_mono_on hcd (hc.intervalIntegrable c d)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => K) volume c d) hpoint
  simp only [intervalIntegral.integral_const,smul_eq_mul] at h
  calc
    _ ≤ (d-c)*K := h
    _ = _ := by dsimp [K,Q]; ring

/-- Left endpoint strip, clipped to the coordinate interval. -/
theorem integral_contactRootProduct_leftStrip_le {m : ℕ} {roots : Fin m → ℝ} {a b ε : ℝ}
    (hab : a<b) (hr : ∀ j, roots j≤a ∨ b≤roots j) (hε : 0≤ε) :
    (∫ t in a..min (a+ε) b, contactRootProduct roots t) ≤
      min 1 (2*(4 : ℝ)^m*(ε/(b-a)))*(∫ t in a..b, contactRootProduct roots t) := by
  have hEnd : a≤min (a+ε) b := le_min (by linarith) hab.le
  have hc := continuous_contactRootProduct roots
  have hQ : 0≤∫ t in a..b, contactRootProduct roots t :=
    intervalIntegral.integral_nonneg_of_forall hab.le (contactRootProduct_nonneg roots)
  have h1 : (∫ t in a..min (a+ε) b, contactRootProduct roots t)≤∫ t in a..b, contactRootProduct roots t :=
    intervalIntegral.integral_mono_interval le_rfl hEnd (min_le_right _ _)
      (Filter.Eventually.of_forall (contactRootProduct_nonneg roots)) (hc.intervalIntegrable a b)
  have h2 := integral_contactRootProduct_subinterval_le hab hr le_rfl hEnd (min_le_right (a+ε) b)
  have hlen : min (a+ε) b-a≤ε := by have := min_le_left (a+ε) b; linarith
  have h2' : (∫ t in a..min (a+ε) b, contactRootProduct roots t) ≤
      (2*(4 : ℝ)^m*(ε/(b-a)))*(∫ t in a..b, contactRootProduct roots t) := by
    refine h2.trans ?_
    gcongr
  rw [min_mul_of_nonneg _ _ hQ,one_mul]
  exact le_min h1 h2'


/-- Right endpoint strip, clipped to the coordinate interval. -/
theorem integral_contactRootProduct_rightStrip_le {m : ℕ} {roots : Fin m → ℝ} {a b ε : ℝ}
    (hab : a<b) (hr : ∀ j, roots j≤a ∨ b≤roots j) (hε : 0≤ε) :
    (∫ t in max a (b-ε)..b, contactRootProduct roots t) ≤
      min 1 (2*(4 : ℝ)^m*(ε/(b-a)))*(∫ t in a..b, contactRootProduct roots t) := by
  have hEnd : max a (b-ε)≤b := max_le hab.le (by linarith)
  have hc := continuous_contactRootProduct roots
  have hQ : 0≤∫ t in a..b, contactRootProduct roots t :=
    intervalIntegral.integral_nonneg_of_forall hab.le (contactRootProduct_nonneg roots)
  have h1 : (∫ t in max a (b-ε)..b, contactRootProduct roots t)≤∫ t in a..b, contactRootProduct roots t :=
    intervalIntegral.integral_mono_interval (le_max_left _ _) hEnd le_rfl
      (Filter.Eventually.of_forall (contactRootProduct_nonneg roots)) (hc.intervalIntegrable a b)
  have h2 := integral_contactRootProduct_subinterval_le hab hr (le_max_left a (b-ε)) hEnd le_rfl
  have hlen : b-max a (b-ε)≤ε := by have := le_max_right a (b-ε); linarith
  have h2' : (∫ t in max a (b-ε)..b, contactRootProduct roots t) ≤
      (2*(4 : ℝ)^m*(ε/(b-a)))*(∫ t in a..b, contactRootProduct roots t) := by
    refine h2.trans ?_
    gcongr
  rw [min_mul_of_nonneg _ _ hQ,one_mul]
  exact le_min h1 h2'

/-- Exact coordinate factorization of the absolute Vandermonde. No strict
ordering or noncollision premise is needed for this polynomial identity. -/
theorem abs_vandermonde_insertNth {m : ℕ} (roots : Fin m → ℝ) (t : ℝ) (i : Fin (m+1)) :
    |vandermonde (i.insertNth t roots)| = |vandermonde roots| * contactRootProduct roots t := by
  let z : Fin (m+1) → ℝ := i.insertNth t roots
  let σ := i.cycleRange.symm
  have hperm : |vandermonde (z ∘ σ)| = |vandermonde z| := by
    change |(Matrix.vandermonde (z ∘ σ)).det| = _
    rw [show Matrix.vandermonde (z ∘ σ) = (Matrix.vandermonde z).submatrix σ id from rfl,
      Matrix.det_permute,abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,vandermonde]
  have hfirst : vandermonde (z ∘ σ) =
      (∏ j : Fin m, (z (i.succAbove j)-z i))*vandermonde (z ∘ i.succAbove) := by
    rw [vandermonde_eq_prod (z ∘ σ),Fin.prod_univ_succ,vandermonde_eq_prod (z ∘ i.succAbove)]
    simp only [Fin.prod_Ioi_zero,Fin.prod_Ioi_succ,Function.comp_apply,σ,
      Fin.cycleRange_symm_zero,Fin.cycleRange_symm_succ]
  rw [← hperm,hfirst,abs_mul,Finset.abs_prod]
  simp only [z,Fin.insertNth_comp_succAbove,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => abs_sub_comm _ _

/-- A conditional coordinate slice of the actual Vandermonde satisfies the
same endpoint strip estimate, including possible zero factors elsewhere. -/
theorem integral_abs_vandermonde_insertNth_leftStrip_le {m : ℕ} (roots : Fin m → ℝ)
    (i : Fin (m+1)) {a b ε : ℝ} (hab : a<b)
    (hr : ∀ j, roots j≤a ∨ b≤roots j) (hε : 0≤ε) :
    (∫ t in a..min (a+ε) b, |vandermonde (i.insertNth t roots)|) ≤
      min 1 (2*(4 : ℝ)^m*(ε/(b-a)))*(∫ t in a..b, |vandermonde (i.insertNth t roots)|) := by
  simp_rw [abs_vandermonde_insertNth]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (integral_contactRootProduct_leftStrip_le hab hr hε)
    (abs_nonneg (vandermonde roots))
  convert h using 1 <;> ring

/-- The corresponding upper-contact strip for the actual Vandermonde slice. -/
theorem integral_abs_vandermonde_insertNth_rightStrip_le {m : ℕ} (roots : Fin m → ℝ)
    (i : Fin (m+1)) {a b ε : ℝ} (hab : a<b)
    (hr : ∀ j, roots j≤a ∨ b≤roots j) (hε : 0≤ε) :
    (∫ t in max a (b-ε)..b, |vandermonde (i.insertNth t roots)|) ≤
      min 1 (2*(4 : ℝ)^m*(ε/(b-a)))*(∫ t in a..b, |vandermonde (i.insertNth t roots)|) := by
  simp_rw [abs_vandermonde_insertNth]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (integral_contactRootProduct_rightStrip_le hab hr hε)
    (abs_nonneg (vandermonde roots))
  convert h using 1 <;> ring


/-- Tonelli splitting of the actual coordinate Lebesgue box at any index. -/
theorem lintegral_Icc_fin_succAbove {m : ℕ} (a b : Fin (m+1) → ℝ)
    (i : Fin (m+1)) (f : (Fin (m+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in Icc a b, f z) =
      ∫⁻ roots in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ∫⁻ t in Icc (a i) (b i), f (i.insertNth t roots) := by
  let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm _
  have heπ : e ⁻¹' Icc a b = Icc (a i) (b i) ×ˢ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc a b).trans (Icc_prod_eq _ _)
  rw [← hem.setLIntegral_comp_preimage measurableSet_Icc hf,heπ,Measure.volume_eq_prod,
    setLIntegral_prod_symm (fun p => f (e p)) (show AEMeasurable (fun p => f (e p)) _ from
      (hf.comp e.measurable).aemeasurable)]
  rfl

private theorem lintegral_ofReal_Icc_eq_intervalIntegral (f : ℝ → ℝ) (hf : Continuous f)
    (hn : ∀ t, 0≤f t) {a b : ℝ} (hab : a≤b) :
    (∫⁻ t in Icc a b, ENNReal.ofReal (f t)) = ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hf.continuousOn.integrableOn_compact isCompact_Icc)
    (Filter.Eventually.of_forall hn),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

private theorem continuous_abs_vandermonde_insertNth {m : ℕ} (roots : Fin m → ℝ)
    (i : Fin (m+1)) : Continuous (fun t => |vandermonde (i.insertNth t roots)|) := by
  simp_rw [abs_vandermonde_insertNth]
  exact (continuous_contactRootProduct roots).const_mul _

/-- Quantitative endpoint-strip domination for the actual Lebesgue box
weighted by the absolute Vandermonde. The other intervals may touch. -/
theorem lintegral_abs_vandermonde_box_leftStrip_le {m : ℕ} (a b : Fin (m+1) → ℝ)
    (i : Fin (m+1)) (hgap : a i<b i)
    (hOrder : ∀ j k, j<k → b j≤a k) {ε : ℝ} (hε : 0≤ε) :
    (∫⁻ z in Icc a (Function.update b i (min (a i+ε) (b i))),
      ENNReal.ofReal |vandermonde z|) ≤
      ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(b i-a i))))*
        (∫⁻ z in Icc a b, ENNReal.ofReal |vandermonde z|) := by
  let κ := ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(b i-a i))))
  have hf : Measurable (fun z : Fin (m+1) → ℝ => ENNReal.ofReal |vandermonde z|) :=
    continuous_vandermonde.abs.measurable.ennreal_ofReal
  rw [lintegral_Icc_fin_succAbove _ _ i _ hf,lintegral_Icc_fin_succAbove _ _ i _ hf]
  have hRemove : Function.update b i (min (a i+ε) (b i)) ∘ i.succAbove=b ∘ i.succAbove := by
    funext j
    simp [Function.comp_def,Fin.succAbove_ne]
  rw [hRemove,Function.update_self]
  calc
    _ ≤ ∫⁻ roots in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        κ*(∫⁻ t in Icc (a i) (b i), ENNReal.ofReal |vandermonde (i.insertNth t roots)|) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro roots hRoots
      have hOutside (j : Fin m) : roots j≤a i ∨ b i≤roots j := by
        rcases lt_or_gt_of_ne (Fin.succAbove_ne i j) with hj|hj
        · exact Or.inl ((hRoots.2 j).trans (hOrder _ _ hj))
        · exact Or.inr ((hOrder _ _ hj).trans (hRoots.1 j))
      have hc := continuous_abs_vandermonde_insertNth roots i
      rw [lintegral_ofReal_Icc_eq_intervalIntegral _ hc (fun _ => abs_nonneg _)
        (le_min (by linarith) hgap.le),
        lintegral_ofReal_Icc_eq_intervalIntegral _ hc (fun _ => abs_nonneg _) hgap.le]
      have he := ENNReal.ofReal_le_ofReal (integral_abs_vandermonde_insertNth_leftStrip_le roots i hgap hOutside hε)
      simpa only [κ,ENNReal.ofReal_mul (by positivity : 0≤min 1 (2*(4 : ℝ)^m*(ε/(b i-a i))))] using he
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Quantitative endpoint-strip domination for the actual Lebesgue box
weighted by the absolute Vandermonde. The other intervals may touch. -/
theorem lintegral_abs_vandermonde_box_rightStrip_le {m : ℕ} (a b : Fin (m+1) → ℝ)
    (i : Fin (m+1)) (hgap : a i<b i)
    (hOrder : ∀ j k, j<k → b j≤a k) {ε : ℝ} (hε : 0≤ε) :
    (∫⁻ z in Icc (Function.update a i (max (a i) (b i-ε))) b,
      ENNReal.ofReal |vandermonde z|) ≤
      ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(b i-a i))))*
        (∫⁻ z in Icc a b, ENNReal.ofReal |vandermonde z|) := by
  let κ := ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(b i-a i))))
  have hf : Measurable (fun z : Fin (m+1) → ℝ => ENNReal.ofReal |vandermonde z|) :=
    continuous_vandermonde.abs.measurable.ennreal_ofReal
  rw [lintegral_Icc_fin_succAbove _ _ i _ hf,lintegral_Icc_fin_succAbove _ _ i _ hf]
  have hRemove : Function.update a i (max (a i) (b i-ε)) ∘ i.succAbove=a ∘ i.succAbove := by
    funext j
    simp [Function.comp_def,Fin.succAbove_ne]
  rw [hRemove,Function.update_self]
  calc
    _ ≤ ∫⁻ roots in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        κ*(∫⁻ t in Icc (a i) (b i), ENNReal.ofReal |vandermonde (i.insertNth t roots)|) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro roots hRoots
      have hOutside (j : Fin m) : roots j≤a i ∨ b i≤roots j := by
        rcases lt_or_gt_of_ne (Fin.succAbove_ne i j) with hj|hj
        · exact Or.inl ((hRoots.2 j).trans (hOrder _ _ hj))
        · exact Or.inr ((hOrder _ _ hj).trans (hRoots.1 j))
      have hc := continuous_abs_vandermonde_insertNth roots i
      rw [lintegral_ofReal_Icc_eq_intervalIntegral _ hc (fun _ => abs_nonneg _)
        (max_le hgap.le (by linarith)),
        lintegral_ofReal_Icc_eq_intervalIntegral _ hc (fun _ => abs_nonneg _) hgap.le]
      have he := ENNReal.ofReal_le_ofReal (integral_abs_vandermonde_insertNth_rightStrip_le roots i hgap hOutside hε)
      simpa only [κ,ENNReal.ofReal_mul (by positivity : 0≤min 1 (2*(4 : ℝ)^m*(ε/(b i-a i))))] using he
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]


/-- A coordinate cap of a closed box is again a closed box. -/
theorem Icc_inter_coordinate_le {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) (c : ℝ) :
    Icc a b ∩ {z | z i≤c} = Icc a (Function.update b i (min c (b i))) := by
  ext z
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hcap⟩
    refine ⟨hlo,fun j => ?_⟩
    by_cases hj : j=i
    · subst j
      simpa using le_min hcap (hhi i)
    · simpa [Function.update_of_ne hj] using hhi j
  · rintro ⟨hlo,hhi⟩
    have hcap : z i≤min c (b i) := by simpa using hhi i
    refine ⟨⟨hlo,fun j => ?_⟩,hcap.trans (min_le_left _ _)⟩
    by_cases hj : j=i
    · subst j
      exact hcap.trans (min_le_right _ _)
    · simpa [Function.update_of_ne hj] using hhi j

/-- A lower coordinate cap of a closed box. -/
theorem Icc_inter_coordinate_ge {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) (c : ℝ) :
    Icc a b ∩ {z | c≤z i} = Icc (Function.update a i (max (a i) c)) b := by
  ext z
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hcap⟩
    refine ⟨fun j => ?_,hhi⟩
    by_cases hj : j=i
    · subst j
      simpa using max_le (hlo i) hcap
    · simpa [Function.update_of_ne hj] using hlo j
  · rintro ⟨hlo,hhi⟩
    have hcap : max (a i) c≤z i := by simpa using hlo i
    refine ⟨⟨fun j => ?_,hhi⟩,(le_max_right _ _).trans hcap⟩
    by_cases hj : j=i
    · subst j
      exact (le_max_left _ _).trans hcap
    · simpa [Function.update_of_ne hj] using hlo j

private theorem fibre_interval_order {m : ℕ} {x : Fin (m+2) → ℝ} (hx : StrictMono x)
    (j k : Fin (m+1)) (hjk : j<k) : upper x j≤lower x k := by
  exact hx.monotone (by change j.val+1≤k.val; exact hjk)

/-- Actual Vandermonde contact-strip mass on the interlacing fibre. -/
theorem lintegral_vandermonde_fibre_lowerStrip_le {m : ℕ} (x : Fin (m+2) → ℝ)
    (hx : StrictMono x) (i : Fin (m+1)) {ε : ℝ} (hε : 0≤ε) :
    (∫⁻ y in fibre x ∩ {y | y i≤lower x i+ε}, ENNReal.ofReal (vandermonde y)) ≤
      ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(upper x i-lower x i))))*
        ENNReal.ofReal (vandermonde x / ((m+1).factorial : ℝ)) := by
  have hfull : (∫⁻ y in fibre x, ENNReal.ofReal |vandermonde y|) =
      ENNReal.ofReal (vandermonde x / ((m+1).factorial : ℝ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_vandermonde_fibre x).abs)
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]
    congr 1
    calc
      _ = ∫ y in fibre x, vandermonde y := by
        apply setIntegral_congr_fun (measurableSet_fibre x)
        intro y hy
        exact abs_of_nonneg (vandermonde_nonneg (monotone_of_mem_fibre hx.monotone hy))
      _ = _ := integral_vandermonde_fibre x hx
  have h := lintegral_abs_vandermonde_box_leftStrip_le (lower x) (upper x) i
    (hx (by change i.val < i.val + 1; omega)) (fibre_interval_order hx) hε
  rw [← Icc_inter_coordinate_le,← fibre,hfull] at h
  refine le_trans ?_ h
  apply setLIntegral_mono' (measurableSet_fibre x |>.inter
    (measurableSet_le (measurable_pi_apply i) measurable_const))
  intro y hy
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- The upper-contact analogue for the same actual fibre. -/
theorem lintegral_vandermonde_fibre_upperStrip_le {m : ℕ} (x : Fin (m+2) → ℝ)
    (hx : StrictMono x) (i : Fin (m+1)) {ε : ℝ} (hε : 0≤ε) :
    (∫⁻ y in fibre x ∩ {y | upper x i-ε≤y i}, ENNReal.ofReal (vandermonde y)) ≤
      ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(upper x i-lower x i))))*
        ENNReal.ofReal (vandermonde x / ((m+1).factorial : ℝ)) := by
  have hfull : (∫⁻ y in fibre x, ENNReal.ofReal |vandermonde y|) =
      ENNReal.ofReal (vandermonde x / ((m+1).factorial : ℝ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_vandermonde_fibre x).abs)
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]
    congr 1
    calc
      _ = ∫ y in fibre x, vandermonde y := by
        apply setIntegral_congr_fun (measurableSet_fibre x)
        intro y hy
        exact abs_of_nonneg (vandermonde_nonneg (monotone_of_mem_fibre hx.monotone hy))
      _ = _ := integral_vandermonde_fibre x hx
  have h := lintegral_abs_vandermonde_box_rightStrip_le (lower x) (upper x) i
    (hx (by change i.val < i.val + 1; omega)) (fibre_interval_order hx) hε
  rw [← Icc_inter_coordinate_ge,← fibre,hfull] at h
  refine le_trans ?_ h
  apply setLIntegral_mono' (measurableSet_fibre x |>.inter
    (measurableSet_le measurable_const (measurable_pi_apply i)))
  intro y hy
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end InterlacingDiffusions
