module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! The constant ground state under the conservative,
probability-normalized speed measure. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A finite speed measure can be normalized using the free scale
constant of the same scalar diffusion. -/
theorem exists_probability_scalarSpeedMeasure
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hFinite : scalarSpeedMeasure a b I c k univ < ⊤) :
    ∃ k' : ℝ, 0 < k' ∧ scalarSpeedMeasure a b I c k' univ = 1 := by
  let u := scalarSpeedMeasure a b I c k univ
  have hne : u ≠ 0 := by
    intro hu
    have hv := volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk hu
    rw [Measure.restrict_apply_univ] at hv
    exact (Measure.measure_pos_of_mem_nhds (μ := (volume : Measure ℝ))
      (R.isOpen.mem_nhds hc)).ne' hv
  let s := u.toReal
  have hs : 0 < s := ENNReal.toReal_pos hne hFinite.ne
  refine ⟨k*s,mul_pos hk hs,?_⟩
  have hScale : scalarSpeedMeasure a b I c (k*s) =
      ENNReal.ofReal s⁻¹ • scalarSpeedMeasure a b I c k := by
    unfold scalarSpeedMeasure
    rw [← withDensity_smul _ (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal]
    apply withDensity_congr_ae
    exact ae_of_all _ fun x => by
      change ENNReal.ofReal (scalarSpeedWeight a b I c (k*s) x) =
        ENNReal.ofReal s⁻¹ * ENNReal.ofReal (scalarSpeedWeight a b I c k x)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
      congr 1
      by_cases hx : x ∈ I
      · simp only [scalarSpeedWeight,indicator_of_mem hx,scalarSpeedDensity,scalarScaleDensity,
          one_div,mul_inv_rev]
        ring
      · simp [scalarSpeedWeight,indicator_of_notMem hx]
  rw [hScale,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_inv_of_pos hs,
    ENNReal.ofReal_toReal hFinite.ne]
  exact ENNReal.inv_mul_cancel hne hFinite.ne

/-- A positive-rate reversible mode is orthogonal to constants under
conservativity. Only one positive time is needed. -/
theorem integral_eigenfunction_eq_zero_of_conservative
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (κ : Kernel A A) (hMass : ∀ x, κ x univ ≤ 1)
    (hConservative : ∀ᵐ x ∂μ, κ x univ = 1)
    (hRev : Measure.map Prod.swap (μ ⊗ₘ κ) = μ ⊗ₘ κ)
    (φ : A → ℝ) (hφM : Measurable φ) (hφI : Integrable φ μ) {rate : ℝ} (hrate : 0 < rate)
    (hEig : (fun x => ∫ y, φ y ∂κ x) =ᵐ[μ] fun x => Real.exp (-rate) * φ x) :
    ∫ x, φ x ∂μ = 0 := by
  let : IsFiniteKernel κ := ⟨⟨1,ENNReal.one_lt_top,hMass⟩⟩
  have h := reversibleKernel_integral_product μ κ hMass hRev φ (fun _ => 1)
    hφM hφI measurable_const 1 zero_le_one (by simp)
  have hL : (∫ x, φ x * (∫ _ : A, (1:ℝ) ∂κ x) ∂μ) = ∫ x, φ x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hConservative] with x hx
    simp only [integral_const,measureReal_def,hx,ENNReal.toReal_one,one_smul,mul_one]
  have hR : (∫ y, (∫ x, φ x ∂κ y) * 1 ∂μ) = Real.exp (-rate) * ∫ x, φ x ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hEig] with x hx
    exact (mul_one _).trans hx
  rw [hL,hR] at h
  have hStrict : Real.exp (-rate) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hrate)
  have hZero : (1-Real.exp (-rate)) * (∫ x, φ x ∂μ) = 0 := by
    rw [sub_mul,one_mul,← h,sub_self]
  exact (mul_eq_zero.mp hZero).resolve_left (sub_pos.mpr hStrict).ne'

/-- Completeness puts the constant function in the first eigenspace.
Under unit speed mass and the positive orientation the first mode is one. -/
theorem conservativeSpectralBasis_first_eq_one_ae
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → A → ℝ)
    (hRep : ∀ j, (fun x => e j x) =ᵐ[μ] fun x => (φ j x : ℂ))
    (rate : ℕ → ℝ) (hrate₀ : 0 ≤ rate 0) (hOrder : StrictMono rate)
    (hφ₀ : ∀ᵐ x ∂μ, 0 < φ 0 x)
    (hMean : ∀ j, 0 < rate j → (∫ x, φ j x ∂μ) = 0) :
    rate 0 = 0 ∧ φ 0 =ᵐ[μ] fun _ => (1 : ℝ) := by
  let hConst : MemLp (fun _ : A => (1 : ℂ)) 2 μ := memLp_const 1
  let C : Lp ℂ 2 μ := hConst.toLp _
  have hC : (fun x => C x) =ᵐ[μ] fun _ => (1 : ℂ) := MemLp.coeFn_toLp hConst
  have hInner (j : ℕ) : inner ℂ (e j) C = ((∫ x, φ j x ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hRep j,hC] with x hx hcx
    change inner ℂ (e j x) (C x) = (φ j x : ℂ)
    rw [hx,hcx,RCLike.inner_apply']
    simp
  have hCne : C ≠ 0 := by
    intro he
    have hFalse : ∀ᵐ x ∂μ, False := by
      filter_upwards [hC,Lp.coeFn_zero (μ := μ) (p := 2) (E := ℂ)] with x hx hz
      change C x = 1 at hx
      change (0 : Lp ℂ 2 μ) x = 0 at hz
      rw [he,hz] at hx
      exact zero_ne_one hx
    obtain ⟨_,h⟩ := hFalse.exists
    exact h
  have hEq₀ : rate 0 = 0 := by
    by_contra hne
    have hPos (j : ℕ) : 0 < rate j :=
      (lt_of_le_of_ne hrate₀ (fun h => hne h.symm)).trans_le (hOrder.monotone (Nat.zero_le j))
    apply hCne
    apply e.repr.injective
    ext j
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hInner j,hMean j (hPos j)]
    simp
  let c := ∫ x, φ 0 x ∂μ
  have hEq : C = (c : ℂ) • e 0 := by
    apply e.repr.injective
    ext j
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hInner j,inner_smul_right,
      (orthonormal_iff_ite.mp e.orthonormal j 0)]
    by_cases hj : j = 0
    · subst j
      simp [c]
    · have hPos : 0 < rate j := hEq₀ ▸ hOrder (Nat.pos_of_ne_zero hj)
      simp [hj,hMean j hPos]
  have hScalar : ∀ᵐ x ∂μ, (1:ℝ) = c * φ 0 x := by
    filter_upwards [hRep 0,hC,Lp.coeFn_smul (c : ℂ) (e 0)] with x hx hcx hsmul
    have hV : C x = (c : ℂ) * e 0 x := by
      rw [hEq]
      exact hsmul
    rw [hcx,hx,← Complex.ofReal_mul] at hV
    exact Complex.ofReal_injective (by simpa using hV)
  have hPos : 0 < c := by
    obtain ⟨x,hx,he⟩ := (hφ₀.and hScalar).exists
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h hx.le
    linarith only [he,hn]
  have hSquare : (1:ℝ) = c*c := by
    have h := integral_congr_ae hScalar
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
      integral_const_mul] using h
  have hc : c = 1 := by
    have hz : (c-1)*(c+1) = 0 := by nlinarith only [hSquare]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (add_pos hPos zero_lt_one).ne')
  refine ⟨hEq₀,?_⟩
  filter_upwards [hScalar] with x hx
  simpa only [hc,one_mul] using hx.symm

/-- The actual conservative spectral first mode is one at every
interior point, with probability-normalized speed measure. -/
theorem conservativeSpeedSpectralBasis_first_eq_one
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hSpeed : scalarSpeedMeasure a b I c k univ = 1)
    (κ : Kernel ℝ ℝ) (hMass : ∀ x, κ x univ ≤ 1)
    (hConservative : ∀ᵐ x ∂scalarSpeedMeasure a b I c k, κ x univ = 1)
    (hRev : Measure.map Prod.swap (scalarSpeedMeasure a b I c k ⊗ₘ κ) =
      scalarSpeedMeasure a b I c k ⊗ₘ κ)
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 (scalarSpeedMeasure a b I c k)))
    (φ : ℕ → ℝ → ℝ) (hφM : ∀ j, Measurable (φ j)) (hφC : ContinuousOn (φ 0) I)
    (hφ₀ : ∀ x ∈ I, 0 < φ 0 x)
    (hRep : ∀ j, (fun x => e j x) =ᵐ[scalarSpeedMeasure a b I c k] fun x => (φ j x : ℂ))
    (rate : ℕ → ℝ) (hrate₀ : 0 ≤ rate 0) (hOrder : StrictMono rate)
    (hEig : ∀ j, (fun x => ∫ y, φ j y ∂κ x) =ᵐ[scalarSpeedMeasure a b I c k]
      fun x => Real.exp (-rate j) * φ j x) :
    rate 0 = 0 ∧ EqOn (φ 0) (fun _ => (1 : ℝ)) I := by
  let μ := scalarSpeedMeasure a b I c k
  let : IsProbabilityMeasure μ := ⟨hSpeed⟩
  have hφI (j : ℕ) : Integrable (φ j) μ := by
    have h := MemLp.ae_eq (hRep j) (Lp.memLp (e j))
    exact (h.congr_norm (hφM j).aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real (φ j x))).integrable (by norm_num)
  have hIn : ∀ᵐ x ∂μ, x ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R)
  have hPos : ∀ᵐ x ∂μ, 0 < φ 0 x := hIn.mono hφ₀
  obtain ⟨hRate,hAe⟩ := conservativeSpectralBasis_first_eq_one_ae μ e φ hRep rate hrate₀ hOrder hPos
    (fun j hj => integral_eigenfunction_eq_zero_of_conservative μ κ hMass hConservative hRev
      (φ j) (hφM j) (hφI j) hj (hEig j))
  have hAC := volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk
  exact ⟨hRate,Measure.eqOn_open_of_ae_eq (hAe.filter_mono hAC.ae_le) R.isOpen hφC continuousOn_const⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
