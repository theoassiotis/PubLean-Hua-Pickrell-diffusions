module

public import InterlacingDiffusions.Analysis.SpectralScaleFluxFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKMKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.DualScaleFluxEigenfunction

/-! The actual killed dual Karlin–McGregor eigenfunction in Proposition
3.39. The one-particle input is the genuine lifetime relation (43). -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory ContDiff BigOperators
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The nonnegative Doob weight (42) on the actual chamber of the dual. -/
def actualDualSpectralWeight {n : ℕ} {I : Set ℝ} (a b : ℝ → ℝ) (c k : ℝ)
    (φ : Fin (n+1) → ℝ → ℝ) (x : interiorStrictChamber I n) : ℝ≥0∞ :=
  ENNReal.ofReal (spectralDeterminant (fun j : Fin n => scalarScaleFlux a b c k (φ j.succ)) x.val)

/-- Its measurability uses only interior differentiability and the
continuous, strictly positive scale density. -/
theorem measurable_actualDualSpectralWeight {n : ℕ} {I : Set ℝ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (φ : Fin (n+1) → ℝ → ℝ) (hφ : ∀ j : Fin n, ContDiffOn ℝ 1 (φ j.succ) I) :
    Measurable (actualDualSpectralWeight (I := I) a b c k φ) := by
  apply Measurable.ennreal_ofReal
  unfold spectralDeterminant
  change Measurable (fun x : interiorStrictChamber I n =>
    (Matrix.of (fun i j : Fin n => scalarScaleFlux a b c k (φ i.succ) (x.val j))).det)
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.measurable_fun_sum _ fun σ _ => measurable_const.mul ?_
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have hc : ContinuousOn (scalarScaleFlux a b c k (φ (σ i).succ)) I :=
    ((hφ (σ i)).continuousOn_deriv_of_isOpen R.isOpen le_rfl).div (R.scaleDensity_continuousOn hc k)
      (fun y _ => (scalarScaleDensity_pos a b c hk y).ne')
  exact (continuousOn_iff_continuous_domRestrict.mp hc).measurable.comp
    (((measurable_pi_apply i).comp measurable_subtype_coe).codRestrict
      (fun x : interiorStrictChamber I n => x.property.2 i))

section ActualScalarKM

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b aD bD : ℝ → ℝ} {I : Set ℝ} {c k kD : ℝ} {E : ScalarInteriorExhaustion I c}
  (G : LifetimeScalarKernelFamily aD bD E hB ℱ hBa hind)
  (RD : ScalarDiffusionRegularOn aD bD I) (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) (hk : 0 < k) (hkD : 0 < kD)

local notation "Khat" => actualFellerKMKernel G RD hNull hc hkD

include hc hkD in
private theorem integrable_boundedInterior_actual_row
    (f : ℝ → ℝ) (hf : ContinuousOn f I) (C : ℝ) (hC : ∀ y ∈ I, ‖f y‖ ≤ C)
    (x : I) {t : ℝ≥0} (ht : 0 < t) : Integrable f (G.kernel RD (x,t)) := by
  let μ := G.kernel RD (x,t)
  have : IsFiniteMeasure μ := ⟨(G.kernel_mass_le_one RD (x,t)).trans_lt ENNReal.one_lt_top⟩
  have hμ : ∀ᵐ y ∂μ, y ∈ I :=
    (G.kernel_absolutelyContinuous_speedMeasure RD hc hkD x ht).ae_le
      (ae_mem_scalarSpeedMeasure RD c kD)
  have hM := hf.aestronglyMeasurable (μ := μ) RD.isOpen.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at hM
  exact Integrable.of_bound hM C (hμ.mono hC)

include R hk in
/-- The positive spectral determinant inherits its exponential eigenvalue
from the actual scalar rows. The dual coefficients may be given in a
physical regular extension, since the input uses its real scalar law. -/
theorem actualDualSpectralWeight_eigen_of_scalar {n : ℕ}
    (φ : Fin (n+1) → ℝ → ℝ) (rate : Fin (n+1) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ n (φ j) I)
    (hφ₁ : ∀ j : Fin n, ContDiffOn ℝ 1 (φ j.succ) I)
    (hBound : ∀ j : Fin n, ∃ C : ℝ, ∀ y ∈ I,
      ‖scalarScaleFlux a b c k (φ j.succ) y‖ ≤ C)
    (hScalar : ∀ (j : Fin n) (x : I) (t : ℝ≥0),
      (∫ y, scalarScaleFlux a b c k (φ j.succ) y ∂G.kernel RD (x,t)) =
        Real.exp (-rate j.succ*(t:ℝ)) * scalarScaleFlux a b c k (φ j.succ) x.val)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (t : ℝ≥0) (x : interiorStrictChamber I n) :
    (∫⁻ y, actualDualSpectralWeight a b c k φ y ∂Khat t x) =
      ENNReal.ofReal (Real.exp (-(∑ j : Fin n, rate j.succ)*(t:ℝ))) *
        actualDualSpectralWeight a b c k φ x := by
  rcases eq_or_lt_of_le t.coe_nonneg with ht | ht
  · have ht' : t = 0 := by exact_mod_cast ht.symm
    rw [ht',actualFellerKMKernel_zero]
    simp only [Kernel.id_apply,NNReal.coe_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul]
    exact lintegral_dirac' _ (measurable_actualDualSpectralWeight R hc hk φ hφ₁)
  have ht' : 0 < t := NNReal.coe_pos.mp ht
  let T : ScalarPositiveTime := ⟨t,ht'⟩
  let p₀ := fun q : I × ScalarPositiveTime => actualLifetimeRegularDensity G RD hNull hc hkD q.2.val q.1.val
  let p := realStartDensity p₀ T
  let f := fun j : Fin n => scalarScaleFlux a b c k (φ j.succ)
  let ρ (j : Fin n) := Real.exp (-rate j.succ*(t:ℝ))
  have hpM := actualLifetimeRegularDensity_measurable G RD hNull hc hkD
  have hqM : Measurable (uncurry p) :=
    (measurable_realStartDensity R.isOpen.measurableSet p₀ hpM).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hpP (q : I × ScalarPositiveTime) := actualLifetimeRegularDensity_properties
    G RD hNull hc hkD q.2.property
  have hpRow (i : Fin n) : G.kernel RD (⟨x.val i,x.property.2 i⟩,t) =
        volume.withDensity (fun y => ENNReal.ofReal (p (x.val i) y)) := by
    simpa only [p,realStartDensity,p₀,T,x.property.2 i,dite_true] using
      (hpP (⟨x.val i,x.property.2 i⟩,T)).1 ⟨x.val i,x.property.2 i⟩ |>.2
  have hpNN (i : Fin n) (y : ℝ) : 0 ≤ p (x.val i) y := by
    simpa only [p,realStartDensity,p₀,T,x.property.2 i,dite_true] using
      (hpP (⟨x.val i,x.property.2 i⟩,T)).2.1 ⟨x.val i,x.property.2 i⟩ y
  have hi (i j : Fin n) : Integrable (fun y => p (x.val i) y * f j y) volume := by
    obtain ⟨C,hC⟩ := hBound j
    have hJ : ContinuousOn (f j) I :=
      ((hφ₁ j).continuousOn_deriv_of_isOpen R.isOpen le_rfl).div
        (R.scaleDensity_continuousOn hc k) (fun y _ => (scalarScaleDensity_pos a b c hk y).ne')
    have hRow := integrable_boundedInterior_actual_row G RD hc hkD (f j) hJ C hC
      ⟨x.val i,x.property.2 i⟩ ht'
    rw [hpRow] at hRow
    have hm : Measurable (fun y => ENNReal.ofReal (p (x.val i) y)) :=
      (hqM.comp ((measurable_const (a := x.val i)).prodMk measurable_id)).ennreal_ofReal
    have hi := (integrable_withDensity_iff_integrable_smul' hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hRow
    apply hi.congr
    exact Eventually.of_forall fun y => by simp only [ENNReal.toReal_ofReal (hpNN i y),smul_eq_mul,f]
  have he (i j : Fin n) : ∫ y, p (x.val i) y * f j y = ρ j * f j (x.val i) := by
    have hRow := hScalar j ⟨x.val i,x.property.2 i⟩ t
    have hm : Measurable (fun y => ENNReal.ofReal (p (x.val i) y)) :=
      (hqM.comp ((measurable_const (a := x.val i)).prodMk measurable_id)).ennreal_ofReal
    rw [hpRow, integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hRow
    simpa only [ENNReal.toReal_ofReal (hpNN i _),smul_eq_mul] using hRow
  have hNN : 0 ≤ᵐ[orderedSpectralMeasure volume n] determinantKernel p x.val :=
    (lifetimeKMPositiveKernel_properties_of_regular p₀ G RD hc (fun N _ hN => hNull N hN)
      hpM (fun q y => (hpP q).2.1 q.1 y) (fun q => ((hpP q).1 q.1).2) (x,T)).1
  have hLaw : spectralKMKernel volume p x.val = Measure.map Subtype.val (Khat t x) := by
    rw [spectralKMKernel_apply volume hqM,actualFellerKMKernel_map G RD hNull hc hkD ht']
    unfold actualLifetimeRegularKMMeasure orderedSpectralMeasure
    rw [← volume_pi]
    have hD (y : Fin n → ℝ) : determinantKernel p x.val y =
        determinantKernel (actualLifetimeRegularDensity G RD hNull hc hkD t) x.val y := by
      apply congrArg Matrix.det
      ext i j
      simp only [p,realStartDensity,p₀,T,x.property.2 i,dite_true,Matrix.of_apply]
    simp_rw [hD]
  have hInt := integrable_spectralDeterminant_kernel volume hqM f x.val hi hNN
  have hEigen := integral_spectralDeterminant_kernel_eigen volume hqM f ρ x.val hi he hNN
  have hEmb := MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen n).measurableSet
  have hPos (y : interiorStrictChamber I n) : 0 < spectralDeterminant f y.val :=
    hECT.spectralScaleFlux_det_pos R hk hφ hd hFirst y.property.2 y.property.1
  have hInt' := hEmb.integrable_map_iff.mp (show Integrable (spectralDeterminant f)
    (Measure.map Subtype.val (Khat t x)) from hLaw ▸ hInt)
  change (∫⁻ y, ENNReal.ofReal ((spectralDeterminant f ∘ Subtype.val) y) ∂Khat t x) =
    ENNReal.ofReal (Real.exp (-(∑ j : Fin n, rate j.succ)*(t:ℝ))) *
      ENNReal.ofReal (spectralDeterminant f x.val)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt'
    (ae_of_all _ fun y => (hPos y).le)]
  change ENNReal.ofReal (∫ y, spectralDeterminant f y.val ∂Khat t x) = _
  rw [← hEmb.integral_map (spectralDeterminant f),← hLaw,hEigen]
  simp only [ρ,prod_exp_spectralEigenvalue]
  exact ENNReal.ofReal_mul (Real.exp_pos _).le

end ActualScalarKM

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c k : ℝ} {E : ScalarInteriorExhaustion I c}
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x - b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) (hk : 0 < k)

local notation "kd" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "Khat" => actualFellerKMKernel G R.dual hNull hc kd

/-- Proposition 3.39's actual `(n-1)`-particle dual KM eigenrelation, in
exactly the nonnegative integral form required by the Doob construction.
It uses the signed scalar eigenrelation before converting to the positive
chamber weight. -/
theorem actualDualSpectralWeight_eigen_of_tails {n : ℕ}
    (φ : Fin (n+1) → ℝ → ℝ) (rate : Fin (n+1) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ n (φ j) I)
    (hφ₂ : ∀ j : Fin n, ContDiffOn ℝ 2 (φ j.succ) I)
    (hφi : ∀ j : Fin n, Integrable (φ j.succ) (scalarSpeedMeasure a b I c k))
    (hEig : ∀ j : Fin n, EqOn (scalarDiffusionGenerator a b (φ j.succ))
      (fun y => -rate j.succ * φ j.succ y) I)
    (hTails : ∀ (j : Fin n) (y : ℝ), y ∈ I → scalarScaleFlux a b c k (φ j.succ) y =
      rate j.succ * ∫ z in Ioi y, φ j.succ z ∂scalarSpeedMeasure a b I c k ∧
      scalarScaleFlux a b c k (φ j.succ) y =
        -rate j.succ * ∫ z in Iic y, φ j.succ z ∂scalarSpeedMeasure a b I c k)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (t : ℝ≥0) (x : interiorStrictChamber I n) :
    (∫⁻ y, actualDualSpectralWeight a b c k φ y ∂Khat t x) =
      ENNReal.ofReal (Real.exp (-(∑ j : Fin n, rate j.succ)*(t:ℝ))) *
        actualDualSpectralWeight a b c k φ x := by
  exact actualDualSpectralWeight_eigen_of_scalar G R.dual R hNull hc hk kd φ rate hφ
    (fun j => (hφ₂ j).of_le (by norm_num))
    (fun j => ⟨‖rate j.succ‖ * ∫ z, ‖φ j.succ z‖ ∂scalarSpeedMeasure a b I c k,
      fun y hy => norm_scaleFlux_le_of_upperTail (hφi j) (hTails j y hy).1⟩)
    (fun j y s => G.dual_kernel_scaleFlux_eigenfunction_of_tails R hc hk (φ j.succ)
      (hφ₂ j) (hφi j) (rate j.succ) (hEig j) (hTails j) y s) hECT hd hFirst t x

end InterlacingDiffusions.Stochastic.ScalarStartLaw
