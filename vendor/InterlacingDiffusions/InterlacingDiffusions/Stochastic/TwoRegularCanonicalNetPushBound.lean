module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalCouplingLaw
public import MatrixBougerol.CanonicalItoTimeShift
public import LaguerreEvolution.Internal.FiniteIntervalItoProcess

/-! A finite uniform bound on the net push at deterministic times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift (continuousLocalIto_eq_bounded_terminal)

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon

/-- Uniform unit-window first moment for a bounded original local Itô
integral on a probability space. -/
theorem lintegral_abs_continuousLocalIto_le_of_le_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (K · ω)) (C : ℝ≥0)
    (hBound : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) {T : ℝ≥0} (hT : T ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal |continuousLocalIto hB ℱ hBa hind K hKa hKc T ω| ∂P) ≤ C := by
  let H := continuousAdaptedInput ℱ K hKa hKc C T hBound
  let I := itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
  have hEq : continuousLocalIto hB ℱ hBa hind K hKa hKc T =ᵐ[P] (I : Ω → ℝ) :=
    continuousLocalIto_eq_bounded_terminal hB ℱ hBa hind K hKa hKc C hBound T
  let f : ℝ × Ω → ℝ := (itoTimeWindow (Ω := Ω) 1).indicator (fun _ => (C : ℝ)^2)
  have hf : Integrable f (volume.prod P) :=
    (integrable_indicator_iff (itoTimeWindow_measurable 1)).2
      (integrableOn_const (itoTimeWindow_measure_ne_top 1))
  have hDomin : ∀ᵐ z ∂volume.prod P, (H.val z)^2 ≤ f z := by
    filter_upwards [continuousAdaptedInput_coeFn ℱ K hKa hKc C T hBound,
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hBound] with z hz hKb
    rw [hz]
    by_cases hzT : z ∈ itoTimeWindow T
    · have h₁ : z ∈ itoTimeWindow (1 : ℝ≥0) :=
        ⟨hzT.1,hzT.2.trans (by exact_mod_cast hT)⟩
      have hSq := pow_le_pow_left₀ (norm_nonneg (K z.1.toNNReal z.2)) (hKb z.1.toNNReal) 2
      simpa only [f,indicator_of_mem h₁,horizonIntegrand,indicator_of_mem hzT,
        Function.comp_apply,Real.norm_eq_abs,sq_abs] using hSq
    · have hf₀ : 0 ≤ f z := by
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
      simpa only [horizonIntegrand,indicator_of_notMem hzT,zero_pow (by decide : 2 ≠ 0)] using hf₀
  have hfI : ∫ z, f z ∂volume.prod P = (C : ℝ)^2 := by
    rw [integral_indicator (itoTimeWindow_measurable 1),integral_const,measureReal_def,
      Measure.restrict_apply_univ,itoTimeWindow,← prod_univ,Measure.prod_prod,measure_univ,mul_one,
      Real.volume_Ioc]
    norm_num
  have hNormSq : ‖H.val‖^2 ≤ (C : ℝ)^2 := by
    rw [realL2_norm_sq_integral,← hfI]
    exact integral_mono_ae (Lp.memLp H.val).integrable_sq hf hDomin
  have hNorm : ‖I‖ ≤ (C : ℝ) := by
    rw [show ‖I‖ = ‖H.val‖ from itoTerminalIsometry_norm hB.toIsPreBrownianReal ℱ hBa hind H]
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) C.coe_nonneg hNormSq
  have hi : Integrable (fun ω => |I ω|) P := by
    simpa only [Real.norm_eq_abs] using ((Lp.memLp I).integrable (by norm_num)).norm
  calc
    _ = ∫⁻ ω, ENNReal.ofReal |I ω| ∂P :=
      lintegral_congr_ae (hEq.mono fun _ h => by rw [h])
    _ ≤ C := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _),
        ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      have hb : (∫ ω, |I ω| ∂P) ≤ ‖I‖ := by
        simpa only [Real.norm_eq_abs] using realL2_integral_norm_le I
      exact hb.trans hNorm

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LT κ]
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)

/-- The signed original equation bounds the net push uniformly over
every probability law with the two-regular canonical coefficients. -/
theorem lintegral_twoRegularCanonical_netPush_le
    {a b : ℝ → ℝ} {l u : ℝ} (hlu : l ≤ u) (w : InterlacingWallIndices ι κ)
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalTwoRegularReflectedSDER ν a b l u w)
    (D C : ℝ≥0) (hD : ∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ))
    (hC : ∀ x ∈ Icc l u, ‖Real.sqrt (2*a x)‖ ≤ (C : ℝ))
    (i : ι) {T : ℝ≥0} (hT : T ≤ 1) :
    (∫⁻ p, ENNReal.ofReal |(p T).2.1 i-(p T).2.2.1 i| ∂ν)
      ≤ ENNReal.ofReal (u-l+(D : ℝ)+(C : ℝ)) := by
  let X (t : ℝ≥0) (p : Path) := (p t).1.1 i
  let B (t : ℝ≥0) (p : Path) := canonicalReflectedDriver i (p t)
  let K (t : ℝ≥0) (p : Path) := interiorCoefficient (Icc l u) (fun r => Real.sqrt (2*a r)) (X t p)
  obtain ⟨hB,hInd,hKa,hKc,hIn,hSDE,_,_⟩ := hSDER i
  have hBa : StronglyAdapted canonicalFiltration B :=
    canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i)
  let I := continuousLocalIto hB canonicalFiltration hBa hInd K hKa hKc T
  have hKb : ∀ᵐ p ∂ν, ∀ t, ‖K t p‖ ≤ (C : ℝ) := by
    filter_upwards [hIn] with p hp t
    rw [show K t p = Real.sqrt (2*a (X t p)) from (hp t).2]
    exact hC (X t p) (hp t).1
  have hI : (∫⁻ p, ENNReal.ofReal |I p| ∂ν) ≤ C :=
    lintegral_abs_continuousLocalIto_le_of_le_one hB _ hBa hInd K hKa hKc C hKb hT
  have hPoint : ∀ᵐ p : Path ∂ν, ENNReal.ofReal |(p T).2.1 i-(p T).2.2.1 i| ≤
      ENNReal.ofReal (u-l+(D : ℝ)) + ENNReal.ofReal |I p| := by
    filter_upwards [hIn,hSDE] with p hp he
    have hDiff : |X T p-X 0 p| ≤ u-l := by
      rw [abs_le]
      constructor <;> linarith [(hp 0).1.1,(hp 0).1.2,(hp T).1.1,(hp T).1.2]
    let A := ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal p)
    have hA : |A| ≤ (D : ℝ) := by
      have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Ioc (0 : ℝ) (T : ℝ)) (f := fun r => b (X r.toNNReal p))
        (C := (D : ℝ)) measure_Ioc_lt_top (fun t _ => hD _ (hp t.toNNReal).1)
      have hb' : |A| ≤ (D : ℝ)*(T : ℝ) := by
        simpa only [A,Real.norm_eq_abs,measureReal_def,Real.volume_Ioc,sub_zero,
          ENNReal.toReal_ofReal T.coe_nonneg] using hb
      have hT' : (T : ℝ) ≤ 1 := by exact_mod_cast hT
      exact hb'.trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hT' D.coe_nonneg)
    have hEq : (p T).2.1 i-(p T).2.2.1 i = X T p-X 0 p-A-I p := by
      have h := he T
      change X T p-X 0 p-A-((p T).2.1 i-(p T).2.2.1 i) = I p at h
      linarith
    have hle : |(p T).2.1 i-(p T).2.2.1 i| ≤ u-l+(D : ℝ)+|I p| := by
      rw [hEq]
      have hAbs (x y : ℝ) : |x-y| ≤ |x|+|y| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le x 0 y
      exact (hAbs _ _).trans (add_le_add ((hAbs _ _).trans (add_le_add hDiff hA)) le_rfl)
    rw [← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr ((hp 0).1.1.trans (hp 0).1.2))
      D.coe_nonneg) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (u-l+(D : ℝ)) + ENNReal.ofReal |I p| ∂ν := lintegral_mono_ae hPoint
    _ ≤ ENNReal.ofReal (u-l+(D : ℝ)) + C := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add le_rfl hI
    _ = _ := by
      rw [← ENNReal.ofReal_coe_nnreal (p := C),
        ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hlu) D.coe_nonneg) C.coe_nonneg]

end InterlacingDiffusions.Stochastic
