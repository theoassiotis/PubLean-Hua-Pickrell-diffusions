module

public import InterlacingDiffusions.Stochastic.FoldedBrownianClockChange
public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import LaguerreEvolution.Internal.ContinuousBoundedBrownianItoFormula
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Optional stopping for an even Brownian test is the reflected Brownian
Dynkin identity. Any bounded Brownian stopping time is allowed, including the
minimum of a clock inverse and the first artificial spatial exit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem even_iteratedDeriv_two {f : ℝ → ℝ} (heven : Function.Even f) :
    Function.Even (iteratedDeriv 2 f) := by
  have hF : (fun r => f (-r)) = f := funext heven
  intro r
  have he := iteratedDeriv_comp_neg 2 f r
  rw [hF] at he
  simpa only [neg_one_sq,one_smul] using he.symm

private theorem even_comp_abs {f : ℝ → ℝ} (hf : Function.Even f) (x : ℝ) : f |x| = f x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,hf]

theorem foldedBrownian_stopped_dynkin
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (x : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hEven : Function.Even f) (C₀ C₁ C₂ : ℝ≥0)
    (h₀ : ∀ z, ‖f z‖ ≤ (C₀ : ℝ)) (h₁ : ∀ z, ‖deriv f z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (C₂ : ℝ))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) :
    Integrable (fun ω => f |x + B (ρ ω) ω|) P ∧
      Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        (1 / 2 : ℝ) * iteratedDeriv 2 f |x + B r.toNNReal ω|) P ∧
      (∫ ω, f |x + B (ρ ω) ω| ∂P) - f |x| =
        ∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
          (1 / 2 : ℝ) * iteratedDeriv 2 f |x + B r.toNNReal ω|) ∂P := by
  let F (z : ℝ) := f (z + x)
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.add contDiff_const)
  have hF₁ : ∀ z, ‖deriv F z‖ ≤ (C₁ : ℝ) := by
    intro z
    simpa only [F,deriv_comp_add_const] using h₁ (z + x)
  have hF₂ : ∀ z, ‖iteratedDeriv 2 F z‖ ≤ (C₂ : ℝ) := by
    intro z
    simpa only [F,iteratedDeriv_comp_add_const] using h₂ (z + x)
  obtain ⟨M,_,hMm,hMc,_,_,hIto⟩ := brownian_ito_C2_bounded_continuous hB ℱ hBa hind F hF C₁ C₂ hF₁ hF₂
  obtain ⟨hMi,_,hMean⟩ := continuous_martingale_bounded_stopping_mean ℱ M hMm hMc ρ hρ T hρT
  have hM0 : M 0 =ᵐ[P] fun _ => 0 := by
    filter_upwards [hIto] with ω hω
    have he := hω 0
    simpa only [sub_self,NNReal.coe_zero,Ioc_self,Measure.restrict_empty,integral_zero_measure,mul_zero,add_zero] using he.symm
  have hMMean : (∫ ω, M (ρ ω) ω ∂P) = 0 := by
    rw [hMean,integral_congr_ae hM0,integral_zero]
  have hBM : Measurable (fun ω => B (ρ ω) ω) := by
    have hmeas := stronglyMeasurable_stoppedValue_of_le (hBa.isStronglyProgressive_of_continuous hBc)
      hρ (fun ω => WithTop.coe_le_coe.mpr (hρT ω))
    exact (hmeas.mono (ℱ.le T)).measurable
  have hMeas : Measurable (fun ω => f |x + B (ρ ω) ω|) :=
    hf.continuous.measurable.comp (continuous_abs.measurable.comp (measurable_const.add hBM))
  have hFi : Integrable (fun ω => f |x + B (ρ ω) ω|) P :=
    Integrable.of_bound hMeas.aestronglyMeasurable C₀ (ae_of_all _ fun _ => h₀ _)
  have hRep : (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
      (1 / 2 : ℝ) * iteratedDeriv 2 f |x + B r.toNNReal ω|) =ᵐ[P]
      (fun ω => f |x + B (ρ ω) ω| - f |x| - M (ρ ω) ω) := by
    filter_upwards [hIto,hB.eval_zero_ae_eq_zero] with ω hω hB0
    have he := hω (ρ ω)
    change B 0 ω = 0 at hB0
    rw [hB0] at he
    simp only [F,iteratedDeriv_comp_add_const,zero_add] at he
    rw [integral_const_mul]
    simp_rw [even_comp_abs hEven, even_comp_abs (even_iteratedDeriv_two hEven),add_comm x]
    linarith only [he]
  have hInt := ((hFi.sub (integrable_const (f |x|))).sub hMi).congr hRep.symm
  refine ⟨hFi,hInt,?_⟩
  have hSub1 := integral_sub (hFi.sub (integrable_const (f |x|))) hMi
  have hSub2 := integral_sub hFi (integrable_const (f |x|))
  simp only [Pi.sub_apply] at hSub1 hSub2
  rw [integral_congr_ae hRep,hSub1,hSub2,hMMean]
  simp

end InterlacingDiffusions.Stochastic
