module

public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import InterlacingDiffusions.Stochastic.PositiveClosedExit
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzPicard
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Identification of a continuous generator at a deterministic
start from its stopped occupation means on the original filtration. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem initialGenerator_nonpos_of_stopped_mean_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (T : ℝ≥0) (hT : 0 < T)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρpos : 0 < P {ω | 0 < ρ ω})
    (G : ℝ≥0 → Ω → ℝ) (hGa : StronglyAdapted ℱ G)
    (hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω))
    (d : ℝ) (h0 : ∀ᵐ ω ∂P, G 0 ω = d)
    (hMean : ∀ (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) →
      (∀ ω, σ ω ≤ T) → (∀ ω, σ ω ≤ ρ ω) →
      Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (σ ω : ℝ), G t.toNNReal ω) P ∧
      (∫ ω, ∫ t in Ioc (0 : ℝ) (σ ω : ℝ), G t.toNNReal ω ∂volume ∂P) = 0) :
    d ≤ 0 := by
  by_contra! hd
  let q (t : ℝ≥0) (ω : Ω) := G t ω - d/2
  have hqa : StronglyAdapted ℱ q := fun t => (hGa t).sub stronglyMeasurable_const
  have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) :=
    hGc.mono fun _ hc => hc.sub continuous_const
  obtain ⟨A,hAa,_,hA⟩ := exists_continuous_adapted_initial_repair ℱ
    (fun N _ hN => hNull N hN) (q 0) (hqa 0) q hqa hqc EventuallyEq.rfl
  let Q (t : ℝ≥0) (ω : Ω) := A ω t
  let σ (ω : Ω) := min (boundedClosedExitTime Q T ω) (ρ ω)
  have hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) := by
    have hExit := boundedClosedExitTime_isStoppingTime_of_continuous ℱ Q hAa (fun ω => (A ω).continuous) T
    simpa only [σ,WithTop.coe_min] using hExit.min hρ
  have hσT (ω : Ω) : σ ω ≤ T :=
    (min_le_left _ _).trans (boundedClosedExitTime_le Q T ω)
  obtain ⟨hI,hZero⟩ := hMean σ hσ hσT (fun _ => min_le_right _ _)
  let F (ω : Ω) := ∫ t in Ioc (0 : ℝ) (σ ω : ℝ), G t.toNNReal ω
  have hBoundAE : ∀ᵐ ω ∂P, d/2 * (σ ω : ℝ) ≤ F ω ∧ (0 < ρ ω → 0 < σ ω) := by
    filter_upwards [h0,hGc,hA] with ω h0' hGc' hA'
    have hInit : 0 < Q 0 ω := by
      change 0 < A ω 0
      rw [hA' 0]
      dsimp only [q]
      linarith
    have hLo (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (σ ω : ℝ)) : d/2 ≤ G t.toNNReal ω := by
      have ht' : t.toNNReal ≤ boundedClosedExitTime Q T ω :=
        (Real.toNNReal_le_iff_le_coe.mpr ht.2).trans (min_le_left _ _)
      have hq := closedExit_sensor_nonneg_through Q T ω (A ω).continuous hInit.le t.toNNReal ht'
      change 0 ≤ A ω t.toNNReal at hq
      rw [hA' t.toNNReal] at hq
      exact sub_nonneg.mp hq
    have hComp : Continuous (fun t : ℝ => G t.toNNReal ω) := hGc'.comp continuous_real_toNNReal
    have hBound : d/2 * (σ ω : ℝ) ≤ F ω := by
      calc
        _ = ∫ _ in Ioc (0 : ℝ) (σ ω : ℝ), d/2 := by
          simp [mul_comm]
        _ ≤ _ := setIntegral_mono_on (integrableOn_const (measure_Ioc_lt_top : volume (Ioc (0 : ℝ) (σ ω : ℝ)) < ⊤).ne)
          (hComp.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hLo
    exact ⟨hBound, fun hρ' =>
      lt_min (boundedClosedExitTime_pos_of_positive_initial Q T ω (A ω).continuous hInit hT) hρ'⟩
  have hNonneg : ∀ᵐ ω ∂P, 0 ≤ F ω :=
    hBoundAE.mono fun ω hw => (mul_nonneg (half_pos hd).le (σ ω).coe_nonneg).trans hw.1
  have hSupport : {ω | 0 < ρ ω} ≤ᵐ[P] Function.support F := by
    filter_upwards [hBoundAE] with ω hw hω
    exact ((mul_pos (half_pos hd) (by exact_mod_cast hw.2 hω)).trans_le hw.1).ne'
  have hMeanPos := (integral_pos_iff_support_of_nonneg_ae hNonneg hI).2
    (hρpos.trans_le (measure_mono_ae hSupport))
  exact hMeanPos.ne' hZero

/-- A local continuous generator must vanish at a deterministic strict
start if its stopped occupation has mean zero at every bounded stopping
time through a common prefix that has positive duration with positive
probability. -/
theorem initialGenerator_eq_zero_of_stopped_mean_zero_of_pos_measure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (T : ℝ≥0) (hT : 0 < T)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρpos : 0 < P {ω | 0 < ρ ω})
    (G : ℝ≥0 → Ω → ℝ) (hGa : StronglyAdapted ℱ G)
    (hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω))
    (d : ℝ) (h0 : ∀ᵐ ω ∂P, G 0 ω = d)
    (hMean : ∀ (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) →
      (∀ ω, σ ω ≤ T) → (∀ ω, σ ω ≤ ρ ω) →
      Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (σ ω : ℝ), G t.toNNReal ω) P ∧
      (∫ ω, ∫ t in Ioc (0 : ℝ) (σ ω : ℝ), G t.toNNReal ω ∂volume ∂P) = 0) :
    d = 0 := by
  apply le_antisymm (initialGenerator_nonpos_of_stopped_mean_zero hNull T hT ρ hρ hρpos G hGa hGc d h0 hMean)
  rw [← neg_nonpos]
  refine initialGenerator_nonpos_of_stopped_mean_zero hNull T hT ρ hρ hρpos
    (fun t ω => -G t ω) (fun t => (hGa t).neg) (hGc.mono fun _ hc => hc.neg)
    (-d) (h0.mono fun _ he => congrArg Neg.neg he) ?_
  intro σ hσ hσT hσρ
  obtain ⟨hI,hZero⟩ := hMean σ hσ hσT hσρ
  simp only [integral_neg, hZero, neg_zero]
  exact ⟨hI.neg,trivial⟩

/-- A common prefix with almost surely positive duration determines the initial generator. -/
theorem initialGenerator_eq_zero_of_stopped_mean_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (T : ℝ≥0) (hT : 0 < T)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω)
    (G : ℝ≥0 → Ω → ℝ) (hGa : StronglyAdapted ℱ G)
    (hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω))
    (d : ℝ) (h0 : ∀ᵐ ω ∂P, G 0 ω = d)
    (hMean : ∀ (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) →
      (∀ ω, σ ω ≤ T) → (∀ ω, σ ω ≤ ρ ω) →
      Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (σ ω : ℝ), G t.toNNReal ω) P ∧
      (∫ ω, ∫ t in Ioc (0 : ℝ) (σ ω : ℝ), G t.toNNReal ω ∂volume ∂P) = 0) :
    d = 0 := by
  apply initialGenerator_eq_zero_of_stopped_mean_zero_of_pos_measure hNull T hT ρ hρ _ G hGa hGc d h0 hMean
  rw [(measure_congr (ae_eq_univ.mpr hρpos)).trans measure_univ]
  exact zero_lt_one

end InterlacingDiffusions.Stochastic
