module

public import InterlacingDiffusions.Stochastic.TimeDependentItoFiniteVariationLocal
public import InterlacingDiffusions.Stochastic.StieltjesMeasurability

/-! The actual unit-Brownian Itô identity with finite-variation terms kept
and a zero-mean terminal martingale term. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ}
  (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
set_option maxHeartbeats 1300000 in
/-- A globally smooth bounded-gradient test of the actual unit-noise array
has a zero-mean martingale contribution at every finite horizon. The signed
contact integrals and the full second-order term remain in the identity. -/
theorem unitBrownian_ito_fixedTime
    (X : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i T, (fun ω => X T ω i - X 0 ω i - (kL i ω T - kU i ω T)) =ᵐ[P]
      continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun _ _ => (1 : ℝ))
        (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const) T)
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (C : ℕ) (hFbound : ∀ᵐ ω ∂P, ∀ t i,
      ‖vectorPartial F (Sum.inr i) (timeSpaceState X t ω)‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    ∃ M : Ω → ℝ, Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
      ∀ᵐ ω ∂P, F (timeSpaceState X T ω) - F (timeSpaceState X 0 ω) =
        M ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorPartial F (Sum.inl ()) (timeSpaceState X r.toNNReal ω)) +
        (∑ i, signedStieltjesIntegral (kL i) (kU i)
          (fun t ω => vectorPartial F (Sum.inr i) (timeSpaceState X t ω)) T ω) +
        (1/2 : ℝ) * ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial F (Sum.inr i) (Sum.inr i) (timeSpaceState X r.toNNReal ω) := by
  classical
  let a : ℝ≥0 → Ω → ι → ℝ := fun _ _ _ => 0
  let K : ℝ≥0 → Ω → ι → ℝ := fun _ _ _ => 1
  have ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t :=
    fun _ => Eventually.of_forall fun _ _ _ => intervalIntegrable_const
  have hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i) :=
    fun _ _ => stronglyMeasurable_const
  have hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i) :=
    fun _ => Eventually.of_forall fun _ => continuous_const
  have hXI' : ∀ i T, (fun ω => X T ω i - X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) - (kL i ω T - kU i ω T)) =ᵐ[P]
      continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i) T := by
    intro i t
    simpa only [a, integral_zero, sub_zero] using hXI i t
  obtain ⟨J, hJ, hformula⟩ := timeDependent_ito_C2_finiteVariation_continuous
    B hB ℱ hBa hind hcross hjoint X a K hXa hXc ha hKa hKc kL kU
    hkL hkU hkL0 hkU0 hRa hXI' F hF
  choose hJa hJc G hG hJG using hJ
  let M (ω : Ω) : ℝ := ∑ i, G i C T ω
  have hMean (i : ι) : (∫ ω, G i C T ω ∂P) = 0 := by
    have hm : Martingale (G i C) ℱ P := (hG i C).2.1
    obtain ⟨H, hH, hI⟩ := (hG i C).2.2.2.2 0
    have h0 : G i C 0 =ᵐ[P] fun _ => 0 :=
      hI.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) _ H hH)
    have he := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ T from zero_le)
      (s := univ) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_congr_ae h0, integral_zero] at he
    exact he.symm
  have hMI (i : ι) : Integrable (G i C T) P := (hG i C).2.1.integrable T
  refine ⟨M, integrable_finsetSum _ (fun i _ => hMI i), ?_, ?_⟩
  · rw [show (∫ ω, M ω ∂P) = ∑ i, ∫ ω, G i C T ω ∂P from
      integral_finsetSum _ (fun i _ => hMI i)]
    simp only [hMean, Finset.sum_const_zero]
  · filter_upwards [hformula, hFbound, ae_all_iff.mpr hJG] with ω hf hb hω
    have hM (i : ι) : J i T ω = G i C T ω := hω i T C
      (fun t _ => by simpa only [K, mul_one] using hb t i) T le_rfl
    simpa only [a, K, mul_zero, integral_zero, Finset.sum_const_zero, add_zero,
      one_pow, mul_one, hM, signedStieltjesIntegral, M] using hf T

end InterlacingDiffusions.Stochastic
