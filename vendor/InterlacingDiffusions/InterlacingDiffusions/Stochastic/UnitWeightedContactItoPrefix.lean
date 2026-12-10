module

public import InterlacingDiffusions.Stochastic.UnitWeightedContactIto
public import InterlacingDiffusions.Reflection.StieltjesStopped

/-! Apply weighted contact Itô on the original finite chart prefix by
continuing that prefix with the same Brownian increments. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

set_option maxHeartbeats 1700000 in
/-- Weighted contact Itô through the actual chart cutoff. Every endpoint,
Lebesgue integral, and contact integral in the result uses the original
path and original regulator measures. -/
theorem unitBrownian_weighted_contact_ito_on_prefix
    {Ω I : Type*} [Fintype I] [DecidableEq I] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ}
    (B : I → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T)
    (X β : ℝ≥0 → Ω → I → ℝ)
    (hXa : StronglyAdapted ℱ (fun t ω => X (min t (ρ ω)) ω))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X (min t (ρ ω)) ω))
    (hBstop : ∀ i, StronglyAdapted ℱ (fun t ω => B i (min t (ρ ω)) ω))
    (hβI : ∀ i, ∀ᵐ ω ∂P,
      IntegrableOn (fun r : ℝ => β r.toNNReal ω i) (Ioc 0 (ρ ω : ℝ)) volume)
    (kL kU : I → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (stoppedStieltjes (kL i ω) (ρ ω)))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (stoppedStieltjes (kU i ω) (ρ ω)))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ
      (fun t ω => kL i ω (min t (ρ ω))-kU i ω (min t (ρ ω))))
    (hXI : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, X t ω i-X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t) =
        B i t ω-B i 0 ω)
    (F W : ((Unit ⊕ I) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (hW : ContDiff ℝ 2 W)
    (C : ℝ≥0)
    (hBound : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      ‖vectorPartial (fun v => W v*F v) (Sum.inr i) (timeSpaceState X t ω)‖ ≤ (C : ℝ))
    (hNoContact : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kL i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) ∧
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kU i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0)) :
    ∃ M : Ω → ℝ, Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
      ∀ᵐ ω ∂P, let v (t : ℝ≥0) := timeSpaceState X t ω
        W (v (ρ ω))*F (v (ρ ω))-W (v 0)*F (v 0) =
          M ω +
          (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
            W (v r.toNNReal)*unitItoGenerator (β r.toNNReal ω) F (v r.toNNReal) +
            F (v r.toNNReal)*unitItoGenerator (β r.toNNReal ω) W (v r.toNNReal) +
            ∑ i, vectorPartial W (Sum.inr i) (v r.toNNReal)*
              vectorPartial F (Sum.inr i) (v r.toNNReal)) +
          ∑ i, signedStieltjesIntegral (kL i) (kU i) (fun t q =>
            W (timeSpaceState X t q)*vectorPartial F (Sum.inr i) (timeSpaceState X t q)) (ρ ω) ω := by
  let Y (t : ℝ≥0) (ω : Ω) (i : I) := X (min t (ρ ω)) ω i+B i t ω-B i (min t (ρ ω)) ω
  let d (t : ℝ≥0) (ω : Ω) (i : I) := (Ioc 0 (ρ ω)).indicator (fun u => β u ω i) t
  let L (i : I) (ω : Ω) := stoppedStieltjes (kL i ω) (ρ ω)
  let U (i : I) (ω : Ω) := stoppedStieltjes (kU i ω) (ρ ω)
  have hY (ω : Ω) (t : ℝ≥0) (ht : t ≤ ρ ω) : Y t ω = X t ω := by
    funext i
    simp only [Y,min_eq_left ht,add_sub_cancel_right]
  have hD (ω : Ω) (r : ℝ) (i : I) :
      d r.toNNReal ω i = (Ioc (0 : ℝ) (ρ ω : ℝ)).indicator (fun u => β u.toNNReal ω i) r := by
    have he : r.toNNReal ∈ Ioc 0 (ρ ω) ↔ r ∈ Ioc (0 : ℝ) (ρ ω : ℝ) :=
      and_congr Real.toNNReal_pos (Real.toNNReal_le_iff_le_coe)
    simp only [d,indicator_apply,he]
  have hDA (i : I) : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => d r.toNNReal ω i) volume s t := by
    filter_upwards [hβI i] with ω hω s t
    have hI : Integrable (fun r : ℝ => d r.toNNReal ω i) volume := by
      simpa only [hD] using (integrable_indicator_iff measurableSet_Ioc).mpr hω
    exact ⟨hI.integrableOn,hI.integrableOn⟩
  have hMask (ω : Ω) (t : ℝ≥0) (i : I) :
      (∫ r in Ioc (0 : ℝ) (t : ℝ), d r.toNNReal ω i) =
        ∫ r in Ioc (0 : ℝ) (min t (ρ ω) : ℝ), β r.toNNReal ω i := by
    simp only [hD,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc,max_self,min_comm]
  have hYa : StronglyAdapted ℱ Y := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    exact Measurable.of_eval fun i =>
      ((((continuous_apply i).comp_stronglyMeasurable (hXa t)).add (hBa i t)).sub (hBstop i t)).measurable
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [hXc,ae_all_iff.mpr (fun i => (hB i).cont)] with ω hx hb
    exact continuous_pi fun i => (((continuous_apply i).comp hx).add (hb i)).sub
      ((hb i).comp (continuous_id.min continuous_const))
  have hE (i : I) (t : ℝ≥0) :
      (fun ω => Y t ω i-Y 0 ω i - (∫ r in Ioc (0 : ℝ) (t : ℝ), d r.toNNReal ω i) -
        (L i ω t-U i ω t)) =ᵐ[P] fun ω => B i t ω-B i 0 ω := by
    filter_upwards [hXI] with ω hω
    have he := hω (min t (ρ ω)) (min_le_right _ _) i
    rw [hMask,hY ω 0 zero_le]
    change X (min t (ρ ω)) ω i+B i t ω-B i (min t (ρ ω)) ω-X 0 ω i -
      (∫ r in Ioc (0 : ℝ) ((min t (ρ ω) : ℝ≥0) : ℝ), β r.toNNReal ω i) -
      (kL i ω (min t (ρ ω))-kU i ω (min t (ρ ω))) = B i t ω-B i 0 ω
    linarith only [he]
  have hL0 (i : I) : ∀ᵐ ω ∂P, L i ω 0 = 0 := by simpa [L] using hkL0 i
  have hU0 (i : I) : ∀ᵐ ω ∂P, U i ω 0 = 0 := by simpa [U] using hkU0 i
  have hState (ω : Ω) (t : ℝ≥0) (ht : t ≤ ρ ω) :
      timeSpaceState Y t ω = timeSpaceState X t ω := by
    simp only [timeSpaceState,hY ω t ht]
  have hBoundY : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      ‖vectorPartial (fun v => W v*F v) (Sum.inr i) (timeSpaceState Y t ω)‖ ≤ (C : ℝ) := by
    filter_upwards [hBound] with ω hω t ht i
    rw [hState ω t ht]
    exact hω t ht i
  have hμ (ω : Ω) (k : StieltjesFunction ℝ≥0) :
      (stoppedStieltjes k (ρ ω)).measure.restrict (Icc 0 (ρ ω)) =
        k.measure.restrict (Icc 0 (ρ ω)) := by
    rw [stoppedStieltjes_measure,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (show Icc 0 (ρ ω) ⊆ Iic (ρ ω) from fun _ ht => ht.2)]
  have hNoContactY : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState Y t ω))
        =ᵐ[(L i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) ∧
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState Y t ω))
        =ᵐ[(U i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) := by
    filter_upwards [hNoContact] with ω hω i
    simp only [L,U,hμ]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc,(hω i).1] with t ht he
      rwa [hState ω t ht.2]
    · filter_upwards [ae_restrict_mem measurableSet_Icc,(hω i).2] with t ht he
      rwa [hState ω t ht.2]
  obtain ⟨M,hMI,hMean,hI⟩ := unitBrownian_weighted_contact_ito_bounded_stopping
    B hB hBa hind hcross hjoint Y d hYa hYc hDA L U hkL hkU hL0 hU0 hRa hE F W hF hW
    ρ hρ T hρT C hBoundY hNoContactY
  refine ⟨M,hMI,hMean,?_⟩
  filter_upwards [hI] with ω hω
  let V := timeSpaceState X
  let V' := timeSpaceState Y
  have hGen : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
      W (V' r.toNNReal ω)*unitItoGenerator (d r.toNNReal ω) F (V' r.toNNReal ω) +
      F (V' r.toNNReal ω)*unitItoGenerator (d r.toNNReal ω) W (V' r.toNNReal ω) +
      ∑ i, vectorPartial W (Sum.inr i) (V' r.toNNReal ω)*
        vectorPartial F (Sum.inr i) (V' r.toNNReal ω)) =
      ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        W (V r.toNNReal ω)*unitItoGenerator (β r.toNNReal ω) F (V r.toNNReal ω) +
        F (V r.toNNReal ω)*unitItoGenerator (β r.toNNReal ω) W (V r.toNNReal ω) +
        ∑ i, vectorPartial W (Sum.inr i) (V r.toNNReal ω)*
          vectorPartial F (Sum.inr i) (V r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have he : d r.toNNReal ω = β r.toNNReal ω := by
      funext i
      rw [hD,indicator_of_mem hr]
    simp only [V,V',hState ω r.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hr.2),he]
  have hContact (i : I) : signedStieltjesIntegral (L i) (U i) (fun t p =>
        W (V' t p)*vectorPartial F (Sum.inr i) (V' t p)) (ρ ω) ω =
      signedStieltjesIntegral (kL i) (kU i) (fun t p =>
        W (V t p)*vectorPartial F (Sum.inr i) (V t p)) (ρ ω) ω := by
    simp only [signedStieltjesIntegral,L,U,hμ]
    apply congrArg₂ (· - ·) <;> apply setIntegral_congr_fun measurableSet_Icc <;>
      intro t ht <;> simp only [V,V',hState ω t ht.2]
  dsimp only at hω ⊢
  simpa only [V,V',hState ω _ le_rfl,hState ω 0 zero_le,hGen,hContact] using hω

end InterlacingDiffusions.Stochastic
