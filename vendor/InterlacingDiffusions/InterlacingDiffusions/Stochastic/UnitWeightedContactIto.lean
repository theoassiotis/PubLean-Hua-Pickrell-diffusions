module

public import InterlacingDiffusions.Stochastic.UnitDiffusionProductRule
public import InterlacingDiffusions.Stochastic.UnitBrownianDriftIto

/-! The actual weighted contact-test Itô formula on a bounded unit-noise
prefix, retaining both original Stieltjes regulator measures. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem integral_unitItoGenerator_eq
    {Ω I : Type*} [Fintype I] [DecidableEq I]
    (X β : ℝ≥0 → Ω → I → ℝ) (F : ((Unit ⊕ I) → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (T : ℝ≥0) (ω : Ω)
    (hX : Continuous (fun t => X t ω))
    (hβ : ∀ i, IntegrableOn (fun r : ℝ => β r.toNNReal ω i) (Ioc 0 (T : ℝ)) volume) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), unitItoGenerator (β r.toNNReal ω) F
        (timeSpaceState X r.toNNReal ω)) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorPartial F (Sum.inl ()) (timeSpaceState X r.toNNReal ω)) +
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorPartial F (Sum.inr i) (timeSpaceState X r.toNNReal ω)*β r.toNNReal ω i) +
      (1/2 : ℝ)*∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial F (Sum.inr i) (Sum.inr i) (timeSpaceState X r.toNNReal ω) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))
  let v (r : ℝ) := timeSpaceState X r.toNNReal ω
  let f (i : Unit ⊕ I) (r : ℝ) := vectorPartial F i (v r)
  let g (i : I) (r : ℝ) := vectorSecondPartial F (Sum.inr i) (Sum.inr i) (v r)
  let d (i : I) (r : ℝ) := f (Sum.inr i) r*β r.toNNReal ω i
  have hv : Continuous v := (timeSpaceState_continuous X ω hX).comp continuous_real_toNNReal
  have hf (i : Unit ⊕ I) : Continuous (f i) := (vectorPartial_continuous F hF i).comp hv
  have hg (i : I) : Continuous (g i) :=
    (vectorSecondPartial_continuous F hF (Sum.inr i) (Sum.inr i)).comp hv
  have hfI : Integrable (f (Sum.inl ())) μ :=
    (hf _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hgI (i : I) : Integrable (g i) μ :=
    (hg i).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdI (i : I) : Integrable (d i) μ := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf (Sum.inr i)).continuousOn
      (s := Icc (0 : ℝ) (T : ℝ))
    have hB : ∀ᵐ r ∂μ, ‖f (Sum.inr i) r‖ ≤ C := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
      exact hC r (Ioc_subset_Icc_self hr)
    simpa only [d,Pi.mul_apply,mul_comm] using
      (hβ i).mul_bdd (hf (Sum.inr i)).aestronglyMeasurable hB
  have heq : (fun r => unitItoGenerator (β r.toNNReal ω) F (v r)) =
      (fun r => f (Sum.inl ()) r + (∑ i, d i r) + (1/2 : ℝ)*∑ i, g i r) := by
    funext r
    unfold unitItoGenerator
    simp only [f,g,d,Finset.sum_add_distrib,← Finset.mul_sum,mul_comm (β r.toNNReal ω _)]
    ring
  change (∫ r, unitItoGenerator (β r.toNNReal ω) F (v r) ∂μ) =
    (∫ r, f (Sum.inl ()) r ∂μ) + (∑ i, ∫ r, d i r ∂μ) + (1/2 : ℝ)*∑ i, ∫ r, g i r ∂μ
  rw [heq]
  let d' (r : ℝ) := ∑ i, d i r
  let g' (r : ℝ) := ∑ i, g i r
  have hd' : Integrable d' μ := integrable_finsetSum _ fun i _ => hdI i
  have hg' : Integrable g' μ := integrable_finsetSum _ fun i _ => hgI i
  change (∫ r, ((f (Sum.inl ()) + d') + fun u => (1/2 : ℝ)*g' u) r ∂μ) = _
  rw [integral_add' (hfI.add hd') (hg'.const_mul _),integral_add' hfI hd',integral_const_mul]
  dsimp only [d',g']
  rw [integral_finsetSum _ (fun i _ => hdI i),integral_finsetSum _ (fun i _ => hgI i)]

set_option maxHeartbeats 1500000 in
/-- The bounded stopped weighted contact test has a zero-mean Brownian
term. If the weight has zero normal derivative on the actual pushed
coordinates, only the weighted contact measures appear. -/
theorem unitBrownian_weighted_contact_ito_bounded_stopping
    {Ω I : Type*} [Fintype I] [DecidableEq I] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (B : I → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (X β : ℝ≥0 → Ω → I → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hβ : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => β r.toNNReal ω i) volume s t)
    (kL kU : I → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω)) (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0) (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t-kU i ω t))
    (hXI : ∀ i t, (fun ω => X t ω i-X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t)) =ᵐ[P]
      fun ω => B i t ω-B i 0 ω)
    (F W : ((Unit ⊕ I) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (hW : ContDiff ℝ 2 W)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (C : ℝ≥0)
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
  let G (v : (Unit ⊕ I) → ℝ) := W v*F v
  have hG : ContDiff ℝ 2 G := hW.mul hF
  obtain ⟨M,hMI,hMean,hI⟩ := unitBrownian_drift_ito_bounded_stopping B hB hBa hind hcross hjoint
    X β hXa hXc hβ kL kU hkL hkU hkL0 hkU0 hRa hXI G hG ρ hρ T hρT C hBound
  refine ⟨M,hMI,hMean,?_⟩
  filter_upwards [hI,hXc,ae_all_iff.mpr hβ,hNoContact] with ω hω hx hβω hN
  have hJ := integral_unitItoGenerator_eq X β G hG (ρ ω) ω hx (fun i => (hβω i 0 _).1)
  have hJ' : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), unitItoGenerator (β r.toNNReal ω) G
      (timeSpaceState X r.toNNReal ω)) =
      ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        W (timeSpaceState X r.toNNReal ω)*unitItoGenerator (β r.toNNReal ω) F
          (timeSpaceState X r.toNNReal ω) +
        F (timeSpaceState X r.toNNReal ω)*unitItoGenerator (β r.toNNReal ω) W
          (timeSpaceState X r.toNNReal ω) +
        ∑ i, vectorPartial W (Sum.inr i) (timeSpaceState X r.toNNReal ω)*
          vectorPartial F (Sum.inr i) (timeSpaceState X r.toNNReal ω) :=
    setIntegral_congr_fun measurableSet_Ioc fun r _ => unitItoGenerator_mul_eq _ hF hW _
  have hC (i : I) : signedStieltjesIntegral (kL i) (kU i)
        (fun t q => vectorPartial G (Sum.inr i) (timeSpaceState X t q)) (ρ ω) ω =
      signedStieltjesIntegral (kL i) (kU i) (fun t q => W (timeSpaceState X t q)*
        vectorPartial F (Sum.inr i) (timeSpaceState X t q)) (ρ ω) ω :=
    signedStieltjesIntegral_product_eq_weighted_contact X _ _ hF hW i _ ω (hN i).1 (hN i).2
  simp only [hC] at hω
  dsimp only
  rw [← hJ',hJ]
  change G (timeSpaceState X (ρ ω) ω) - G (timeSpaceState X 0 ω) = _
  rw [hω]
  ring

end InterlacingDiffusions.Stochastic
