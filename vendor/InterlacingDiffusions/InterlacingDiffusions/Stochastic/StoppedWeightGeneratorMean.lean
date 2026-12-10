module

public import InterlacingDiffusions.Stochastic.UnitWeightedContactItoPrefix
public import InterlacingDiffusions.Stochastic.TerminalDensityStoppedValue

/-! The compact generator of a local smooth representative of the
original Doob density has mean zero through any bounded live stop. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

/-- Optional evaluation of the genuine martingale density and weighted
Itô for the constant test identify the mean of the local generator.
The true density may be unbounded away from the stopped prefix. -/
theorem unitWeight_stopped_generator_mean_zero
    {Ω I : Type*} [Fintype I] [DecidableEq I] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (B : I → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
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
    (W : ((Unit ⊕ I) → ℝ) → ℝ) (hW : ContDiff ℝ 2 W) (C : ℝ≥0)
    (hBound : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      ‖vectorPartial W (Sum.inr i) (timeSpaceState X t ω)‖ ≤ (C : ℝ))
    (hNoContact : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kL i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) ∧
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kU i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0))
    (D : ℝ≥0 → Ω → ℝ) (hD : Martingale D ℱ P) (hD0 : D 0 =ᵐ[P] 1)
    (hDT : 0 ≤ᵐ[P] D T)
    (hQ : IsProbabilityMeasure (P.withDensity (fun ω => ENNReal.ofReal (D T ω))))
    (hDr : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => D s ω) (Ici (ρ ω)) (ρ ω))
    (hRep : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, D t ω = W (timeSpaceState X t ω)) :
    let A (ω : Ω) := ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
      unitItoGenerator (β r.toNNReal ω) W (timeSpaceState X r.toNNReal ω)
    Integrable A P ∧ (∫ ω, A ω ∂P) = 0 := by
  letI := hQ
  let F : ((Unit ⊕ I) → ℝ) → ℝ := fun _ => 1
  have hF : ContDiff ℝ 2 F := contDiff_const
  have hp (i v) : vectorPartial F i v = 0 := by simp [F,vectorPartial]
  have hpp (i v) : vectorSecondPartial F i i v = 0 := by simp [F,vectorSecondPartial]
  have hgen (b v) : unitItoGenerator b F v = 0 := by simp [unitItoGenerator,hp,hpp]
  have hBound' : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      ‖vectorPartial (fun v => W v*F v) (Sum.inr i) (timeSpaceState X t ω)‖ ≤ (C : ℝ) := by
    simpa only [F,mul_one] using hBound
  obtain ⟨M,hMI,hM0,hE⟩ := unitBrownian_weighted_contact_ito_on_prefix
    B hB hBa hind hcross hjoint ρ hρ T hρT X β hXa hXc hBstop hβI
    kL kU hkL hkU hkL0 hkU0 hRa hXI F W hF hW C hBound' hNoContact
  have hP : (∫ ω, D (ρ ω) ω ∂P) = 1 := by
    have he := integral_terminalDensity_eq_weight_at_rightContinuous_stop
      D hD ρ hρ T hρT hDT hDr (fun _ => 1) stronglyMeasurable_const 1 (by simp)
    simpa using he.symm
  have hDI := integrable_of_integral_eq_one hP
  have hDMean : (∫ ω, D 0 ω ∂P) = 1 := by
    rw [integral_congr_ae hD0]
    simp
  let A (ω : Ω) := ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
    unitItoGenerator (β r.toNNReal ω) W (timeSpaceState X r.toNNReal ω)
  have hEq : A =ᵐ[P] fun ω => (D (ρ ω) ω - D 0 ω) - M ω := by
    filter_upwards [hE,hRep] with ω he hr
    simp only [F,mul_one,one_mul,mul_zero,zero_add,hgen,hp,Finset.sum_const_zero,add_zero] at he
    simp only [signedStieltjesIntegral,integral_zero,sub_self,Finset.sum_const_zero,add_zero] at he
    rw [hr _ le_rfl,hr 0 bot_le]
    change A ω = _
    linarith only [show W (timeSpaceState X (ρ ω) ω)-W (timeSpaceState X 0 ω) = M ω+A ω from he]
  have hI₀ := hD.integrable 0
  change Integrable A P ∧ (∫ ω, A ω ∂P) = 0
  refine ⟨((hDI.sub hI₀).sub hMI).congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq]
  change (∫ ω, (((fun q => D (ρ q) q) - D 0) - M) ω ∂P) = 0
  rw [integral_sub' (hDI.sub hI₀) hMI,integral_sub' hDI hI₀,hP,hDMean,hM0,sub_self,sub_zero]

end InterlacingDiffusions.Stochastic
