module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushPotential
public import InterlacingDiffusions.Stochastic.WeightedIntervalPushTest

/-! On a capped moving interval, the original pushes are controlled under
a terminal martingale density by the interval gap and the occupation of the
inverse gap and the drift after the lower-only change of measure. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

/-- The exact right-hand occupation test for the bounded stopped push estimate. -/
def unitIntervalPushCost {Ω I : Type*} (e : Fin 3 ↪ I)
    (X γ : ℝ≥0 → Ω → I → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  3 / (X t ω (e 2) - X t ω (e 0)) + ∑ j : Fin 3, |γ t ω (e j)|

theorem unitIntervalPushCost_stronglyProgressive {Ω I : Type*} [Fintype I]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (e : Fin 3 ↪ I)
    {X γ : ℝ≥0 → Ω → I → ℝ} (hX : IsStronglyProgressive ℱ X)
    (hγ : IsStronglyProgressive ℱ γ) :
    IsStronglyProgressive ℱ (unitIntervalPushCost e X γ) := by
  intro t
  let : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hx (j : Fin 3) : Measurable (fun p : Iic t × Ω => X p.1 p.2 (e j)) :=
    (continuous_apply (e j)).measurable.comp (hX t).measurable
  have hb (j : Fin 3) : Measurable (fun p : Iic t × Ω => γ p.1 p.2 (e j)) :=
    (continuous_apply (e j)).measurable.comp (hγ t).measurable
  apply Measurable.stronglyMeasurable
  exact (measurable_const.div ((hx 2).sub (hx 0))).add
    (Finset.measurable_sum _ fun j _ => continuous_abs.measurable.comp (hb j))

private theorem weightedInterval_cost_bound {Ω I : Type*} [Fintype I]
    (e : Fin 3 ↪ I) (X γ : ℝ≥0 → Ω → I → ℝ) (t : ℝ≥0) (ω : Ω)
    (δ : ℝ) (K : ℝ≥0) (hδ : 0 < δ) (hg : δ ≤ X t ω (e 2) - X t ω (e 0))
    (hγ : ‖γ t ω‖ ≤ (K : ℝ)) :
    ‖unitIntervalPushCost e X γ t ω‖ ≤ 3 / δ + 3 * (K : ℝ) := by
  rw [Real.norm_of_nonneg (show 0 ≤ unitIntervalPushCost e X γ t ω by
    unfold unitIntervalPushCost
    exact add_nonneg (div_nonneg (by norm_num) (hδ.le.trans hg))
      (Finset.sum_nonneg fun j _ => abs_nonneg _))]
  unfold unitIntervalPushCost
  apply add_le_add (div_le_div_of_nonneg_left (by norm_num) hδ hg)
  calc
    _ ≤ ∑ _j : Fin 3, (K : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (γ t ω) (e j)).trans hγ
    _ = _ := by simp

set_option maxHeartbeats 1800000 in
/-- The weighted stopped moving-interval estimate for the actual reflected
prefix. The two selected walls are unregulated on the prefix, while other
particles may have their own regulators. The test uses the full spacetime
weight, so an exponential eigenvalue factor is included in harmonicity.
All caps are localization hypotheses and do not appear in the bound. -/
theorem integral_unitIntervalPushes_le_under_terminalDensity
    {Ω I : Type*} [Fintype I] [DecidableEq I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (e : Fin 3 ↪ I)
    (B : I → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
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
    (X β : ℝ≥0 → Ω → I → ℝ) (hXp : IsStronglyProgressive ℱ X)
    (hβp : IsStronglyProgressive ℱ β)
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
    (hkLp : IsStronglyProgressive ℱ (fun t ω => kL (e 1) ω t))
    (hkUp : IsStronglyProgressive ℱ (fun t ω => kU (e 1) ω t))
    (hkLc : ∀ᵐ ω ∂P, Continuous (kL (e 1) ω))
    (hkUc : ∀ᵐ ω ∂P, Continuous (kU (e 1) ω))
    (hXI : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, X t ω i-X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t) =
        B i t ω-B i 0 ω)
    (hWalls : ∀ᵐ ω ∂P, ∀ j : Fin 3, j ≠ 1 →
      (kL (e j) ω).measure.restrict (Icc 0 (ρ ω)) = 0 ∧
      (kU (e j) ω).measure.restrict (Icc 0 (ρ ω)) = 0)
    (hContactL : ∀ᵐ ω ∂P, (fun t => X t ω (e 1)) =ᵐ[(kL (e 1) ω).measure.restrict (Icc 0 (ρ ω))]
      (fun t => X t ω (e 0)))
    (hContactU : ∀ᵐ ω ∂P, (fun t => X t ω (e 1)) =ᵐ[(kU (e 1) ω).measure.restrict (Icc 0 (ρ ω))]
      (fun t => X t ω (e 2)))
    (D : ℝ≥0 → Ω → ℝ) (hDM : Martingale D ℱ P) (hDp : IsStronglyProgressive ℱ D)
    (hDT : 0 ≤ᵐ[P] D T)
    (hDr : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => D s ω) (Ici (ρ ω)) (ρ ω))
    (W : ((Unit ⊕ I) → ℝ) → ℝ) (hW : ContDiff ℝ 2 W)
    (hMatch : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, W (timeSpaceState X t ω) = D t ω)
    (hPositive : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 < W (timeSpaceState X t ω))
    (hHarmonic : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, unitItoGenerator (β t ω) W (timeSpaceState X t ω) = 0)
    (hNoContact : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kL i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) ∧
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState X t ω))
        =ᵐ[(kU i ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0))
    (δ d : ℝ) (hδ : 0 < δ) (hδd : δ ≤ d)
    (hGap : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, X t ω (e 2) - X t ω (e 0) ∈ Icc δ d)
    (hOrder : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, X t ω (e 0) ≤ X t ω (e 1) ∧ X t ω (e 1) ≤ X t ω (e 2))
    (R K C : ℝ≥0) (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖X t ω‖ ≤ (R : ℝ))
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖unitDensityShiftedDrift W β X t ω‖ ≤ (K : ℝ))
    (hCL : ∀ᵐ ω ∂P, kL (e 1) ω (ρ ω) ≤ (C : ℝ))
    (hCU : ∀ᵐ ω ∂P, kU (e 1) ω (ρ ω) ≤ (C : ℝ)) :
    let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
    let γ := unitDensityShiftedDrift W β X
    Integrable (fun ω => kL (e 1) ω (ρ ω) + kU (e 1) ω (ρ ω)) Q ∧
    Integrable (fun ω => (X (ρ ω) ω (e 2) - X (ρ ω) ω (e 0)) / 4) Q ∧
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), unitIntervalPushCost e X γ r.toNNReal ω) Q ∧
    (∫ ω, (kL (e 1) ω (ρ ω) + kU (e 1) ω (ρ ω)) ∂Q) ≤
      (∫ ω, (X (ρ ω) ω (e 2) - X (ρ ω) ω (e 0)) / 4 ∂Q) +
        ∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), unitIntervalPushCost e X γ r.toNNReal ω) ∂Q := by
  let V := timeSpaceState X
  let γ := unitDensityShiftedDrift W β X
  let c := unitIntervalPushCost e X γ
  let E (v : (Unit ⊕ I) → ℝ) := (v (.inr (e 2)) - v (.inr (e 0))) / 4
  obtain ⟨F,hF,hFLoc⟩ := exists_selectedIntervalPotential_extension e hδ hδd
  have hE : Continuous E := by
    unfold E
    exact ((continuous_apply (Sum.inr (e 2))).sub
      (continuous_apply (Sum.inr (e 0)))).div_const 4
  have hSep : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, X t ω (e 0) < X t ω (e 2) :=
    hGap.mono fun ω hω t ht => sub_pos.mp (hδ.trans_le (hω t ht).1)
  have hLoc : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, F =ᶠ[𝓝 (V t ω)] selectedIntervalPotential e :=
    hGap.mono fun ω hω t ht => hFLoc _ (hω t ht)
  have hFE : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 ≤ F (V t ω) ∧ F (V t ω) ≤ E (V t ω) := by
    filter_upwards [hLoc,hSep,hOrder] with ω hLω hSω hOω t ht
    rw [(hLω t ht).eq_of_nhds]
    exact intervalPushPotential_bounds (hOω t ht).1 (hOω t ht).2 (hSω t ht)
  have hDerivL : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial F (Sum.inr i) (V t ω))
        =ᵐ[(kL i ω).measure.restrict (Icc 0 (ρ ω))]
          (fun _ => if i = e 1 then 1 else 0) := by
    filter_upwards [hLoc,hSep,hWalls,hContactL] with ω hLω hSω hWω hcontact i
    by_cases hi : i = e 1
    · subst i
      filter_upwards [ae_restrict_mem measurableSet_Icc,hcontact] with t ht hlt
      simpa using
        (selectedIntervalPotential_middle_contact e hF (hLω t ht.2) (hSω t ht.2)).1 hlt
    · by_cases hr : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hr
        have hj : j ≠ 1 := fun h => hi (congrArg e h)
        rw [(hWω j hj).1,ae_zero]
        exact eventually_bot
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simpa [hi] using
          selectedIntervalPotential_partial_outside e hF (hLω t ht.2) i hr
  have hDerivU : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial F (Sum.inr i) (V t ω))
        =ᵐ[(kU i ω).measure.restrict (Icc 0 (ρ ω))]
          (fun _ => if i = e 1 then -1 else 0) := by
    filter_upwards [hLoc,hSep,hWalls,hContactU] with ω hLω hSω hWω hcontact i
    by_cases hi : i = e 1
    · subst i
      filter_upwards [ae_restrict_mem measurableSet_Icc,hcontact] with t ht hut
      simpa using
        (selectedIntervalPotential_middle_contact e hF (hLω t ht.2) (hSω t ht.2)).2 hut
    · by_cases hr : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hr
        have hj : j ≠ 1 := fun h => hi (congrArg e h)
        rw [(hWω j hj).2,ae_zero]
        exact eventually_bot
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simpa [hi] using
          selectedIntervalPotential_partial_outside e hF (hLω t ht.2) i hr
  have hGen : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, -c t ω ≤ unitItoGenerator (γ t ω) F (V t ω) := by
    filter_upwards [hLoc,hSep,hOrder] with ω hLω hSω hOω t ht
    have h := selectedIntervalPotential_unitItoGenerator_lower e hF (hLω t ht)
      (γ t ω) (hOω t ht).1 (hOω t ht).2 (hSω t ht)
    rw [neg_div] at h
    change -(3 / (X t ω (e 2)-X t ω (e 0))) -
      (∑ j : Fin 3, |γ t ω (e j)|) ≤ unitItoGenerator (γ t ω) F (V t ω) at h
    change -(3 / (X t ω (e 2)-X t ω (e 0)) +
      (∑ j : Fin 3, |γ t ω (e j)|)) ≤ unitItoGenerator (γ t ω) F (V t ω)
    linarith only [h]
  have hcp : IsStronglyProgressive ℱ c := unitIntervalPushCost_stronglyProgressive e hXp
    (unitDensityShiftedDrift_stronglyProgressive hβp hXp hW)
  let Cc : ℝ≥0 := ⟨3 / δ + 3 * (K : ℝ), by positivity⟩
  have hCcost : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖c t ω‖ ≤ (Cc : ℝ) := by
    filter_upwards [hGap,hK] with ω hgω hkω t ht
    exact weightedInterval_cost_bound e X γ t ω δ K hδ (hgω t ht).1 (hkω t ht)
  exact integral_unitRegulatorPair_le_under_terminalDensity_of_test (e 1) B hB hBa hind hcross hjoint
    ρ hρ T hρT X β hXp hβp hXc hBstop hβI kL kU hkL hkU hkL0 hkU0 hRa hkLp hkUp hkLc hkUc hXI
    D hDM hDp hDT hDr W hW hMatch hPositive hHarmonic hNoContact F E hF hE hFE hDerivL hDerivU
    c hcp hGen Cc hCcost R K C hR hK hCL hCU

end InterlacingDiffusions.Stochastic
