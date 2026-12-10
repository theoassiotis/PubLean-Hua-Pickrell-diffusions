module

public import InterlacingDiffusions.Stochastic.IntervalPushDriftExpectation

/-! Use the actual unit-noise equation up to chart exit by extending
the prefix with the remaining increments of the same Brownian drivers. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

/-- On a filtration containing all ambient null events at time zero,
the literal stopped evaluation retains strong adaptation when the
original process is continuous almost surely. -/
theorem stronglyAdapted_min_clock_of_ae_continuous
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (X : ℝ≥0 → Ω → E) (hX : StronglyAdapted ℱ X)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (fallback : E)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) :
    StronglyAdapted ℱ (fun t ω => X (min t (ρ ω)) ω) := by
  classical
  obtain ⟨N,hNSub,_,hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hCont)
  let Y (t : ℝ≥0) (ω : Ω) := if ω ∈ N then fallback else X t ω
  have hN (t : ℝ≥0) : MeasurableSet[ℱ t] N := ℱ.mono zero_le N (hNull _ hNzero)
  have hYa : StronglyAdapted ℱ Y := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.ite (hN t) measurable_const (hX t).measurable).stronglyMeasurable
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := by
    by_cases hω : ω ∈ N
    · simpa only [Y,ite_eq_left hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => fallback))
    · have h := not_not.mp (fun hnot => hω (hNSub hnot))
      simpa only [Y,ite_eq_right hω] using h
  have hZ : StronglyAdapted ℱ (fun t ω => Y (min t (ρ ω)) ω) := by
    have h := hYa.stoppedProcess hYc hρ
    have he : stoppedProcess Y (fun ω => (ρ ω : WithTop ℝ≥0)) =
        fun t ω => Y (min t (ρ ω)) ω := by
      funext t ω
      simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe]
    change StronglyAdapted ℱ (stoppedProcess Y (fun ω => (ρ ω : WithTop ℝ≥0))) at h
    rwa [he] at h
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  intro A hA
  let U := (fun ω => X (min t (ρ ω)) ω) ⁻¹' A
  let V := (fun ω => Y (min t (ρ ω)) ω) ⁻¹' A
  have hU : U = (V \ N) ∪ (U ∩ N) := by
    ext ω
    by_cases hω : ω ∈ N <;> simp [U,V,Y,hω]
  have hV : MeasurableSet V := (hZ t).measurable hA
  have hBad : MeasurableSet (U ∩ N) := ℱ.mono zero_le _ (hNull _ (measure_mono_null inter_subset_right hNzero))
  rw [show ((fun ω => X (min t (ρ ω)) ω) ⁻¹' A) = U from rfl,hU]
  exact (hV.diff (hN t)).union hBad

set_option maxHeartbeats 1700000 in
/-- The contact estimate needs the literal stochastic equation only
through the bounded chart cutoff. The supplied stopped evaluations
are on the original filtration, and every term in the conclusion
uses the original paths and regulators at the cutoff. -/
theorem integral_intervalPushes_of_unit_equation_on_prefix_with_drift
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ}
    (B : Fin 3 → ℝ≥0 → Ω → ℝ)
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
    (X β : ℝ≥0 → Ω → Fin 3 → ℝ)
    (hXa : StronglyAdapted ℱ (fun t ω => X (min t (ρ ω)) ω))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X (min t (ρ ω)) ω))
    (hBstop : ∀ i, StronglyAdapted ℱ (fun t ω => B i (min t (ρ ω)) ω))
    (hβI : ∀ i, ∀ᵐ ω ∂P,
      IntegrableOn (fun r : ℝ => β r.toNNReal ω i) (Ioc 0 (ρ ω : ℝ)) volume)
    (kL kU : Fin 3 → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (stoppedStieltjes (kL i ω) (ρ ω)))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (stoppedStieltjes (kU i ω) (ρ ω)))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ
      (fun t ω => kL i ω (min t (ρ ω))-kU i ω (min t (ρ ω))))
    (hXI : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, X t ω i-X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) - (kL i ω t-kU i ω t) =
        B i t ω-B i 0 ω)
    (hLive : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, X t ω 0 ≤ X t ω 1 ∧
      X t ω 1 ≤ X t ω 2 ∧ X t ω 0 < X t ω 2)
    (hS : ∀ᵐ ω ∂P, ∃ (z l r : C(ℝ≥0, ℝ)) (S : TwoWallSolution z l r),
      (∀ t, X (min t (ρ ω)) ω 0 = l t ∧ X (min t (ρ ω)) ω 1 = S.path t ∧
        X (min t (ρ ω)) ω 2 = r t) ∧
      stoppedStieltjes (kL 1 ω) (ρ ω) = S.lowerPush ∧
      stoppedStieltjes (kU 1 ω) (ρ ω) = S.upperPush)
    (hGap : Integrable (fun ω => intervalGap X (ρ ω) ω) P)
    (hWalls : Integrable (fun ω => intervalWallVariation kL kU (ρ ω) ω) P)
    (hReciprocal : Integrable (fun ω => intervalReciprocal X (ρ ω) ω) P)
    (hDrift : Integrable (fun ω => intervalDriftVariation β (ρ ω) ω) P) :
    Integrable (fun ω => kL 1 ω (ρ ω)+kU 1 ω (ρ ω)) P ∧
    (∫ ω, kL 1 ω (ρ ω)+kU 1 ω (ρ ω) ∂P) ≤
      (∫ ω, intervalGap X (ρ ω) ω ∂P)/4 + 2*(∫ ω, intervalWallVariation kL kU (ρ ω) ω ∂P) +
        9*(∫ ω, intervalReciprocal X (ρ ω) ω ∂P) + 2*(∫ ω, intervalDriftVariation β (ρ ω) ω ∂P) := by
  let Y (t : ℝ≥0) (ω : Ω) (i : Fin 3) := X (min t (ρ ω)) ω i+B i t ω-B i (min t (ρ ω)) ω
  let d (t : ℝ≥0) (ω : Ω) (i : Fin 3) := (Ioc 0 (ρ ω)).indicator (fun u => β u ω i) t
  let L (i : Fin 3) (ω : Ω) := stoppedStieltjes (kL i ω) (ρ ω)
  let U (i : Fin 3) (ω : Ω) := stoppedStieltjes (kU i ω) (ρ ω)
  have hY (ω : Ω) (t : ℝ≥0) (ht : t ≤ ρ ω) : Y t ω = X t ω := by
    funext i
    simp only [Y,min_eq_left ht,add_sub_cancel_right]
  have hD (ω : Ω) (r : ℝ) (i : Fin 3) :
      d r.toNNReal ω i = (Ioc (0 : ℝ) (ρ ω : ℝ)).indicator (fun u => β u.toNNReal ω i) r := by
    have he : r.toNNReal ∈ Ioc 0 (ρ ω) ↔ r ∈ Ioc (0 : ℝ) (ρ ω : ℝ) :=
      and_congr Real.toNNReal_pos (Real.toNNReal_le_iff_le_coe)
    simp only [d,indicator_apply,he]
  have hDA (i : Fin 3) : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => d r.toNNReal ω i) volume s t := by
    filter_upwards [hβI i] with ω hω s t
    have hI : Integrable (fun r : ℝ => d r.toNNReal ω i) volume := by
      simpa only [hD] using (integrable_indicator_iff measurableSet_Ioc).mpr hω
    exact ⟨hI.integrableOn,hI.integrableOn⟩
  have hMask (ω : Ω) (t : ℝ≥0) (i : Fin 3) :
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
  have hE (i : Fin 3) (t : ℝ≥0) :
      (fun ω => Y t ω i-Y 0 ω i - (∫ r in Ioc (0 : ℝ) (t : ℝ), d r.toNNReal ω i) -
        (L i ω t-U i ω t)) =ᵐ[P] fun ω => B i t ω-B i 0 ω := by
    filter_upwards [hXI] with ω hω
    have he := hω (min t (ρ ω)) (min_le_right _ _) i
    rw [hMask,hY ω 0 zero_le]
    change X (min t (ρ ω)) ω i+B i t ω-B i (min t (ρ ω)) ω-X 0 ω i -
      (∫ r in Ioc (0 : ℝ) ((min t (ρ ω) : ℝ≥0) : ℝ), β r.toNNReal ω i) -
      (kL i ω (min t (ρ ω))-kU i ω (min t (ρ ω))) = B i t ω-B i 0 ω
    linarith only [he]
  have hYlive : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, Y t ω 0 ≤ Y t ω 1 ∧
      Y t ω 1 ≤ Y t ω 2 ∧ Y t ω 0 < Y t ω 2 := by
    filter_upwards [hLive] with ω hω t ht
    rw [hY ω t ht]
    exact hω t ht
  have hSol : ∀ᵐ ω ∂P, ∃ (z l r : C(ℝ≥0, ℝ)) (S : TwoWallSolution z l r),
      (∀ t, Y (min t (ρ ω)) ω 0 = l t ∧ Y (min t (ρ ω)) ω 1 = S.path t ∧
        Y (min t (ρ ω)) ω 2 = r t) ∧
      stoppedStieltjes (L 1 ω) (ρ ω) = S.lowerPush ∧
      stoppedStieltjes (U 1 ω) (ρ ω) = S.upperPush := by
    filter_upwards [hS] with ω hω
    obtain ⟨z,l,r,S,hR,hL,hU⟩ := hω
    have hStopped (k : StieltjesFunction ℝ≥0) :
        stoppedStieltjes (stoppedStieltjes k (ρ ω)) (ρ ω) = stoppedStieltjes k (ρ ω) := by
      ext t
      simp only [stoppedStieltjes_apply,min_assoc,min_self]
    refine ⟨z,l,r,S,fun t => ?_,(hStopped _).trans hL,(hStopped _).trans hU⟩
    rw [hY ω _ (min_le_right _ _)]
    exact hR t
  have hGapEq (ω : Ω) : intervalGap Y (ρ ω) ω = intervalGap X (ρ ω) ω := by
    simp only [intervalGap,hY ω _ le_rfl]
  have hWallsEq (ω : Ω) :
      intervalWallVariation L U (ρ ω) ω = intervalWallVariation kL kU (ρ ω) ω := by
    simp only [L,U,intervalWallVariation,stoppedStieltjes_apply,min_self]
  have hReciprocalEq (ω : Ω) :
      intervalReciprocal Y (ρ ω) ω = intervalReciprocal X (ρ ω) ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hle : r.toNNReal ≤ ρ ω := (Real.toNNReal_le_iff_le_coe).mpr hr.2
    simp only [intervalGap,hY ω _ hle]
  have hDriftEq (ω : Ω) :
      intervalDriftVariation d (ρ ω) ω = intervalDriftVariation β (ρ ω) ω := by
    unfold intervalDriftVariation
    apply Finset.sum_congr rfl
    intro i _
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    change |d r.toNNReal ω i| = |β r.toNNReal ω i|
    rw [hD,indicator_of_mem hr]
  have hL0 (i : Fin 3) : ∀ᵐ ω ∂P, L i ω 0 = 0 := by simpa [L] using hkL0 i
  have hU0 (i : Fin 3) : ∀ᵐ ω ∂P, U i ω 0 = 0 := by simpa [U] using hkU0 i
  have hOut := integral_intervalPushes_on_bounded_prefix_le_with_drift B hB hBa hind hcross hjoint
    Y d hYa hYc hDA L U hkL hkU hL0 hU0 hRa hE ρ hρ T hρT hYlive hSol
    (hGap.congr (ae_of_all _ fun ω => (hGapEq ω).symm))
    (hWalls.congr (ae_of_all _ fun ω => (hWallsEq ω).symm))
    (hReciprocal.congr (ae_of_all _ fun ω => (hReciprocalEq ω).symm))
    (hDrift.congr (ae_of_all _ fun ω => (hDriftEq ω).symm))
  simpa only [L,U,stoppedStieltjes_apply,min_self,hGapEq,hWallsEq,hReciprocalEq,hDriftEq] using hOut

end InterlacingDiffusions.Stochastic
