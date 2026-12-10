module

public import InterlacingDiffusions.Stochastic.OneWallGlobalExistenceUpper
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension

/-! Reflection of an actual Brownian driver and its canonical Itô
integral, and the resulting reflected-prefix coordinate equation. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)

include hind in
omit [IsProbabilityMeasure P] in
/-- The filtration independence of actual increments survives driver negation. -/
theorem indep_brownianIncrement_neg (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => (-B) t ω-(-B) s ω) inferInstance) (ℱ s) P := by
  have hEq : (fun ω => (-B) t ω-(-B) s ω) = (fun x : ℝ => -x) ∘ (fun ω => B t ω-B s ω) := by
    funext ω
    simp only [Pi.neg_apply,Function.comp_apply,neg_sub_neg,neg_sub]
  rw [hEq,← MeasurableSpace.comap_comp]
  exact indep_of_indep_of_le_left (hind s t hst)
    (MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_neg : Measurable fun x : ℝ => -x)))

local notation "hn" => indep_brownianIncrement_neg ℱ hind
local notation "han" => (fun t => (hBa t).neg)

include hB hBa hind in
/-- Negating the driver negates the actual terminal Itô map on every
predictable class, by uniqueness from its elementary Brownian sums. -/
theorem itoTerminalIsometry_neg_driver (H : predictableL2Closure ℱ P) :
    itoTerminalIsometry hB.neg.toIsPreBrownianReal ℱ han hn H =
      -(itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) := by
  have hStep (q : PredictableInterval ℱ P) :
      predictableIntervalIntegralLp hB.neg.toIsPreBrownianReal ℱ hn q =
        -(predictableIntervalIntegralLp hB.toIsPreBrownianReal ℱ hind q) := by
    apply Lp.ext
    have ht₁ := (predictable_brownian_step_memLp_two hB.neg.toIsPreBrownianReal ℱ q.start q.stop
      q.coefficient q.measurable q.squareIntegrable (hn q.start q.stop q.ordered)).coeFn_toLp
    have ht₂ := (predictable_brownian_step_memLp_two hB.toIsPreBrownianReal ℱ q.start q.stop
      q.coefficient q.measurable q.squareIntegrable (hind q.start q.stop q.ordered)).coeFn_toLp
    filter_upwards [ht₁,ht₂,Lp.coeFn_neg (predictableIntervalIntegralLp hB.toIsPreBrownianReal ℱ hind q)]
      with ω h₁ h₂ hNeg
    change predictableIntervalIntegralLp hB.neg.toIsPreBrownianReal ℱ hn q ω = _ at h₁
    change predictableIntervalIntegralLp hB.toIsPreBrownianReal ℱ hind q ω = _ at h₂
    rw [h₁,hNeg]
    change _ = -(predictableIntervalIntegralLp hB.toIsPreBrownianReal ℱ hind q) ω
    rw [h₂]
    simp only [Pi.neg_apply]
    ring
  let J := -(itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind).toContinuousLinearMap
  have hFound : J = (itoTerminalIsometry hB.neg.toIsPreBrownianReal ℱ han hn).toContinuousLinearMap := by
    apply itoTerminalIsometry_unique_continuous hB.neg.toIsPreBrownianReal ℱ han hn J
    intro x
    change -(itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind (intervalInputInClosure ℱ P x)) = _
    simp only [itoTerminalIsometry_on_finite,intervalIntegralCombination,
      Finsupp.linearCombination_apply,hStep,smul_neg,Finsupp.sum,Finset.sum_neg_distrib]
  exact (congrArg (fun F : predictableL2Closure ℱ P →L[ℝ] (Ω →₂[P] ℝ) => F H) hFound).symm

include hB hBa hind in
/-- On one event at every time the actual continuous local Itô integral
changes sign with the actual Brownian driver. -/
theorem continuousLocalIto_neg_driver (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB.neg ℱ han hn K hKa hKc t ω =
        -continuousLocalIto hB ℱ hBa hind K hKa hKc t ω := by
  obtain ⟨_,_,I,hIf,hI⟩ := continuousLocalIto_spec hB ℱ hBa hind K hKa hKc
  obtain ⟨_,_,N,hNf,hN⟩ := continuousLocalIto_spec hB.neg ℱ han hn K hKa hKc
  let J (n : ℕ) (t : ℝ≥0) (ω : Ω) := -N n t ω
  have hJH (n : ℕ) (T : ℝ≥0) :
      ∃ H : predictableL2Closure ℱ P, (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T ∧
        J n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    obtain ⟨H,hH,hRep⟩ := (hNf n).2.2.2.2 T
    refine ⟨H,hH,?_⟩
    rw [itoTerminalIsometry_neg_driver hB ℱ hBa hind H] at hRep
    filter_upwards [hRep,Lp.coeFn_neg (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)]
      with ω hRepω hNeg
    change -N n T ω = _
    rw [hRepω,hNeg]
    exact neg_neg _
  have hJ : ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖K s ω‖ ≤ (n : ℝ)) →
      ∀ t ≤ T, -continuousLocalIto hB.neg ℱ han hn K hKa hKc t ω = J n t ω := by
    filter_upwards [hN] with ω hω T n hb t ht
    exact congrArg Neg.neg (hω T n hb t ht)
  have he := continuous_local_ito_unique hB.toIsPreBrownianReal ℱ hBa hind K hKc
    (continuousLocalIto hB ℱ hBa hind K hKa hKc)
    (fun t ω => -continuousLocalIto hB.neg ℱ han hn K hKa hKc t ω)
    I J (fun n => (hIf n).2.2.1) (fun n => (hNf n).2.2.1.mono fun _ h => h.neg)
    (fun n => (hIf n).2.2.2.2) hJH hI hJ
  filter_upwards [he] with ω hω t
  linarith only [hω t]

variable {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0,ℝ)} {cutoff : Ω → ℝ≥0}

/-- Actual reflected prefix equations reverse the original positions,
Brownian driver and drift, and swap the increasing contact pushes. -/
def ReflectedPrefixEquation.reflectSpace
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper cutoff) :
    ReflectedPrefixEquation P (-B) hB.neg ℱ han hn
      (fun z => σ (-z)) (fun z => -b (-z)) (fun ω => -upper ω) (fun ω => -lower ω) cutoff where
  path t ω := -S.path t ω
  noise := S.noise
  drift t ω := -S.drift t ω
  lowerPush := S.upperPush
  upperPush := S.lowerPush
  adapted t := (S.adapted t).neg
  continuous_path := S.continuous_path.mono fun _ h => h.neg
  continuous_lower := S.continuous_upper
  continuous_upper := S.continuous_lower
  lower_zero := S.upper_zero
  upper_zero := S.lower_zero
  regulator_adapted t := by
    change StronglyMeasurable[ℱ t] (fun ω => S.upperPush ω t - S.lowerPush ω t)
    rw [show (fun ω => S.upperPush ω t - S.lowerPush ω t) =
      -(fun ω => S.lowerPush ω t - S.upperPush ω t) from funext fun _ => neg_sub _ _ |>.symm]
    exact (S.regulator_adapted t).neg
  lower_bound := by
    filter_upwards [S.upper_bound] with ω h t ht
    exact neg_le_neg (h t ht)
  upper_bound := by
    filter_upwards [S.lower_bound] with ω h t ht
    exact neg_le_neg (h t ht)
  lower_contact := S.upper_contact.mono fun _ h => h.mono fun _ ht => congrArg Neg.neg ht
  upper_contact := S.lower_contact.mono fun _ h => h.mono fun _ ht => congrArg Neg.neg ht
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted t := (S.drift_adapted t).neg
  drift_continuous := S.drift_continuous.mono fun _ h => h.neg
  drift_integrable := S.drift_integrable.mono fun _ h s t => (h s t).neg
  noise_prefix := by
    filter_upwards [S.noise_prefix] with ω h t ht
    simpa only [neg_neg] using h t ht
  drift_prefix := by
    filter_upwards [S.drift_prefix] with ω h t ht
    simpa only [neg_neg] using congrArg Neg.neg (h t ht)
  integral_equation := by
    have h := continuousLocalIto_neg_driver hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous
    filter_upwards [S.integral_equation,h] with ω hOrig hRef T hT
    rw [integral_neg,hRef T]
    linarith only [hOrig T hT]

end InterlacingDiffusions.Stochastic
