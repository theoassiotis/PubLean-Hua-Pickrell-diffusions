module

public import InterlacingDiffusions.Analysis.ConfluentLogDerivativeIntegrability
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import InterlacingDiffusions.Stochastic.PositiveTimeChartMeasurability

/-! A physical lower log-derivative estimate from the inverse-gap
occupation of the same joint position path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open PositiveTimePathLaw

variable {I : Set ℝ} {a : ℝ → ℝ} {m n : ℕ}
local notation "Pair" => (Fin m → ℝ) × (Fin (n+1) → ℝ)

/-- Convert the inverse-gap occupation to an integrable determinant
drift on a smaller chart around the common start. -/
theorem confluentObservedLower_logDerivative_timeIntegral_integrable
    (ha : ContinuousOn a I) (hn : 2 ≤ n+1) {x₀ l u : ℝ}
    (hx : x₀ ∈ Ioo l u) (hSeg : Icc l u ⊆ I)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (P : Measure C(PositiveTime,Pair)) [SFinite P]
    (hGap : ∀ (T : ℝ), 0 < T → T < 1 → ∀ i j : Fin (n+1), i < j →
      let read : C(Pair,Fin (n+1) → ℝ) := ⟨Prod.snd,continuous_snd⟩
      let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) (n+1))
      let W (t : ℝ) (p : C(PositiveTime,Pair)) := (D t).indicator (fun q =>
        ((q (positiveTimeOfReal t)).2 j-(q (positiveTimeOfReal t)).2 i)⁻¹) p
      Integrable (fun q : ℝ × C(PositiveTime,Pair) => W q.1 q.2) ((volume.restrict (Ioc 0 T)).prod P)) :
    ∃ l u : ℝ, x₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧
      ∀ (T : ℝ), 0 < T → T < 1 → ∀ i : Fin (n+1),
        let read : C(Pair,Fin (n+1) → ℝ) := ⟨Prod.snd,continuous_snd⟩
        let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) (n+1))
        let W (t : ℝ) (p : C(PositiveTime,Pair)) := (D t).indicator (fun q =>
          let z := (q (positiveTimeOfReal t)).2
          Real.sqrt (2 * a (z i)) * (deriv (fun r => evaluationDeterminant g (Function.update z i r)) (z i) /
            evaluationDeterminant g z)) p
        Integrable (fun q : ℝ × C(PositiveTime,Pair) => W q.1 q.2) ((volume.restrict (Ioc 0 T)).prod P) ∧
          Integrable (fun p => ∫ t in Ioc 0 T, |W t p|) P := by
  obtain ⟨r,hr,hLog⟩ := integrable_indicator_evaluationDeterminant_logDerivative
    (Ω := ℝ × C(PositiveTime,Pair)) hn g hg hW
  let l' := max l (x₀-r/2)
  let u' := min u (x₀+r/2)
  have hl' : l' < x₀ := max_lt hx.1 (by linarith)
  have hu' : x₀ < u' := lt_min hx.2 (by linarith)
  have hIcc : Icc l' u' ⊆ Icc l u := fun _ h =>
    ⟨(le_max_left _ _).trans h.1,h.2.trans (min_le_left _ _)⟩
  have hBall : Icc l' u' ⊆ Metric.ball x₀ r := by
    intro x hp
    apply Metric.mem_ball.mpr
    rw [Real.dist_eq,abs_lt]
    have hL : x₀-r/2 ≤ x := (le_max_right _ _).trans hp.1
    have hU : x ≤ x₀+r/2 := hp.2.trans (min_le_right _ _)
    constructor <;> linarith
  refine ⟨l',u',⟨hl',hu'⟩,hIcc.trans hSeg,?_⟩
  intro T hT hT₁ i
  let Ω := ℝ × C(PositiveTime,Pair)
  let μ := (volume.restrict (Ioc 0 T)).prod P
  let read : C(Pair,Fin (n+1) → ℝ) := ⟨Prod.snd,continuous_snd⟩
  let V := interiorStrictChamber (Ioo l' u') (n+1)
  let V' := interiorStrictChamber (Ioo l u) (n+1)
  let A : Set Ω := {q | q.2 ∈ puncturedChartSurvivalReal read V q.1}
  let A' : Set Ω := {q | q.2 ∈ puncturedChartSurvivalReal read V' q.1}
  let Z (q : Ω) := (q.2 (positiveTimeOfReal q.1)).2
  have hA : MeasurableSet A := measurableSet_puncturedChartSurvivalReal read
    (isOpen_interiorStrictChamber isOpen_Ioo (n+1))
  have hAA : A ⊆ A' := by
    intro q hq
    exact ⟨hq.1,fun t ht => ⟨(hq.2 t ht).1,fun j =>
      ⟨(le_max_left _ _).trans_lt ((hq.2 t ht).2 j).1,
       ((hq.2 t ht).2 j).2.trans_le (min_le_left _ _)⟩⟩⟩
  have hZ : Measurable Z := measurable_snd.comp (measurable_positiveTime_eval.comp
    ((measurable_positiveTimeOfReal.comp measurable_fst).prodMk measurable_snd))
  have hChart (q : Ω) (hq : q ∈ A) : StrictMono (Z q) ∧ ∀ j, Z q j ∈ Ioo l' u' :=
    hq.2 _ le_rfl
  let clamp (z : ℝ) := max l' (min z u')
  have hCcont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hClamp (z : ℝ) : clamp z ∈ Icc l' u' :=
    ⟨le_max_left _ _,max_le (hl'.le.trans hu'.le) (min_le_right _ _)⟩
  let vol (z : ℝ) := Real.sqrt (2*a (clamp z))
  have hVol : Continuous vol := Real.continuous_sqrt.comp
    (continuous_const.mul (ha.comp_continuous hCcont fun z => hSeg (hIcc (hClamp z))))
  let c₀ (q : Ω) := vol (Z q i)
  have hc₀ : Measurable c₀ := hVol.measurable.comp ((measurable_pi_apply i).comp hZ)
  obtain ⟨M₀,hM₀⟩ := (isCompact_Icc.image hVol).isBounded.exists_norm_le
  have hM₀' : ∃ M ≥ 0, ∀ q ∈ A, |c₀ q| ≤ M := by
    refine ⟨max M₀ 0, le_max_right _ _,?_⟩
    intro q hq
    rw [← Real.norm_eq_abs]
    exact (hM₀ (vol (Z q i)) ⟨Z q i,Ioo_subset_Icc_self ((hChart q hq).2 i),rfl⟩).trans (le_max_left _ _)
  let F (q : Ω) := deriv (fun z => evaluationDeterminant g (Function.update (Z q) i z)) (Z q i) /
    evaluationDeterminant g (Z q)
  have hEq : A.indicator (fun q => c₀ q * F q) = fun q =>
      (puncturedChartSurvivalReal read V q.1).indicator (fun p =>
        Real.sqrt (2*a ((p (positiveTimeOfReal q.1)).2 i)) *
        (deriv (fun z => evaluationDeterminant g (Function.update ((p (positiveTimeOfReal q.1)).2) i z))
          ((p (positiveTimeOfReal q.1)).2 i) / evaluationDeterminant g ((p (positiveTimeOfReal q.1)).2))) q.2 := by
    funext q
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq, indicator_of_mem (show q.2 ∈ puncturedChartSurvivalReal read V q.1 from hq)]
      have hZC := (hChart q hq).2 i
      have hEqC : clamp (Z q i) = Z q i := by
        dsimp only [clamp]
        rw [min_eq_left hZC.2.le,max_eq_right hZC.1.le]
      simp only [c₀,vol,hEqC,F,Z]
    · rw [indicator_of_notMem hq,
        indicator_of_notMem (show q.2 ∉ puncturedChartSurvivalReal read V q.1 from hq)]
  have hInverse (i j : Fin (n+1)) (hij : i < j) :
      Integrable (A'.indicator (fun q => (Z q j-Z q i)⁻¹)) μ := by
    convert hGap T hT hT₁ i j hij using 1
    funext q
    change A'.indicator (fun p => (Z p j-Z p i)⁻¹) q =
      (puncturedChartSurvivalReal read V' q.1).indicator (fun p =>
        ((p (positiveTimeOfReal q.1)).2 j-(p (positiveTimeOfReal q.1)).2 i)⁻¹) q.2
    by_cases hq : q ∈ A'
    · rw [indicator_of_mem hq,indicator_of_mem (show q.2 ∈ puncturedChartSurvivalReal read V' q.1 from hq)]
    · rw [indicator_of_notMem hq,indicator_of_notMem (show q.2 ∉ puncturedChartSurvivalReal read V' q.1 from hq)]
  have hFin := hLog μ (hl'.le.trans hu'.le) hBall Z hZ A A' hA hAA hChart hInverse i c₀ hc₀ hM₀'
  change Integrable (A.indicator (fun q => c₀ q * F q)) μ at hFin
  rw [hEq] at hFin
  exact ⟨hFin,by simpa only [Real.norm_eq_abs] using hFin.norm.integral_prod_right⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
