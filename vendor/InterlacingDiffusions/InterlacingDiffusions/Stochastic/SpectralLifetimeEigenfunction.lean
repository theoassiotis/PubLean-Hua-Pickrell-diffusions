module

public import InterlacingDiffusions.Stochastic.SpectralStoppedEigenfunction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling

/-! From an actual compact stopped eigenfunction to the all-time
eigenrelation of the genuine lifetime-killed scalar law. Both compact
endpoint values vanish in the dead contribution. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (X : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

set_option maxHeartbeats 1600000 in
/-- A bounded C² interior eigenfunction with zero limits along both
compact endpoints is an eigenfunction of the actual killed scalar law
for all deterministic times. The proof gives the true stopped mean
by bounded convergence in the original filtration. -/
theorem killedLaw_eigen_of_bounded_eigenfunction
    (R : ScalarDiffusionRegularOn a b I)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f I) (rate : ℝ)
    (hEig : EqOn (scalarDiffusionGenerator a b f) (fun y => -rate * f y) I)
    (C : ℝ≥0) (hC : ∀ y ∈ I, ‖f y‖ ≤ C)
    (hL : Tendsto (fun n => f (E.lower n)) atTop (𝓝 0))
    (hU : Tendsto (fun n => f (E.upper n)) atTop (𝓝 0)) (t : ℝ≥0) :
    (∫ y, f y ∂X.killedLaw t) = Real.exp (-rate*(t:ℝ)) * f x := by
  let A : Set Ω := {sample | (t : WithTop ℝ≥0) < X.lifetime sample}
  let θ (n : ℕ) (sample : Ω) := min t (X.clock n sample)
  let Q (n : ℕ) (sample : Ω) :=
    Real.exp (rate*(θ n sample:ℝ)) * f ((X.prefix_data n).path (θ n sample) sample)
  let W (sample : Ω) := Real.exp (rate*(t:ℝ)) * f (X.path t sample)
  let V := A.indicator W
  let K := Real.exp (|rate| * (t:ℝ))
  have hStop (n : ℕ) : Integrable (Q n) P ∧ (∫ sample, Q n sample ∂P) = f x :=
    (X.prefix_data n).stopped_discounted_eigen_mean (X.noise_cap n) (X.noise_bound n)
      (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n)
      (fun y hy => (R.positive y (E.inside n hy)).le) R.isOpen (E.inside n) f hf rate hEig t
  have hk (n : ℕ) (sample : Ω) : Real.exp (rate*(θ n sample:ℝ)) ≤ K := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul (le_abs_self rate) (NNReal.coe_le_coe.mpr (min_le_left _ _))
      (θ n sample).coe_nonneg (abs_nonneg _)
  have hPoint (n : ℕ) (sample : Ω) : ‖Q n sample‖ ≤ K * ‖f ((X.prefix_data n).path (θ n sample) sample)‖ := by
    rw [show Q n sample = Real.exp (rate*(θ n sample:ℝ)) *
      f ((X.prefix_data n).path (θ n sample) sample) from rfl,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hk n sample) (norm_nonneg _)
  have hBd (n : ℕ) (sample : Ω) : ‖Q n sample‖ ≤ K*C := by
    refine (hPoint n sample).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact hC _ (E.inside n ((X.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
      (E.lower_initial n) (E.upper_initial n) sample (min_le_right _ _)))
  have hLim : ∀ᵐ sample ∂P, Tendsto (fun n => Q n sample) atTop (𝓝 (V sample)) := by
    filter_upwards [X.consistency_event,X.path_prefix,X.finite_lifetime_spatial_exit]
      with sample hConsistency hPath hExit
    by_cases hAlive : sample ∈ A
    · have h := (X.clock_lt_lifetime_coverage sample t).mp hAlive
      obtain ⟨N,hN⟩ := h
      rw [show V sample = W sample from indicator_of_mem hAlive _]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have htn := hN.le.trans (hConsistency N n hn).1
      have htθ : θ n sample = t := min_eq_left htn
      change W sample = Real.exp (rate*(θ n sample:ℝ)) * f ((X.prefix_data n).path (θ n sample) sample)
      rw [htθ,← hPath n t htn]
    · have hle : X.lifetime sample ≤ (t : WithTop ℝ≥0) := le_of_not_gt hAlive
      have hNotTop : X.lifetime sample ≠ ⊤ :=
        (hle.trans_lt (WithTop.coe_lt_top t)).ne
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hNotTop
      have hsT : s ≤ t := WithTop.coe_le_coe.mp (hs.le.trans hle)
      obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers s
      rw [show V sample = 0 from indicator_of_notMem hAlive _]
      have hMax : Tendsto (fun n => K * max (‖f (E.lower n)‖) (‖f (E.upper n)‖)) atTop
          (𝓝 (0 : ℝ)) := by
        have hm := (tendsto_norm.comp hL).max (tendsto_norm.comp hU)
        simpa only [Function.comp_def,norm_zero,max_self,mul_zero] using
          tendsto_const_nhds.mul hm (a := K)
      apply squeeze_zero_norm' _ hMax
      filter_upwards [eventually_ge_atTop N] with n hn
      have hns := (hN.trans_le (scalarInteriorHorizon_monotone hn))
      have hcs : X.clock n sample ≤ s := by
        apply WithTop.coe_le_coe.mp
        exact (le_iSup (fun j => (X.clock j sample : WithTop ℝ≥0)) n).trans_eq hs.symm
      have hθ : θ n sample = X.clock n sample := min_eq_right (hcs.trans hsT)
      apply (hPoint n sample).trans
      rw [hθ,← hPath n _ le_rfl]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rcases hExit s hs.symm n hns with hl | hu
      · rw [hl]; exact le_max_left _ _
      · rw [hu]; exact le_max_right _ _
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ => K*(C:ℝ))
    (fun n => (hStop n).1.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hBd n)) hLim
  have hMean : (∫ sample, V sample ∂P) = f x := by
    have h : Tendsto (fun n => ∫ sample, Q n sample ∂P) atTop (𝓝 (f x)) :=
      tendsto_const_nhds.congr (fun n => (hStop n).2.symm)
    exact tendsto_nhds_unique hDCT h
  have hAM : MeasurableSet A := by
    have hm := ℱ.le t _ (X.lifetime_isStoppingTime t)
    convert hm.compl using 1
    ext sample
    change (t : WithTop ℝ≥0) < X.lifetime sample ↔ ¬X.lifetime sample ≤ (t : WithTop ℝ≥0)
    exact not_le.symm
  have hXm : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  have hXPre : ∀ᵐ sample ∂P.restrict A, X.path t sample ∈ I := by
    filter_upwards [ae_restrict_of_ae X.path_mem_before_lifetime,ae_restrict_mem hAM] with
      sample hInterior hAlive using hInterior t hAlive
  have hXPost : ∀ᵐ y ∂Measure.map (X.path t) (P.restrict A), y ∈ I :=
    (ae_map_iff hXm.aemeasurable R.isOpen.measurableSet).mpr hXPre
  have hFM : AEStronglyMeasurable f (Measure.map (X.path t) (P.restrict A)) := by
    have h := hf.continuousOn.aestronglyMeasurable (μ := Measure.map (X.path t) (P.restrict A))
      R.isOpen.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hXPost] at h
  have hRel : (∫ sample, V sample ∂P) = Real.exp (rate*(t:ℝ)) * ∫ y, f y ∂X.killedLaw t := by
    change (∫ sample, A.indicator W sample ∂P) = Real.exp (rate*(t:ℝ)) *
      ∫ y, f y ∂Measure.map (X.path t) (P.restrict A)
    rw [integral_indicator hAM,integral_map hXm.aemeasurable hFM]
    exact integral_const_mul _ _
  have he : Real.exp (rate*(t:ℝ)) * (∫ y, f y ∂X.killedLaw t) = f x := hRel.symm.trans hMean
  calc
    _ = Real.exp (-(rate*(t:ℝ))) *
        (Real.exp (rate*(t:ℝ)) * ∫ y, f y ∂X.killedLaw t) := by
      rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    _ = Real.exp (-rate*(t:ℝ)) * f x := by rw [he,neg_mul]

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
