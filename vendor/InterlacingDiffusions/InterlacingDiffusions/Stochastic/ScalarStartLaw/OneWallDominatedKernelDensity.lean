module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelChartDomination
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RieszKernelIdentity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityBoundaryTime

/-! Riesz evaluations controlled by the remaining mass of a dominated
subprobability row. In particular they vanish at an absorbing start
where the surviving mass tends to zero. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory InnerProductSpace Topology
open InterlacingDiffusions.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A density bounded by `M` has squared speed-L² norm at most `M`
times the mass of its measure. The Riesz vector evaluates the original
row on every L² input. -/
theorem exists_rieszEvaluation_of_le_smul {E : Type*} [MeasurableSpace E]
    (ν μ : Measure E) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (M : ℝ≥0) (hDom : μ ≤ (M : ℝ≥0∞) • ν) :
    ∃ q : Lp ℂ 2 ν, (∀ f : Lp ℂ 2 ν, inner ℂ q f = ∫ z, f z ∂μ) ∧
      ‖q‖^2 ≤ (M : ℝ) * μ.real univ := by
  have hAC : μ ≪ ν := hDom.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  let r (z : E) : ℝ := (μ.rnDeriv ν z).toReal
  have hr : Measurable r := (μ.measurable_rnDeriv ν).ennreal_toReal
  have hBound : μ.rnDeriv ν ≤ᵐ[ν] (fun _ => (M : ℝ≥0∞)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν)
    intro A hA _
    simpa only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.smul_apply, smul_eq_mul] using (μ.setLIntegral_rnDeriv_le (ν := ν) A).trans (hDom A)
  have hRBound : ∀ᵐ z ∂ν, r z ≤ (M : ℝ) := by
    filter_upwards [hBound] with z hz
    exact ENNReal.toReal_le_of_le_ofReal M.coe_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hz)
  have hRNonneg (z : E) : 0 ≤ r z := ENNReal.toReal_nonneg
  let p (z : E) : ℂ := r z
  have hp : AEStronglyMeasurable p ν := (Complex.continuous_ofReal.measurable.comp hr).aestronglyMeasurable
  have hLp : MemLp p 2 ν := MemLp.of_bound hp M
    (hRBound.mono fun z hz => by simpa only [p,Complex.norm_real,Real.norm_of_nonneg (hRNonneg z)] using hz)
  let q := hLp.toLp p
  have hq : (fun z => q z) =ᵐ[ν] p := hLp.coeFn_toLp
  have hprod (f : Lp ℂ 2 ν) :
      (fun z => inner ℂ (q z) (f z)) =ᵐ[ν] fun z => r z • f z := by
    filter_upwards [hq] with z hz
    rw [hz]
    simp [p,RCLike.inner_apply,Complex.real_smul,mul_comm]
  refine ⟨q,fun f => ?_,?_⟩
  · rw [L2.inner_def,integral_congr_ae (hprod f)]
    exact integral_rnDeriv_smul hAC
  have hSquare : (fun z => inner ℂ (q z) (q z)) =ᵐ[ν] fun z => ((r z)^2 : ℝ) := by
    filter_upwards [hq,hprod q] with z hz he
    rw [he,hz]
    simp [p,Complex.real_smul,pow_two]
  have hSqI : Integrable (fun z => (r z)^2) ν := by
    have he := (L2.integrable_inner q q).congr hSquare
    simpa only [Function.comp_apply,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.integrable_comp he
  have hRI : Integrable r ν := μ.integrable_toReal_rnDeriv
  calc
    ‖q‖^2 = ∫ z, (r z)^2 ∂ν := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) q,L2.inner_def,
        integral_congr_ae hSquare,integral_complex_ofReal]
      rfl
    _ ≤ ∫ z, (M : ℝ) * r z ∂ν :=
      integral_mono_ae hSqI (hRI.const_mul _) (hRBound.mono fun z hz => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hz (hRNonneg z))
    _ = _ := by
      have hMass := Measure.setIntegral_toReal_rnDeriv hAC (Set.univ : Set E)
      rw [Measure.restrict_univ] at hMass
      rw [integral_const_mul]
      exact congrArg ((M : ℝ) * ·) hMass


end InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
  [IsFiniteMeasure (scalarSpeedMeasure a b I c k)]
  (C : ℝ≥0 → ℝ≥0)
  (hDom : ∀ (t : ℝ≥0), 0 < t → ∀ x : ℝ,
    F.realTimeKernel hNull R D L hb hρ hNoise t x ≤ (C t : ℝ≥0∞) • scalarSpeedMeasure a b I c k)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))

/-- The Riesz vector of the actual one-wall killed row under uniform
speed-measure domination. -/
def dominatedRieszRow (t : ℝ≥0) (x : ℝ) : H :=
  if ht : 0 < t then (exists_rieszEvaluation_of_le_smul ν (κ t x) (C t) (hDom t ht x)).choose else 0

local notation "q" => F.dominatedRieszRow R D hNull L hb hρ hNoise C hDom

theorem dominatedRieszRow_eval {t : ℝ≥0} (ht : 0 < t) (x : ℝ) (f : H) :
    inner ℂ (q t x) f = ∫ y, f y ∂κ t x := by
  rw [dominatedRieszRow,dite_eq_left ht]
  exact (exists_rieszEvaluation_of_le_smul ν (κ t x) (C t) (hDom t ht x)).choose_spec.1 f

theorem dominatedRieszRow_norm_sq_le {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    ‖q t x‖^2 ≤ (C t : ℝ) * (κ t x).real univ := by
  rw [dominatedRieszRow,dite_eq_left ht]
  exact (exists_rieszEvaluation_of_le_smul ν (κ t x) (C t) (hDom t ht x)).choose_spec.2

include hc hk in
theorem dominatedRieszRow_indicator {t : ℝ≥0} (ht : 0 < t) (x : ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    inner ℂ (q t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) = ((κ t x).real A : ℂ) := by
  rw [F.dominatedRieszRow_eval R D hNull L hb hρ hNoise C hDom ht]
  have hAC := F.realTimeKernel_absolutelyContinuous_speed_of_positive R D hNull L hb hρ hNoise hc hk ht x
  have hRep : (fun y => indicatorConstLp 2 hA hνA (1 : ℂ) y) =ᵐ[ν]
      A.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  rw [integral_congr_ae (hAC.ae_le hRep),integral_indicator hA,setIntegral_const,
    Complex.real_smul,mul_one]

include hc hk in
theorem dominatedRieszRow_add {r : ℝ≥0} (hr : 0 < r) (s : ℝ≥0) (x : ℝ) :
    q (r+s) x = S s (q r x) := by
  have hrs : 0 < r+s := hr.trans_le (le_add_of_nonneg_right s.coe_nonneg)
  have hACr := F.realTimeKernel_absolutelyContinuous_speed_of_positive R D hNull L hb hρ hNoise hc hk hr x
  have hACrs := F.realTimeKernel_absolutelyContinuous_speed_of_positive R D hNull L hb hρ hNoise hc hk hrs x
  have hSym := (F.l2Operator_selfAdjoint hNull R D L hb hρ hNoise hc hk s).isSymmetric
  have hK := F.realTimeKernel_add hNull R D L hb hρ hNoise r s
  apply ext_inner_right (𝕜 := ℂ)
  intro f
  obtain ⟨hf,he⟩ := rieszEvaluation_integral hACrs (q (r+s) x) f
    (F.dominatedRieszRow_indicator R D hNull L hb hρ hNoise hc hk C hDom hrs x)
  have hF := F.l2Operator_apply_ae hNull R D L hb hρ hNoise hc hk s f
  calc
    inner ℂ (q (r+s) x) f = ∫ y, f y ∂κ (r+s) x := he
    _ = ∫ y, (∫ w, f w ∂κ s y) ∂κ r x := by
      rw [hK] at hf ⊢
      exact Kernel.integral_comp hf
    _ = ∫ y, S s f y ∂κ r x := integral_congr_ae (hACr.ae_le hF.symm)
    _ = inner ℂ (q r x) (S s f) :=
      (F.dominatedRieszRow_eval R D hNull L hb hρ hNoise C hDom hr x (S s f)).symm
    _ = inner ℂ (S s (q r x)) f := (hSym _ _).symm

/-- The actual symmetric positive-time speed density from the half-time
evaluations of the killed one-wall kernel. -/
def dominatedRelativeDensity (t : ℝ≥0) (x y : ℝ) : ℝ :=
  halfTimeRieszDensity ν (q (t/2)) x y

local notation "d" => F.dominatedRelativeDensity R D hNull L hb hρ hNoise C hDom

include hc hk in
theorem dominatedRelativeDensity_nonneg {t : ℝ≥0} (ht : 0 < t) (x y : ℝ) :
    0 ≤ d t x y := by
  have hs : 0 < t/2 := div_pos ht (by norm_num)
  exact halfTimeRieszDensity_nonneg ν (κ (t/2))
    (F.realTimeKernel_absolutelyContinuous_speed_of_positive R D hNull L hb hρ hNoise hc hk hs)
    (q (t/2)) (I := univ)
    (fun z _ => F.dominatedRieszRow_indicator R D hNull L hb hρ hNoise hc hk C hDom hs z)
    (mem_univ x) (mem_univ y)

include hc hk in
/-- The original row is identified at every start by its half-time density. -/
theorem realTimeKernel_eq_withDensity_dominatedRelativeDensity {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    κ t x = Measure.withDensity ν (fun y => ENNReal.ofReal (d t x y)) := by
  have hs : 0 < t/2 := div_pos ht (by norm_num)
  have hT : t/2 + t/2 = t := by
    apply NNReal.eq
    push_cast
    ring
  have he := kernel_comp_eq_withDensity_halfTimeRieszDensity ν (κ (t/2))
    (fun x => F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise (x,t/2))
    (F.speedPairMeasure_swap hNull R D L hb hρ hNoise hc hk (t/2))
    (I := univ) (ae_of_all _ mem_univ)
    (F.realTimeKernel_absolutelyContinuous_speed_of_positive R D hNull L hb hρ hNoise hc hk hs)
    (q (t/2)) (fun z _ => F.dominatedRieszRow_indicator R D hNull L hb hρ hNoise hc hk C hDom hs z)
    x (mem_univ x)
  rw [← F.realTimeKernel_add hNull R D L hb hρ hNoise, hT] at he
  exact he.2

include hc hk in
theorem dominatedRelativeDensity_eq_fixed_split {r t : ℝ≥0} (hr : 0 < r)
    (hrt : r ≤ t/2) (x y : ℝ) :
    d t x y = (inner ℂ (q r x) (S (t - (r+r)) (q r y))).re := by
  let s := t/2-r
  have hS : r + s = t/2 := add_tsub_cancel_of_le hrt
  have hTime : s+s = t-(r+r) := by
    apply (eq_tsub_iff_add_eq_of_le ?_).2
    · rw [show s+s+(r+r) = r+s+(r+s) by ac_rfl, hS]
      apply NNReal.eq
      push_cast
      ring
    · calc
        r+r ≤ t/2+t/2 := add_le_add hrt hrt
        _ = t := by apply NNReal.eq; push_cast; ring
  have hSym := (F.l2Operator_selfAdjoint hNull R D L hb hρ hNoise hc hk s).isSymmetric
  change (inner ℂ (q (t/2) x) (q (t/2) y)).re = _
  rw [← hS, F.dominatedRieszRow_add R D hNull L hb hρ hNoise hc hk C hDom hr,
    F.dominatedRieszRow_add R D hNull L hb hρ hNoise hc hk C hDom hr]
  have hPair : inner ℂ (S s (q r x)) (S s (q r y)) =
      inner ℂ (q r x) (S s (S s (q r y))) := hSym _ _
  rw [hPair,← mul_apply_eq_comp,← F.l2Operator_add hNull R D L hb hρ hNoise hc hk, hTime]

include hc hk in
/-- The time jet is obtained by differentiating the actual speed-L²
semigroup between two fixed positive-time row evaluations. -/
theorem dominatedRelativeDensity_hasDerivAt_time {t : ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hrt : (r : ℝ)+(r : ℝ) < t) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => d s.toNNReal x y)
      (inner ℂ (q r x) (deriv T (t-((r : ℝ)+(r : ℝ))) (q r y))).re t := by
  have hd := F.hasDerivAt_realInner_l2Operator_shift R D hNull hc hk L hb hρ hNoise (q r x) (q r y) hrt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hrt] with s hs
  change (r : ℝ) + (r : ℝ) < s at hs
  have hs' : 0 < s := (add_nonneg r.coe_nonneg r.coe_nonneg).trans_lt hs
  have hSplit : r ≤ s.toNNReal/2 := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_div,Real.coe_toNNReal _ hs'.le,NNReal.coe_ofNat]
    linarith only [hs]
  have hTime : s.toNNReal - (r+r) = (s-((r : ℝ)+(r : ℝ))).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_add,Real.coe_toNNReal _ hs'.le]
      exact hs.le), NNReal.coe_add, Real.coe_toNNReal _ hs'.le,
      Real.coe_toNNReal _ (sub_nonneg.mpr hs.le)]
  exact (F.dominatedRelativeDensity_eq_fixed_split R D hNull L hb hρ hNoise hc hk C hDom hr hSplit x y).trans
    (by rw [hTime])

include hc hk in
theorem l2Operator_secondTimeDerivative_continuousOn :
    ContinuousOn (deriv (deriv T)) (Ioi (0 : ℝ)) := by
  have hEq (t : ℝ) (ht : 0 < t) :
      deriv (deriv T) t = deriv T (t/2) * deriv T (t/2) := by
    have h := (F.l2Operator_hasDerivAt_deriv hNull R D L hb hρ hNoise hc hk
      (half_pos ht) (half_lt_self ht)).deriv
    rwa [show t-t/2 = t/2 by ring] at h
  have h := (F.l2Operator_deriv_continuousOn hNull R D L hb hρ hNoise hc hk).comp
    (continuous_id.div_const 2).continuousOn (fun _ ht => half_pos ht)
  exact (h.mul h).congr hEq

include hc hk in
/-- Two time derivatives are read by the same fixed positive-time
evaluations, using the actual speed-L² operator's second derivative. -/
theorem dominatedRelativeDensity_hasDerivAt_timeDeriv {t : ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hrt : (r : ℝ)+(r : ℝ) < t) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun u => d u.toNNReal x y) s)
      (inner ℂ (q r x) (deriv (deriv T) (t-((r : ℝ)+(r : ℝ))) (q r y))).re t := by
  let k := (r : ℝ)+(r : ℝ)
  let τ := t-k
  have hτ : 0 < τ := sub_pos.mpr hrt
  have hOp : HasDerivAt (deriv T) (deriv (deriv T) τ) τ := by
    have h := F.l2Operator_hasDerivAt_deriv hNull R D L hb hρ hNoise hc hk
      (half_pos hτ) (half_lt_self hτ)
    rw [h.deriv]
    exact h
  have hSub : HasDerivAt (fun s : ℝ => s-k) 1 t := (hasDerivAt_id t).sub_const k
  have hShift := hOp.scomp_of_eq t hSub rfl
  let e := (Complex.reCLM.comp ((innerSL ℂ (q r x)).restrictScalars ℝ)).comp
    ((ContinuousLinearMap.apply ℂ H (q r y)).restrictScalars ℝ)
  have h := e.hasFDerivAt.comp_hasDerivAt t hShift
  simp only [one_smul] at h
  change HasDerivAt (fun s : ℝ => (inner ℂ (q r x) (deriv T (s-k) (q r y))).re)
    (inner ℂ (q r x) (deriv (deriv T) τ (q r y))).re t at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hrt] with s hs
  exact (F.dominatedRelativeDensity_hasDerivAt_time R D hNull L hb hρ hNoise
    hc hk C hDom hr hs x y).deriv

/-- The fixed positive-time Riesz row vanishes when its surviving mass does. -/
theorem dominatedRieszRow_tendsto_zero_of_mass {r : ℝ≥0} (hr : 0 < r)
    (g : Filter ℝ) (hMass : Tendsto (fun x => (κ r x).real univ) g (𝓝 0)) :
    Tendsto (q r) g (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hUpper : Tendsto (fun x => Real.sqrt ((C r : ℝ) * (κ r x).real univ)) g (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto ((C r : ℝ) * 0)).comp (hMass.const_mul (C r : ℝ))
  exact squeeze_zero' (Eventually.of_forall fun x => norm_nonneg (q r x))
    (Eventually.of_forall fun x => Real.le_sqrt_of_sq_le
      (F.dominatedRieszRow_norm_sq_le R D hNull L hb hρ hNoise C hDom hr x)) hUpper

include hc hk in
/-- The actual mixed kernel's interior time jet approaches zero at
an absorbing start whenever the original surviving row mass does. -/
theorem dominatedRelativeDensity_time_tendsto_zero_of_mass {t : ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hrt : (r : ℝ)+(r : ℝ) < t) (g : Filter ℝ)
    (hMass : Tendsto (fun x => (κ r x).real univ) g (𝓝 0)) (y : ℝ) :
    Tendsto (fun x => deriv (fun s : ℝ => d s.toNNReal x y) t) g (𝓝 0) := by
  let v := deriv T (t-((r : ℝ)+(r : ℝ))) (q r y)
  have hC : Continuous (fun p : H => (inner ℂ p v).re) :=
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have hv : Tendsto (fun x => (inner ℂ (q r x) v).re) g (𝓝 0) := by
    simpa only [Function.comp_def,inner_zero_left,Complex.zero_re] using
      (hC.tendsto 0).comp (F.dominatedRieszRow_tendsto_zero_of_mass
        R D hNull L hb hρ hNoise C hDom hr g hMass)
  apply hv.congr
  intro x
  exact (F.dominatedRelativeDensity_hasDerivAt_time R D hNull L hb hρ hNoise
    hc hk C hDom hr hrt x y).deriv.symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
