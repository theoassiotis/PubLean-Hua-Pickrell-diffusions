module

public import InterlacingDiffusions.Stochastic.FoldedBrownianClock
public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzPicard
public import Mathlib.Topology.Homeomorph.Lemmas

/-! The actual folded clock is adapted, and its capped inverse is a
Brownian stopping time. A continuous inverse exists on each finite
physical time image. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

theorem foldedBrownianClock_stronglyAdapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (hBa : StronglyAdapted ℱ B)
    (hBc : ∀ ω, Continuous (B · ω)) (x : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    StronglyAdapted ℱ (foldedBrownianClock B x f) := by
  intro t
  let _ : MeasurableSpace Ω := ℱ t
  let Y (r : ℝ) (ω : Ω) := B (min r.toNNReal t) ω
  have hY : StronglyMeasurable (uncurry Y) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω => (hBc ω).comp (continuous_real_toNNReal.min continuous_const))
      (fun r => (hBa (min r.toNNReal t)).mono (ℱ.mono (min_le_right _ _)))
  let H (q : Ω × ℝ) :=
    if q.2 ∈ Ioc (0 : ℝ) (t : ℝ) then f |x + Y q.2 q.1| else 0
  have hM : Measurable H := by
    apply Measurable.ite (measurable_snd measurableSet_Ioc)
    · exact hf.comp (continuous_abs.measurable.comp
        (measurable_const.add (hY.measurable.comp measurable_swap)))
    · exact measurable_const
  have hI := hM.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have he : (fun ω => ∫ r : ℝ, H (ω,r)) = foldedBrownianClock B x f t := by
    funext ω
    have hh : (fun r : ℝ => H (ω,r)) = (Ioc (0 : ℝ) (t : ℝ)).indicator (fun s => f |x + Y s ω|) := by
      funext r
      simp only [H,indicator_apply]
    change _ = ∫ r in Ioc (0 : ℝ) (t : ℝ), f |x + B r.toNNReal ω|
    rw [hh,integral_indicator measurableSet_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only [Y]
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  rw [← he]
  exact hI

theorem capped_clock_inverse_eq_of_level
    {Ω : Type*} (A : Ω → C(ℝ≥0,ℝ)) (ω : Ω) (hA : StrictMono (A ω))
    {t T : ℝ≥0} (ht : t ≤ T) {u : ℝ} (hu : A ω t = u) :
    boundedClosedExitTime (fun s ω => u - A ω s) T ω = t := by
  let q := fun s ω => u - A ω s
  let τ := boundedClosedExitTime q T ω
  apply le_antisymm
  · by_contra! hm
    have h := boundedClosedExitTime_before q T ω t hm
    change 0 < u - A ω t at h
    simp only [hu,sub_self,lt_irrefl] at h
  · by_contra! hm
    have hh := boundedClosedExitTime_touch q T ω (continuous_const.sub (A ω).continuous)
      (hm.trans_le ht)
    change u - A ω τ ≤ 0 at hh
    exact (not_le_of_gt ((hA hm).trans_eq hu)) (sub_nonpos.mp hh)

theorem exists_foldedBrownianClock_with_stopping_inverse
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hfpos : ∀ y, 0 < f y)
    (hfint : Integrable f volume) :
    ∃ A : Ω → C(ℝ≥0,ℝ), StronglyAdapted ℱ (fun t ω => A ω t) ∧ (∀ ω, A ω 0 = 0) ∧
      (∀ u : ℝ, ∀ T : ℝ≥0, IsStoppingTime ℱ (fun ω =>
        (boundedClosedExitTime (fun t ω => u - A ω t) T ω : WithTop ℝ≥0))) ∧
      ∀ᵐ ω ∂P, (∀ t, A ω t = foldedBrownianClock B x f t ω) ∧ StrictMono (A ω) ∧
        ∀ (T : ℝ≥0) (u : ℝ), u ∈ Icc 0 (A ω T) →
          A ω (boundedClosedExitTime (fun t ω => u - A ω t) T ω) = u := by
  have hBm : Measurable (uncurry B) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hBc
      (fun t => (hBa t).mono (ℱ.le t))).measurable
  have hc := foldedBrownianClock_continuous_strictMono_ae hB hBm x hf hfpos hfint
  have h0 : (foldedBrownianClock B x f 0) =ᵐ[P] fun _ => 0 :=
    Eventually.of_forall (foldedBrownianClock_zero B x f)
  obtain ⟨A,hAa,hA0,hAgree⟩ := exists_continuous_adapted_initial_repair ℱ hnull (fun _ => (0 : ℝ))
    stronglyMeasurable_const (foldedBrownianClock B x f)
    (foldedBrownianClock_stronglyAdapted ℱ hBa hBc x hf) (hc.mono fun _ he => he.1) h0
  refine ⟨A,hAa,hA0,?_,?_⟩
  · intro u T
    apply boundedClosedExitTime_isStoppingTime_of_continuous ℱ
    · intro t
      exact stronglyMeasurable_const.sub (hAa t)
    · exact fun ω => continuous_const.sub (A ω).continuous
  filter_upwards [hAgree,hc,foldedBrownianClock_existsUnique_inverse_ae hB hBm x hf hfpos hfint]
    with ω hAgree hc hInv
  have hMon : StrictMono (A ω) := by
    intro s t hst
    rw [hAgree s,hAgree t]
    exact hc.2 hst
  refine ⟨hAgree,hMon,?_⟩
  intro T u hu
  rw [hAgree T] at hu
  obtain ⟨t,ht,_⟩ := hInv T u hu
  have ht' : A ω t = u := (hAgree t).trans ht.2
  rw [capped_clock_inverse_eq_of_level A ω hMon ht.1 ht',ht']

end InterlacingDiffusions.Stochastic
