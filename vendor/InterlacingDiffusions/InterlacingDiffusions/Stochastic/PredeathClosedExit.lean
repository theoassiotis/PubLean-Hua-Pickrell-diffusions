module

public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzPicard

/-! Closed compact exits for a supplied path specified only on its live side. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Read the positive part of the compact sensor before death. Finite
escape from that compact chart gives a continuous zero extension. -/
def predeathClippedSensor {Ω : Type*} (ζ : Ω → WithTop ℝ≥0) (p : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := if (t : WithTop ℝ≥0) < ζ ω then max 0 (p t ω) else 0

private theorem positivePart_until_continuous {f : ℝ≥0 → ℝ} {ζ : WithTop ℝ≥0}
    (hCont : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ → ContinuousAt f t)
    (hEscape : ∀ r : ℝ≥0, ζ = (r : WithTop ℝ≥0) → ∃ s < r, ∀ t ∈ Ioo s r, f t ≤ 0) :
    Continuous (fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < ζ then max 0 (f t) else 0) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : (t : WithTop ℝ≥0) < ζ
  · have hc : ContinuousAt (fun r => max (0 : ℝ) (f r)) t := continuousAt_const.max (hCont t ht)
    apply hc.congr_of_eventuallyEq
    have hO : IsOpen {r : ℝ≥0 | (r : WithTop ℝ≥0) < ζ} := isOpen_Iio.preimage WithTop.continuous_coe
    filter_upwards [hO.mem_nhds ht] with r hr
    exact ite_eq_left hr
  · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp
      (ne_of_lt ((le_of_not_gt ht).trans_lt (WithTop.coe_lt_top t)))
    have hrt : r ≤ t := WithTop.coe_le_coe.mp (hr ▸ le_of_not_gt ht)
    obtain ⟨s,hs,hOutside⟩ := hEscape r hr.symm
    have hc : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) t := continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (hs.trans_le hrt)] with v hv
    by_cases hvr : v < r
    · have hAlive : (v : WithTop ℝ≥0) < ζ := hr ▸ WithTop.coe_lt_coe.mpr hvr
      exact (ite_eq_left hAlive).trans (max_eq_left (hOutside v ⟨hv,hvr⟩))
    · exact ite_eq_right (by simpa only [← hr,WithTop.coe_lt_coe] using hvr)

/-- A finite capped compact cutoff admits a continuous adapted sensor
version and remains strictly before the supplied death. -/
theorem exists_repaired_predeathClosedExitSensor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (ζ : Ω → WithTop ℝ≥0) (hζ : IsStoppingTime ℱ ζ)
    (p : ℝ≥0 → Ω → ℝ) (hp : StronglyAdapted ℱ p)
    (hCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → ContinuousAt (p · ω) t)
    (hEscape : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) → ∃ s < d, ∀ t ∈ Ioo s d, p t ω ≤ 0)
    (T : ℝ≥0) :
    ∃ Q : Ω → C(ℝ≥0,ℝ), StronglyAdapted ℱ (fun t ω => Q ω t) ∧
      (∀ᵐ ω ∂P, ∀ t, Q ω t = predeathClippedSensor ζ p t ω) ∧
      (∀ᵐ ω ∂P, (boundedClosedExitTime (fun t ω => Q ω t) T ω : WithTop ℝ≥0) < ζ ω) := by
  let s := predeathClippedSensor ζ p
  have hsa : StronglyAdapted ℱ s := fun t => StronglyMeasurable.ite (hζ.measurableSet_gt t)
    ((continuous_const.max continuous_id).comp_stronglyMeasurable (hp t)) stronglyMeasurable_const
  have hsc : ∀ᵐ ω ∂P, Continuous (s · ω) := by
    filter_upwards [hCont,hEscape] with ω hc he
    exact positivePart_until_continuous hc he
  obtain ⟨Q,hQa,_,hQeq⟩ := exists_continuous_adapted_initial_repair ℱ (fun N _ hN => hNull N hN)
    (s 0) (hsa 0) s hsa hsc (EventuallyEq.rfl)
  refine ⟨Q,hQa,hQeq,?_⟩
  filter_upwards [hEscape,hQeq] with ω he hQ
  by_cases hTop : ζ ω = ⊤
  · rw [hTop]; exact WithTop.coe_lt_top _
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hTop
  obtain ⟨v,hv,hOut⟩ := he r hr.symm
  obtain ⟨t,ht,htr⟩ := exists_between hv
  let q (t : ℝ≥0) (ω : Ω) := Q ω t
  have hq : q t ω ≤ 0 := by
    rw [show q t ω = s t ω from hQ t]
    have hAlive : (t : WithTop ℝ≥0) < ζ ω := (WithTop.coe_lt_coe.mpr htr).trans_eq hr
    simp only [s,predeathClippedSensor,ite_eq_left hAlive,max_eq_left (hOut t ⟨ht,htr⟩),le_rfl]
  have hle : boundedClosedExitTime q T ω ≤ t := le_of_not_gt fun hbad =>
    (not_le_of_gt (boundedClosedExitTime_before q T ω t hbad)) hq
  exact (WithTop.coe_lt_coe.mpr (hle.trans_lt htr)).trans_eq hr

/-- The sign of the compact sensor on the common closed prefix
uniquely determines the two capped exit times. -/
theorem boundedClosedExitTime_eq_of_nonpos_overlap {Ω : Type*}
    (f g : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hf : Continuous (f · ω)) (hg : Continuous (g · ω))
    (hSign : ∀ t ≤ min (boundedClosedExitTime f T ω) (boundedClosedExitTime g T ω), f t ω ≤ 0 ↔ g t ω ≤ 0) :
    boundedClosedExitTime f T ω = boundedClosedExitTime g T ω := by
  apply le_antisymm
  · by_contra! h
    have h₀ := boundedClosedExitTime_touch g T ω hg (h.trans_le (boundedClosedExitTime_le f T ω))
    exact (not_le_of_gt (boundedClosedExitTime_before f T ω _ h)) ((hSign _ (le_min h.le le_rfl)).mpr h₀)
  · by_contra! h
    have h₀ := boundedClosedExitTime_touch f T ω hf (h.trans_le (boundedClosedExitTime_le g T ω))
    exact (not_le_of_gt (boundedClosedExitTime_before g T ω _ h)) ((hSign _ (le_min le_rfl h.le)).mp h₀)

/-- The adjacent gaps have a positive joint lower bound on a compact
live segment, so an eventually vanishing gap parameter fits there. -/
theorem eventually_gapParameter_le_liveGaps {n : ℕ} {T : ℝ≥0}
    (Y : ℝ≥0 → Fin (n+1) → ℝ) (hCont : ContinuousOn Y (Icc 0 T))
    (hStrict : ∀ s ≤ T, StrictMono (Y s)) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ T, 2*δ j ≤ Y s i.succ-Y s i.castSucc := by
  apply eventually_all.mpr
  intro i
  let g (s : ℝ≥0) := Y s i.succ-Y s i.castSucc
  have hg : ContinuousOn g (Icc 0 T) :=
    ((continuous_apply i.succ).comp_continuousOn hCont).sub
      ((continuous_apply i.castSucc).comp_continuousOn hCont)
  obtain ⟨r,hr,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_isMinOn
    (nonempty_Icc.mpr zero_le) hg
  have hPos : 0 < g r := sub_pos.mpr (hStrict r hr.2 i.castSucc_lt_succ)
  filter_upwards [hδ.eventually (Iio_mem_nhds (half_pos hPos))] with j hj s hs
  exact (show 2*δ j ≤ g r by linarith).trans (hmin ⟨zero_le,hs⟩)

end InterlacingDiffusions.Stochastic
