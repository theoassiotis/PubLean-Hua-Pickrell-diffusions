module

public import InterlacingDiffusions.Stochastic.PositiveTimePushAttachment

/-! Pathwise finite separate accumulated pushes have measurable finite
zero-time offsets and normalized continuous regulator paths. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- Almost-sure finite accumulated push is enough to attach its separate
zero-initial continuous regulator. No uniform expectation or integrable
terminal comparison level is imposed. -/
theorem exists_attach_monotonePush_of_ae_bddBelow
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → C(PositiveTime,ℝ)) (hX : Measurable X)
    (hMono : ∀ᵐ ω ∂μ, Monotone (X ω))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0))
    (hFinite : ∀ᵐ ω ∂μ,
      BddBelow (range (fun n => X ω ⟨a n,hPos n⟩))) :
    ∃ (offset : Ω → ℝ) (push : Ω → C(ℝ≥0,ℝ)),
      Measurable offset ∧ Measurable push ∧
      ∀ᵐ ω ∂μ, push ω 0 = 0 ∧ Monotone (push ω) ∧
        (∀ t : PositiveTime, push ω t.val = X ω t - offset ω) ∧
        Tendsto (X ω) zeroGerm (𝓝 (offset ω)) := by
  let t (n : ℕ) : PositiveTime := ⟨a n,hPos n⟩
  let u (n : ℕ) (ω : Ω) := X ω (t n)
  have hu (n : ℕ) : Measurable (u n) := (ContinuousMap.measurable_eval _).comp hX
  let offset (ω : Ω) := liminf (fun n => u n ω) atTop
  have hOffset : Measurable offset := Measurable.liminf hu
  have hTrack : ∀ᵐ ω ∂μ,
      Monotone (X ω) ∧ (∀ s : PositiveTime, offset ω ≤ X ω s) ∧ Tendsto (X ω) zeroGerm (𝓝 (offset ω)) := by
    filter_upwards [hMono,hFinite] with ω hM hBdd
    have hAntiω : Antitone (fun n => u n ω) := fun m n hmn => hM (hAnti hmn)
    have hSeq₀ := tendsto_atTop_ciInf hAntiω hBdd
    have hEq : offset ω = ⨅ n, u n ω := hSeq₀.liminf_eq
    have hSeq : Tendsto (fun n => u n ω) atTop (𝓝 (offset ω)) := hEq.symm ▸ hSeq₀
    have hLow (s : PositiveTime) : offset ω ≤ X ω s := by
      obtain ⟨n,hn⟩ := (hLim.eventually (Iio_mem_nhds s.property)).exists
      calc
        offset ω = ⨅ n, u n ω := hEq
        _ ≤ u n ω := ciInf_le hBdd n
        _ ≤ X ω s := hM (show t n ≤ s from hn.le)
    refine ⟨hM,hLow,?_⟩
    apply tendsto_order.mpr
    refine ⟨fun z hz => Eventually.of_forall fun s => hz.trans_le (hLow s),?_⟩
    intro z hz
    obtain ⟨n,hn⟩ := ((tendsto_order.mp hSeq).2 z hz).exists
    have hNear : ∀ᶠ s : PositiveTime in zeroGerm, s.val < a n :=
      preimage_mem_comap (Iio_mem_nhds (hPos n))
    exact hNear.mono fun s hs => (hM (show s ≤ t n from hs.le)).trans_lt hn
  let normalized (ω : Ω) : C(PositiveTime,ℝ) :=
    ⟨fun s => X ω s-offset ω,(X ω).continuous.sub continuous_const⟩
  let Y (s : ℝ≥0) (ω : Ω) := atZero 0 (normalized ω) s
  have hY (s : ℝ≥0) : Measurable (Y s) := by
    by_cases hs : 0 < s
    · have he : Y s = fun ω => X ω ⟨s,hs⟩-offset ω := funext fun ω => atZero_pos 0 _ ⟨s,hs⟩
      rw [he]
      exact ((ContinuousMap.measurable_eval _).comp hX).sub hOffset
    · have he : Y s = fun _ => 0 := funext fun _ => dite_eq_right hs
      rw [he]
      exact measurable_const
  have hC : ∀ᵐ ω ∂μ, Continuous (fun s => Y s ω) := hTrack.mono fun ω hω => by
    apply continuous_atZero
    have h := hω.2.2.sub (tendsto_const_nhds (x := offset ω))
    simpa only [normalized,ContinuousMap.coe_mk,sub_self] using h
  obtain ⟨push,hPush,hEq⟩ := ScalarStartLaw.exists_measurable_continuous_path_of_eval μ Y hY hC
  refine ⟨offset,push,hOffset,hPush,?_⟩
  filter_upwards [hTrack,hEq] with ω hω hm
  have hPushPos (s : PositiveTime) : push ω s.val = X ω s-offset ω :=
    (hm s.val).trans (atZero_pos 0 (normalized ω) s)
  have hInit : push ω 0 = 0 := (hm 0).trans (atZero_zero _ _)
  refine ⟨hInit,?_,hPushPos,hω.2.2⟩
  intro s r hsr
  by_cases hs : 0 < s
  · have hr := hs.trans_le hsr
    rw [hPushPos ⟨s,hs⟩,hPushPos ⟨r,hr⟩]
    exact sub_le_sub_right (hω.1 (show (⟨s,hs⟩ : PositiveTime) ≤ ⟨r,hr⟩ from hsr)) _
  · have hs₀ : s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs)
    rw [hs₀,hInit]
    by_cases hr : 0 < r
    · rw [hPushPos ⟨r,hr⟩]
      exact sub_nonneg.mpr (hω.2.1 ⟨r,hr⟩)
    · rw [nonpos_iff_eq_zero.mp (not_lt.mp hr), hInit]

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
