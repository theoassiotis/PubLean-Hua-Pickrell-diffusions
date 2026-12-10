module

public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGluePaths

/-! Bounded accumulated pushes have finite continuous limits at the
coincident start. A terminal level chosen by localization is allowed. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- Uniformly finite expected delayed push accumulation forces each
monotone continuous punctured push to have a finite zero-time offset.
The comparison level may be random, as for a stopped chart prefix. -/
theorem exists_attach_monotonePush_of_bounded_delayed_expectation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → C(PositiveTime,ℝ)) (hX : Measurable X)
    (hMono : ∀ᵐ ω ∂μ, Monotone (X ω))
    (terminal : Ω → ℝ) (hTerminal : Measurable terminal)
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0))
    (K : ℝ≥0∞) (hK : K < ∞)
    (hBound : ∀ n, (∫⁻ ω, ENNReal.ofReal (terminal ω - X ω ⟨a n,hPos n⟩) ∂μ) ≤ K) :
    ∃ (offset : Ω → ℝ) (push : Ω → C(ℝ≥0,ℝ)),
      Measurable offset ∧ Measurable push ∧
      ∀ᵐ ω ∂μ, push ω 0 = 0 ∧ Monotone (push ω) ∧
        (∀ t : PositiveTime, push ω t.val = X ω t - offset ω) ∧
        Tendsto (X ω) zeroGerm (𝓝 (offset ω)) := by
  let t (n : ℕ) : PositiveTime := ⟨a n,hPos n⟩
  let u (n : ℕ) (ω : Ω) := X ω (t n)
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (terminal ω-u n ω)
  have hu (n : ℕ) : Measurable (u n) := (ContinuousMap.measurable_eval _).comp hX
  have hf (n : ℕ) : Measurable (f n) := (hTerminal.sub (hu n)).ennreal_ofReal
  have hFmono (n : ℕ) : ∀ᵐ ω ∂μ, f n ω ≤ f (n+1) ω := hMono.mono fun ω hw =>
    ENNReal.ofReal_le_ofReal (sub_le_sub_left (hw (hAnti (Nat.le_succ n))) _)
  have hFinite : (∫⁻ ω, ⨆ n, f n ω ∂μ) ≤ K := by
    rw [lintegral_iSup_ae hf hFmono]
    exact iSup_le hBound
  have hAll : ∀ᵐ ω ∂μ, (⨆ n, f n ω) < ∞ :=
    ae_lt_top (Measurable.iSup hf) (hFinite.trans_lt hK).ne
  let offset (ω : Ω) := liminf (fun n => u n ω) atTop
  have hOffset : Measurable offset := Measurable.liminf hu
  have hTrack : ∀ᵐ ω ∂μ,
      Monotone (X ω) ∧ (∀ s : PositiveTime, offset ω ≤ X ω s) ∧ Tendsto (X ω) zeroGerm (𝓝 (offset ω)) := by
    filter_upwards [hMono,hAll] with ω hM hω
    have hAntiω : Antitone (fun n => u n ω) := fun m n hmn => hM (hAnti hmn)
    have hBdd : BddBelow (range (fun n => u n ω)) := by
      refine ⟨terminal ω-(⨆ n, f n ω).toReal,?_⟩
      rintro _ ⟨n,rfl⟩
      have h : terminal ω-u n ω ≤ (⨆ n, f n ω).toReal := by
        by_cases hn : 0 ≤ terminal ω-u n ω
        · have hrel := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hω.ne).mpr
            (le_iSup (fun j => f j ω) n)
          simpa only [f,ENNReal.toReal_ofReal hn] using hrel
        · exact (le_of_not_ge hn).trans ENNReal.toReal_nonneg
      linarith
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
