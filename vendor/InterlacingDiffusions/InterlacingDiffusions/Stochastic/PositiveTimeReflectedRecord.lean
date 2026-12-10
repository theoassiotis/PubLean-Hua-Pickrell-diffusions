module

public import InterlacingDiffusions.Stochastic.PositiveTimeNoiseLaw
public import InterlacingDiffusions.Stochastic.PositiveTimePushAttachment

/-! Measurable assembly of an all-time reflected record from the
positive-time positions, the individual pushes, and the driver. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {E ι : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]

local notation "G" => ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))
local notation "V" => E × G
local notation "Path" => C(PositiveTime,V)

/-- Assemble a continuous record from its common position limit,
the original continuous driver, and finite stopped expectation bounds
on both individual pushes. Every centered positive-time restart law
is preserved exactly. -/
theorem exists_attach_reflected_record_of_bounded_pushes
    (ν : Measure Path) (x₀ : E)
    (hPosLimit : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 x₀))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0))
    (terminalL terminalU : ι → Path → ℝ)
    (hTerminalL : ∀ i, Measurable (terminalL i))
    (hTerminalU : ∀ i, Measurable (terminalU i))
    (hMono : ∀ᵐ p ∂ν, ∀ i, Monotone (fun t : PositiveTime => (p t).2.1 i) ∧
      Monotone (fun t : PositiveTime => (p t).2.2.1 i))
    (K : ι → ℝ≥0∞) (hK : ∀ i, K i < ∞)
    (hBoundL : ∀ i n,
      (∫⁻ p, ENNReal.ofReal (terminalL i p - (p ⟨a n,hPos n⟩).2.1 i) ∂ν) ≤ K i)
    (hBoundU : ∀ i n,
      (∫⁻ p, ENNReal.ofReal (terminalU i p - (p ⟨a n,hPos n⟩).2.2.1 i) ∂ν) ≤ K i)
    (D : Path → C(ℝ≥0,ι → ℝ)) (hDm : Measurable D)
    (hD : ∀ᵐ p ∂ν, D p 0 = 0 ∧ ∀ t : PositiveTime,
      (p t).2.2.2 = D p t.val - D p (a 0)) :
    ∃ F : Path → C(ℝ≥0,V), Measurable F ∧
      (∀ᵐ p ∂ν, (F p 0).1 = x₀ ∧ (F p 0).2 = 0 ∧
        (∀ i, Monotone (fun t => (F p t).2.1 i) ∧ Monotone (fun t => (F p t).2.2.1 i)) ∧
        (∀ t : PositiveTime, (F p t.val).1 = (p t).1) ∧
        (∀ n, shiftCentered (a n) (F p) = restrictCentered ⟨a n,hPos n⟩ p)) ∧
      (∀ n, (ν.map F).map (shiftCentered (a n)) = ν.map (restrictCentered ⟨a n,hPos n⟩)) ∧
      (∀ p t, (F p t).2.2.2 = D p t) := by
  classical
  let X (p : Path) : C(PositiveTime,E) := (⟨Prod.fst,continuous_fst⟩ : C(V,E)).comp p
  let Y (t : ℝ≥0) (p : Path) := atZero x₀ (X p) t
  have hY (t : ℝ≥0) : Measurable (Y t) := by
    by_cases ht : 0 < t
    · have he : Y t = fun p => (p (⟨t,ht⟩ : PositiveTime)).1 :=
        funext fun p => atZero_pos _ _ ⟨t,ht⟩
      rw [he]
      exact (ContinuousMap.measurable_eval _).fst
    · have he : Y t = fun _ => x₀ := funext fun _ => dite_eq_right ht
      rw [he]
      exact measurable_const
  have hYcont : ∀ᵐ p ∂ν, Continuous (fun t => Y t p) :=
    hPosLimit.mono fun p hp => continuous_atZero _ _ hp
  obtain ⟨bad,hBad,hBadM,hBad0⟩ := exists_measurable_superset_of_null (ae_iff.mp hYcont)
  have hGood (p : Path) (hp : p ∉ bad) : Continuous (fun t => Y t p) := by
    by_contra hn
    exact hp (hBad hn)
  let pos (p : Path) : C(ℝ≥0,E) :=
    if hp : p ∈ bad then ContinuousMap.const _ x₀ else ⟨fun t => Y t p,hGood p hp⟩
  have hPosM : Measurable pos := ContinuousMap.measurable_iff_eval.mpr fun t => by
    have he : (fun p => pos p t) = fun p => if p ∈ bad then x₀ else Y t p := by
      funext p
      by_cases hp : p ∈ bad <;> simp [pos,hp]
    rw [he]
    exact Measurable.ite hBadM measurable_const (hY t)
  have hpos : ∀ᵐ p ∂ν, ∀ t, pos p t = Y t p :=
    (measure_eq_zero_iff_ae_notMem.mp hBad0).mono fun p hp t => by simp [pos,hp]
  let lower (i : ι) (p : Path) : C(PositiveTime,ℝ) :=
    (⟨fun z : V => z.2.1 i,(continuous_apply i).comp continuous_snd.fst⟩ : C(V,ℝ)).comp p
  let upper (i : ι) (p : Path) : C(PositiveTime,ℝ) :=
    (⟨fun z : V => z.2.2.1 i,(continuous_apply i).comp continuous_snd.snd.fst⟩ : C(V,ℝ)).comp p
  have hLm (i : ι) : Measurable (lower i) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).snd.fst
  have hUm (i : ι) : Measurable (upper i) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).snd.snd.fst
  have hLo (i : ι) := exists_attach_monotonePush_of_bounded_delayed_expectation ν (lower i) (hLm i)
    (hMono.mono fun p hp => (hp i).1) (terminalL i) (hTerminalL i) a hAnti hPos hLim (K i) (hK i) (hBoundL i)
  have hUp (i : ι) := exists_attach_monotonePush_of_bounded_delayed_expectation ν (upper i) (hUm i)
    (hMono.mono fun p hp => (hp i).2) (terminalU i) (hTerminalU i) a hAnti hPos hLim (K i) (hK i) (hBoundU i)
  choose l L _ hL hLspec using hLo
  choose u U _ hU hUspec using hUp
  let F (p : Path) : C(ℝ≥0,V) :=
    ⟨fun t => (pos p t,(fun i => L i p t),(fun i => U i p t),D p t),
      (pos p).continuous.prodMk ((continuous_pi fun i => (L i p).continuous).prodMk
        ((continuous_pi fun i => (U i p).continuous).prodMk (D p).continuous))⟩
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((ContinuousMap.measurable_eval t).comp hPosM).prodMk
      ((Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (hL i)).prodMk
        ((Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (hU i)).prodMk
          ((ContinuousMap.measurable_eval t).comp hDm)))
  have hAttach : ∀ᵐ p ∂ν, (F p 0).1 = x₀ ∧ (F p 0).2 = 0 ∧
        (∀ i, Monotone (fun t => (F p t).2.1 i) ∧ Monotone (fun t => (F p t).2.2.1 i)) ∧
        (∀ t : PositiveTime, (F p t.val).1 = (p t).1) ∧
        (∀ n, shiftCentered (a n) (F p) = restrictCentered ⟨a n,hPos n⟩ p) := by
    filter_upwards [hpos,ae_all_iff.mpr hLspec,ae_all_iff.mpr hUspec,hD] with p hp hl hu hd
    have hP (t : PositiveTime) : pos p t.val = (p t).1 := (hp t.val).trans (atZero_pos _ _ t)
    refine ⟨(hp 0).trans (atZero_zero _ _),?_,fun i => ⟨(hl i).2.1,(hu i).2.1⟩,hP,?_⟩
    · exact Prod.ext (funext fun i => (hl i).1) (Prod.ext (funext fun i => (hu i).1) hd.1)
    · intro n
      apply ContinuousMap.ext
      intro t
      let s : PositiveTime := ⟨a n,hPos n⟩
      let r : PositiveTime := ⟨a n+t,(hPos n).trans_le le_self_add⟩
      have hFirst : pos p (a n+t) = (p r).1 := hP r
      have hLeft (i : ι) : L i p (a n+t)-L i p (a n) = (p r).2.1 i-(p s).2.1 i := by
        rw [(hl i).2.2.1 r,(hl i).2.2.1 s]
        dsimp only [lower,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
        ring
      have hRight (i : ι) : U i p (a n+t)-U i p (a n) = (p r).2.2.1 i-(p s).2.2.1 i := by
        rw [(hu i).2.2.1 r,(hu i).2.2.1 s]
        dsimp only [upper,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
        ring
      have hDriver : D p (a n+t)-D p (a n) = (p r).2.2.2-(p s).2.2.2 := by
        rw [hd.2 r,hd.2 s]
        abel
      simp only [shiftCentered,recenter_apply,shift_apply,restrictCentered,restrict_apply,add_zero]
      exact Prod.ext hFirst (Prod.ext (funext hLeft) (Prod.ext (funext hRight) hDriver))
  refine ⟨F,hF,hAttach,fun n => ?_,fun _ _ => rfl⟩
  rw [Measure.map_map (measurable_shiftCentered _) hF]
  exact Measure.map_congr (hAttach.mono fun p hp => hp.2.2.2.2 n)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
