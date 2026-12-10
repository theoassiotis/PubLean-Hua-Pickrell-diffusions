module

public import InterlacingDiffusions.Stochastic.PositiveTimeZeroLimit
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Transfer short-time exit bounds for a strict-start path kernel to
the genuine positive-time entrance mixtures. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {S E A : Type*} [MeasurableSpace S]
  [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace A]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Mixing a short-time path kernel over a law mostly supported on good
starts loses at most the starting mass outside that set. -/
theorem elapsedExit_mixture_le_add
    (κ : Kernel S C(ℝ≥0,E)) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] (read : C(E,A)) (z : A) (ε : ℝ)
    {s T : ℝ≥0} (hs : s ≤ T) {G : Set S} (hG : MeasurableSet G)
    {δ η : ℝ≥0∞}
    (hGood : ∀ q ∈ G, κ q (elapsedExit read z ε T) ≤ δ) (hBad : μ Gᶜ ≤ η) :
    (μ.bind κ) (elapsedExit read z ε s) ≤ δ + η := by
  let V := elapsedExit read z ε s
  let g (q : S) := κ q V
  have hV : MeasurableSet V := measurableSet_elapsedExit read z ε s
  have hsub : V ⊆ elapsedExit read z ε T := by
    rintro p ⟨t,ht,hx⟩
    exact ⟨t,ht.trans hs,hx⟩
  rw [Measure.bind_apply hV κ.measurable.aemeasurable]
  change (∫⁻ q, g q ∂μ) ≤ _
  rw [← lintegral_add_compl g hG]
  calc
    _ ≤ (∫⁻ _q in G, δ ∂μ) + (∫⁻ _q in Gᶜ, (1 : ℝ≥0∞) ∂μ) := by
      apply add_le_add
      · apply lintegral_mono_ae
        exact (ae_restrict_mem hG).mono fun q hq => (measure_mono hsub).trans (hGood q hq)
      · exact lintegral_mono fun q => (measure_mono (subset_univ V)).trans_eq measure_univ
    _ = δ * μ G + μ Gᶜ := by rw [setLIntegral_const,setLIntegral_const,one_mul]
    _ ≤ δ + η := add_le_add ((mul_le_mul' le_rfl (prob_le_one : μ G ≤ 1)).trans_eq (mul_one δ)) hBad

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- If the ambient entrance marginals converge weakly to the anchor and
the strict-start kernel has uniform short-time control near it, the
actual restart mixtures have uniform vanishing exit bounds. -/
theorem exists_uniform_restart_exit_bound_of_weak_concentration
    [MeasurableSpace A] [BorelSpace A]
    (κ : Kernel S C(ℝ≥0,E)) [IsMarkovKernel κ]
    (ν : ℝ≥0 → Measure S) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (start : S → A) (hStart : Measurable start)
    (read : C(E,A)) (z : A)
    (ρ : ℝ≥0 → ProbabilityMeasure A)
    (hρ : ∀ t > 0, (ρ t : Measure A) = (ν t).map start)
    (hConc : Tendsto ρ (𝓝[Ioi 0] 0) (𝓝 (diracProba z)))
    (hStrict : ∀ ε > 0, ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ ∃ T : ℝ≥0, 0 < T ∧
        ∀ q : S, dist (start q) z < r → κ q (elapsedExit read z ε T) ≤ δ)
    (a : ℕ → ℝ≥0) (hPos : ∀ n, 0 < a n) (hLim : Tendsto a atTop (𝓝 0)) :
    ∀ ε > 0, ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧
      ∀ n m : ℕ, n ≤ m →
        ((ν (a m)).bind κ) (elapsedExit read z ε (a n-a m)) ≤ b n := by
  intro ε hε
  let b (n : ℕ) := ⨆ m : {m : ℕ // n ≤ m},
    ((ν (a m.val)).bind κ) (elapsedExit read z ε (a n-a m.val))
  refine ⟨b,?_,fun n m hn => le_iSup (fun k : {k : ℕ // n ≤ k} =>
    ((ν (a k.val)).bind κ) (elapsedExit read z ε (a n-a k.val))) ⟨m,hn⟩⟩
  have haPos : Tendsto a atTop (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLim,Eventually.of_forall hPos⟩
  apply tendsto_order.mpr
  refine ⟨fun q hq => (not_lt_zero hq).elim,?_⟩
  intro δ hδ
  obtain ⟨d,hd,hdδ⟩ := exists_between hδ
  have hHalf : 0 < d/2 := ENNReal.div_pos hd.ne' ENNReal.ofNat_ne_top
  obtain ⟨r,hr,T,hT,hGood⟩ := hStrict ε hε (d/2) hHalf
  let G := start ⁻¹' Metric.ball z r
  let D := (Metric.ball z r)ᶜ
  have hD : IsClosed D := Metric.isOpen_ball.isClosed_compl
  have hG : MeasurableSet G := hStart Metric.isOpen_ball.measurableSet
  have hAt : ((diracProba z : ProbabilityMeasure A) : Measure A) D = 0 := by
    change Measure.dirac z D = 0
    have hz : z ∉ D := by
      change ¬ z ∉ Metric.ball z r
      exact not_not_intro (Metric.mem_ball_self hr)
    rw [Measure.dirac_apply' _ hD.measurableSet,indicator_of_notMem hz]
  have hMass : Tendsto (fun m => (ρ (a m) : Measure A) D) atTop (𝓝 0) := by
    apply tendsto_of_le_liminf_of_limsup_le zero_le
    exact (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hConc.comp haPos) hD).trans_eq hAt
  have hClose : ∀ᶠ m in atTop, ν (a m) Gᶜ ≤ d/2 := by
    filter_upwards [hMass.eventually (Iic_mem_nhds hHalf)] with m hm
    rw [hρ _ (hPos m), Measure.map_apply hStart hD.measurableSet] at hm
    exact hm
  obtain ⟨M,hM⟩ := eventually_atTop.mp hClose
  filter_upwards [eventually_ge_atTop M,hLim.eventually (Iic_mem_nhds hT)] with n hn hN
  have hb : b n ≤ d := by
    apply iSup_le
    intro m
    have : IsProbabilityMeasure (ν (a m.val)) := hν _ (hPos _)
    have hs : a n-a m.val ≤ T := tsub_le_self.trans hN
    have hh := elapsedExit_mixture_le_add κ (ν (a m.val)) read z ε hs hG
      (fun q hq => hGood q hq) (hM m.val (hn.trans m.property))
    exact hh.trans_eq (ENNReal.add_halves d)
  exact hb.trans_lt hdδ

/-- The actual continuous positive-time path has a common-start limit
when its strict-start path kernel is uniformly localized near the
anchor and its normalized marginals concentrate weakly there. -/
theorem ae_tendsto_zero_of_weak_concentration_and_kernel_exit
    [MeasurableSpace A] [BorelSpace A]
    (P : Measure C(PositiveTime,E))
    (κ : Kernel S C(ℝ≥0,E)) [IsMarkovKernel κ]
    (ν : ℝ≥0 → Measure S) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (start : S → A) (hStart : Measurable start)
    (read : C(E,A)) (z : A)
    (ρ : ℝ≥0 → ProbabilityMeasure A)
    (hρ : ∀ t > 0, (ρ t : Measure A) = (ν t).map start)
    (hConc : Tendsto ρ (𝓝[Ioi 0] 0) (𝓝 (diracProba z)))
    (hStrict : ∀ ε > 0, ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ ∃ T : ℝ≥0, 0 < T ∧
        ∀ q : S, dist (start q) z < r → κ q (elapsedExit read z ε T) ≤ δ)
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0))
    (hTail : ∀ n, P.map (restrict ⟨a n,hPos n⟩) = (ν (a n)).bind κ) :
    ∀ᵐ (p : C(PositiveTime,E)) ∂P, Tendsto (read ∘ p) zeroGerm (𝓝 z) :=
  ae_tendsto_zero_of_uniform_restart_exit P _ a hAnti hPos hLim hTail read z
    (exists_uniform_restart_exit_bound_of_weak_concentration κ ν hν start hStart read z
      ρ hρ hConc hStrict a hPos hLim)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
