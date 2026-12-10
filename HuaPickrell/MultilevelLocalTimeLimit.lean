module

public import HuaPickrell.MultilevelLocalTime

/-! Passage from reciprocal integer widths to all positive widths at zero. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation

namespace HuaPickrell.ContactLocalTime

/-- Measurability of the exact rectangular window from an actual
jointly measurable continuous modification of the gap and bracket. -/
theorem aestronglyMeasurable_rightOccupation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (Z Q : Time → Ω → ℝ) (q : Ω → Time) (ε : ℝ)
    (hZm : ∀ t, StronglyMeasurable (Z t)) (hQm : ∀ t, StronglyMeasurable (Q t))
    (hZc : ∀ᵐ ω ∂μ, Continuous (fun t => Z t ω))
    (hQc : ∀ᵐ ω ∂μ, Continuous (fun t => Q t ω)) (hq : Measurable q) :
    AEStronglyMeasurable (rightOccupation Z Q q ε) μ := by
  classical
  obtain ⟨W, _, hWm, hW⟩ := exists_joint_measurable_continuous_modification Z hZm hZc
  obtain ⟨V, _, hVm, hV⟩ := exists_joint_measurable_continuous_modification Q hQm hQc
  let p (z : Ω × ℝ) : Time × Ω := (z.2.toNNReal, z.1)
  have hp : Measurable p := (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  have hm : Measurable (fun z : Ω × ℝ => W z.2.toNNReal z.1) := hWm.measurable.comp hp
  let U : Set (Ω × ℝ) := {z |
    (0 < z.2 ∧ z.2 ≤ (q z.1 : ℝ)) ∧ (0 ≤ W z.2.toNNReal z.1 ∧ W z.2.toNNReal z.1 < ε)}
  have hU : MeasurableSet U :=
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp (hq.comp measurable_fst)))).inter
      ((measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const))
  have hf : StronglyMeasurable (fun z : Ω × ℝ => V z.2.toNNReal z.1) := hVm.comp_measurable hp
  have hInt := (hf.indicator hU).integral_prod_right' (ν := volume)
  have he (ω : Ω) : (∫ r : ℝ, U.indicator (fun z => V z.2.toNNReal z.1) (ω,r)) =
      windowMass W V q ε ω := by
    have hu : (fun r : ℝ => U.indicator (fun z => V z.2.toNNReal z.1) (ω,r)) =
      (Ioc (0 : ℝ) (q ω : ℝ)).indicator (fun r =>
        if 0 ≤ W r.toNNReal ω ∧ W r.toNNReal ω < ε then V r.toNNReal ω else 0) := by
      funext r
      by_cases hr : r ∈ Ioc (0 : ℝ) (q ω : ℝ)
      · rw [indicator_of_mem hr]
        by_cases hw : 0 ≤ W r.toNNReal ω ∧ W r.toNNReal ω < ε
        · rw [ite_eq_left hw, indicator_of_mem (show (ω,r) ∈ U from ⟨hr,hw⟩)]
        · rw [ite_eq_right hw, indicator_of_notMem (show (ω,r) ∉ U from fun hh => hw hh.2)]
      · rw [indicator_of_notMem hr, indicator_of_notMem (show (ω,r) ∉ U from fun hh => hr hh.1)]
    rw [hu, integral_indicator measurableSet_Ioc]
    rfl
  have hMass : StronglyMeasurable (windowMass W V q ε) := by
    simpa only [he] using hInt
  have hDiv : StronglyMeasurable (rightOccupation W V q ε) := by
    change StronglyMeasurable (fun ω => windowMass W V q ε ω / ε)
    simp_rw [div_eq_mul_inv]
    exact hMass.mul (stronglyMeasurable_const : StronglyMeasurable (fun _ : Ω => ε⁻¹))
  apply hDiv.aestronglyMeasurable.congr
  filter_upwards [hW, hV] with ω hw hv
  simp only [rightOccupation, windowMass, hw, hv]

private theorem measure_const_mul_seq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (h : TendstoInMeasure μ f atTop L)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 1)) :
    TendstoInMeasure μ (fun n ω => u n * f n ω) atTop L := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).const_mul (u n))).mpr
  intro ns hns
  obtain ⟨ms, hms, hL⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, hL.mono fun ω hw => ?_⟩
  simpa only [one_mul, Function.comp_def] using (hu.comp (hns.comp hms).tendsto_atTop).mul hw

private theorem exists_width_le {ε : ℝ} (hε : 0 < ε) : ∃ n, width n ≤ ε :=
  ((width_tendsto.eventually (eventually_lt_nhds hε)).mono fun _ h => h.le).exists

private def widthIndex (ε : ℝ) : ℕ :=
  if hε : 0 < ε then Nat.find (exists_width_le hε) else 0

private theorem widthIndex_le {ε : ℝ} (hε : 0 < ε) : width (widthIndex ε) ≤ ε := by
  rw [widthIndex, dite_eq_left hε]
  exact Nat.find_spec (exists_width_le hε)

private theorem lt_width_of_lt_index {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : i < widthIndex ε) :
    ε < width i := by
  rw [widthIndex, dite_eq_left hε] at hi
  exact lt_of_not_ge (Nat.find_min (exists_width_le hε) hi)

private theorem width_antitone : Antitone width := by
  intro m n h
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

private theorem widthIndex_tendsto : Tendsto widthIndex (𝓝[>] (0 : ℝ)) atTop := by
  refine tendsto_atTop.mpr fun i => ?_
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < width i :=
    nhdsWithin_le_nhds (eventually_lt_nhds (width_pos i))
  filter_upwards [hpos, hlt] with ε hε hlt
  by_contra! hi
  exact not_lt_of_ge ((width_antitone hi.le).trans (widthIndex_le hε)) hlt

private theorem width_prev_tendsto : Tendsto (fun ε => widthIndex ε - 1) (𝓝[>] (0 : ℝ)) atTop := by
  refine tendsto_atTop.mpr fun i => ?_
  filter_upwards [(tendsto_atTop.mp widthIndex_tendsto (i+1))] with ε hε
  omega

private theorem width_next_ratio (n : ℕ) : width n / width (n + 1) = 1 + width n := by
  unfold width
  push_cast
  field_simp

private theorem windowMass_nonneg_mono {Ω : Type*} (Z Q : Time → Ω → ℝ) (q : Ω → Time)
    (ω : Ω) (hZ : Continuous (fun t => Z t ω)) (hQ : Continuous (fun t => Q t ω))
    (hQ₀ : ∀ t, 0 ≤ Q t ω) :
    (∀ ε, 0 ≤ windowMass Z Q q ε ω) ∧ Monotone fun ε => windowMass Z Q q ε ω := by
  refine ⟨fun ε => ?_, fun ε δ hle => ?_⟩
  · unfold windowMass
    exact setIntegral_nonneg measurableSet_Ioc (fun r _ => by split <;> simp [hQ₀])
  · unfold windowMass
    apply integral_mono
      (integrable_windowMass (q ω) ε hZ hQ) (integrable_windowMass (q ω) δ hZ hQ)
    intro r
    dsimp only
    by_cases h : 0 ≤ Z r.toNNReal ω ∧ Z r.toNNReal ω < ε
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.trans_le hle⟩]
    · rw [ite_eq_right h]
      split <;> simp [hQ₀]

private theorem rightOccupation_squeeze {Ω : Type*} (Z Q : Time → Ω → ℝ) (q : Ω → Time)
    (ω : Ω) (hZ : Continuous (fun t => Z t ω)) (hQ : Continuous (fun t => Q t ω))
    (hQ₀ : ∀ t, 0 ≤ Q t ω) (i : ℕ) (ε : ℝ)
    (hlo : width (i + 1) ≤ ε) (hhi : ε ≤ width i) :
    (1 + width i)⁻¹ * rightOccupation Z Q q (width (i + 1)) ω ≤ rightOccupation Z Q q ε ω ∧
    rightOccupation Z Q q ε ω ≤ (1 + width i) * rightOccupation Z Q q (width i) ω := by
  obtain ⟨h₀, hm⟩ := windowMass_nonneg_mono Z Q q ω hZ hQ hQ₀
  have hε := (width_pos (i + 1)).trans_le hlo
  unfold rightOccupation
  rw [← width_next_ratio, inv_div]
  constructor
  · calc
      _ = windowMass Z Q q (width (i + 1)) ω / width i := by field_simp [(width_pos (i + 1)).ne', (width_pos i).ne']
      _ ≤ windowMass Z Q q ε ω / width i := div_le_div_of_nonneg_right (hm hlo) (width_pos _).le
      _ ≤ _ := div_le_div_of_nonneg_left (h₀ _) hε hhi
  · calc
      _ ≤ windowMass Z Q q (width i) ω / ε := div_le_div_of_nonneg_right (hm hhi) hε.le
      _ ≤ windowMass Z Q q (width i) ω / width (i + 1) :=
        div_le_div_of_nonneg_left (h₀ _) (width_pos _) hlo
      _ = _ := by field_simp [(width_pos (i + 1)).ne', (width_pos i).ne']

/-- For continuous pathwise nonnegative quadratic variation, reciprocal-width
convergence of the one-sided window implies the usual limit as ε ↓ 0. -/
theorem rightOccupation_tendsto_of_width {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (Z Q : Time → Ω → ℝ) (q : Ω → Time) (L : Ω → ℝ)
    (hZ : ∀ᵐ ω ∂μ, Continuous (fun t => Z t ω))
    (hQ : ∀ᵐ ω ∂μ, Continuous (fun t => Q t ω))
    (hQ₀ : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ Q t ω)
    (hm : ∀ n, AEStronglyMeasurable (rightOccupation Z Q q (width n)) μ)
    (hL : TendstoInMeasure μ (fun n => rightOccupation Z Q q (width n)) atTop L) :
    TendstoInMeasure μ (rightOccupation Z Q q) (𝓝[>] (0 : ℝ)) L := by
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  rw [tendsto_iff_seq_tendsto]
  intro e he
  let k (n : ℕ) := widthIndex (e n) - 1
  have hk : Tendsto k atTop atTop := width_prev_tendsto.comp he
  have hks : Tendsto (fun n => k n + 1) atTop atTop :=
    tendsto_atTop.mpr fun i => (tendsto_atTop.mp hk i).mono fun _ hn => hn.trans (Nat.le_succ _)
  have hScale : Tendsto (fun n => 1 + width (k n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (width_tendsto.comp hk)
  have hInv : Tendsto (fun n => (1 + width (k n))⁻¹) atTop (𝓝 1) := by
    simpa using hScale.inv₀ one_ne_zero
  have hLo := measure_const_mul_seq (fun n => hm (k n + 1)) (hL.comp hks) hInv
  have hHi := measure_const_mul_seq (fun n => hm (k n)) (hL.comp hk) hScale
  have hε : ∀ᶠ n in atTop, e n ∈ Ioi (0 : ℝ) := he self_mem_nhdsWithin
  have hIndex : ∀ᶠ n in atTop, 1 ≤ widthIndex (e n) := (tendsto_atTop.mp (widthIndex_tendsto.comp he) 1)
  have hSand : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ,
      (1 + width (k n))⁻¹ * rightOccupation Z Q q (width (k n + 1)) ω ≤ rightOccupation Z Q q (e n) ω ∧
      rightOccupation Z Q q (e n) ω ≤ (1 + width (k n)) * rightOccupation Z Q q (width (k n)) ω := by
    filter_upwards [hε, hIndex] with n hn hi
    have heq : k n + 1 = widthIndex (e n) := by dsimp [k]; omega
    have hlt : k n < widthIndex (e n) := by omega
    have hlo : width (k n + 1) ≤ e n := heq ▸ widthIndex_le hn
    have hhi : e n ≤ width (k n) := (lt_width_of_lt_index hn hlt).le
    filter_upwards [hZ, hQ, hQ₀] with ω hZω hQω hQ₀ω
    exact rightOccupation_squeeze Z Q q ω hZω hQω hQ₀ω (k n) (e n) hlo hhi
  exact (tendstoInMeasure_iff_dist.mp (tendstoInMeasure_of_between hLo hHi
    (hSand.mono fun _ h => h.mono fun _ hs => hs.1)
    (hSand.mono fun _ h => h.mono fun _ hs => hs.2))) δ hδ

end HuaPickrell.ContactLocalTime
