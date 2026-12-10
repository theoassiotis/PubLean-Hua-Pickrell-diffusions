module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedCompactStage
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedGap

/-! Compact mixed clocks for a random initial lower row. The initial
gap scale is read at time zero and the right cap tends to the physical
absorbing endpoint. No left exit or upper-row exit enters the clock. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}

/-- A compact lower right cap increasing from the fixed initial upper
bound (c) to the physical absorbing endpoint (u). -/
def rightCap (c u : ℝ) (j : ℕ) : ℝ := u - (u-c) * (1 / ((j : ℝ)+1))

theorem rightCap_lt {c u : ℝ} (hc : c < u) (j : ℕ) : rightCap c u j < u := by
  unfold rightCap
  exact sub_lt_self _ (mul_pos (sub_pos.mpr hc) (one_div_pos.mpr (by positivity)))

theorem rightCap_monotone {c u : ℝ} (hc : c ≤ u) : Monotone (rightCap c u) := by
  intro j k hjk
  unfold rightCap
  have h : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hden : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hInv := one_div_le_one_div_of_le hden (add_le_add_left h 1)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hInv (sub_nonneg.mpr hc)) _

theorem le_rightCap {c u : ℝ} (hc : c ≤ u) (j : ℕ) : c ≤ rightCap c u j := by
  simpa [rightCap] using rightCap_monotone hc (Nat.zero_le j)

theorem rightCap_tendsto (c u : ℝ) : Tendsto (rightCap c u) atTop (𝓝 u) := by
  change Tendsto (fun j : ℕ => u-(u-c)*(1/((j:ℝ)+1))) atTop (𝓝 u)
  simpa only [mul_zero,sub_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (u-c) |>.const_sub u

variable (raw : ℕ → ℝ≥0 → Ω → Fin (n+1) → ℝ) (y : Ω → Fin (n+1) → ℝ)
  (c u : ℝ)

/-- The simultaneous lower spatial cutoff ignores the reflecting left
wall. -/
def rightSensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => rightCap c u j - raw j t ω i)

/-- The lower-only compact sensor uses both the right absorbing
exhaustion and the sample's original strict gap. -/
def sensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (rightSensor raw c u j t ω)
    (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter y j) (raw j) t ω)

def clock (j : ℕ) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime (sensor raw y c u j) (scalarInteriorHorizon j) ω

theorem clock_le_horizon (j : ℕ) (ω : Ω) : clock raw y c u j ω ≤ scalarInteriorHorizon j :=
  boundedClosedExitTime_le _ _ _

theorem sensor_continuous (hYc : ∀ j ω, Continuous (raw j · ω)) (j : ℕ) (ω : Ω) :
    Continuous (sensor raw y c u j · ω) := by
  apply Continuous.min
  · apply Continuous.finset_inf'_apply
    intro i _
    exact continuous_const.sub ((continuous_apply i).comp (hYc j ω))
  · exact RandomInitialWalls.gapSensor_continuous _ _ (hYc j ω)

theorem sensor_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (hYa : ∀ j, StronglyAdapted ℱ (raw j)) (hyM : Measurable[ℱ 0] y) (j : ℕ) :
    StronglyAdapted ℱ (sensor raw y c u j) := by
  have hR : Continuous (fun z : Fin (n+1) → ℝ =>
      Finset.univ.inf' Finset.univ_nonempty (fun i => rightCap c u j-z i)) := by
    apply Continuous.finset_inf'_apply
    intro i _
    exact continuous_const.sub (continuous_apply i)
  exact fun t => (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((hR.comp_stronglyMeasurable (hYa j t)).prodMk
      (RandomInitialWalls.gapSensor_adapted ℱ _ (@RandomInitialWalls.measurable_gapParameter Ω (ℱ 0) n y hyM j)
        (raw j) (hYa j) t))

theorem clock_isStoppingTime (ℱ : Filtration ℝ≥0 mΩ)
    (hYa : ∀ j, StronglyAdapted ℱ (raw j)) (hyM : Measurable[ℱ 0] y)
    (hYc : ∀ j ω, Continuous (raw j · ω)) (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (clock raw y c u j ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _ (sensor_adapted raw y c u ℱ hYa hyM j)
    (sensor_continuous raw y c u hYc j) (scalarInteriorHorizon j)

theorem sensor_pos_initial (hCu : c ≤ u) (hI : ∀ j ω, raw j 0 ω = y ω)
    (hY : ∀ ω, StrictMono (y ω)) (hCut : ∀ ω i, y ω i < c) (j : ℕ) (ω : Ω) :
    0 < sensor raw y c u j 0 ω := by
  have hGap := RandomInitialWalls.gapSensor_initial (RandomInitialWalls.gapParameter y j)
    (raw j) ω (RandomInitialWalls.gapParameter_pos (hY ω) j)
    (fun i => by rw [hI j ω]; exact RandomInitialWalls.two_mul_gapParameter_le_gap (hY ω) j i)
  unfold sensor rightSensor
  rw [hGap,hI j ω]
  exact lt_min (((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ =>
    sub_pos.mpr ((hCut ω i).trans_le (le_rightCap hCu j)))) zero_lt_one

theorem clock_pos (hCu : c ≤ u) (hI : ∀ j ω, raw j 0 ω = y ω)
    (hY : ∀ ω, StrictMono (y ω)) (hCut : ∀ ω i, y ω i < c)
    (hYc : ∀ j ω, Continuous (raw j · ω)) (j : ℕ) (ω : Ω) :
    0 < clock raw y c u j ω :=
  boundedClosedExitTime_pos_of_positive_initial _ _ _ (sensor_continuous raw y c u hYc j ω)
    (sensor_pos_initial raw y c u hCu hI hY hCut j ω) (scalarInteriorHorizon_pos j)

theorem raw_before_clock (hCu : c ≤ u) (hI : ∀ j ω, raw j 0 ω = y ω)
    (hY : ∀ ω, StrictMono (y ω)) (hCut : ∀ ω i, y ω i < c)
    (hYc : ∀ j ω, Continuous (raw j · ω)) (j : ℕ) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ clock raw y c u j ω) :
    StrictMono (raw j t ω) ∧ ∀ i, raw j t ω i ≤ rightCap c u j := by
  have h := closedExit_sensor_nonneg_through (sensor raw y c u j) (scalarInteriorHorizon j) ω
    (sensor_continuous raw y c u hYc j ω) (sensor_pos_initial raw y c u hCu hI hY hCut j ω).le t ht
  refine ⟨RandomInitialWalls.strictMono_of_nonneg_gapSensor
    (RandomInitialWalls.gapParameter_pos (hY ω) j) (le_min_iff.mp h).2,fun i => ?_⟩
  have hR : 0 ≤ rightSensor raw c u j t ω := (le_min_iff.mp h).1
  exact sub_nonneg.mp (hR.trans (Finset.inf'_le _ (Finset.mem_univ i)))

def walls (j : ℕ) (t : ℝ≥0) (ω : Ω) : Fin (n+1) → ℝ :=
  raw j (min t (clock raw y c u j ω)) ω

theorem walls_eq_raw (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ clock raw y c u j ω) :
    walls raw y c u j t ω = raw j t ω := by rw [walls,min_eq_left ht]

theorem walls_initial (hI : ∀ j ω, raw j 0 ω = y ω) (j : ℕ) (ω : Ω) :
    walls raw y c u j 0 ω = y ω := by rw [walls,zero_min,hI]

theorem walls_continuous (hYc : ∀ j ω, Continuous (raw j · ω)) (j : ℕ) (ω : Ω) :
    Continuous (walls raw y c u j · ω) :=
  (hYc j ω).comp (continuous_id.min continuous_const)

theorem walls_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (hYa : ∀ j, StronglyAdapted ℱ (raw j)) (hyM : Measurable[ℱ 0] y)
    (hYc : ∀ j ω, Continuous (raw j · ω)) (j : ℕ) : StronglyAdapted ℱ (walls raw y c u j) := by
  have he : stoppedProcess (raw j) (fun ω => (clock raw y c u j ω : WithTop ℝ≥0)) =
      walls raw y c u j := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  rw [← he]
  exact (hYa j).stoppedProcess (hYc j) (clock_isStoppingTime raw y c u ℱ hYa hyM hYc j)

def wallPath (hYc : ∀ j ω, Continuous (raw j · ω)) (j : ℕ) (i : Fin (n+1))
    (ω : Ω) : C(ℝ≥0,ℝ) :=
  ⟨fun t => walls raw y c u j t ω i,(continuous_apply i).comp (walls_continuous raw y c u hYc j ω)⟩

theorem wallPath_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (hYa : ∀ j, StronglyAdapted ℱ (raw j)) (hyM : Measurable[ℱ 0] y)
    (hYc : ∀ j ω, Continuous (raw j · ω)) (j : ℕ) (i : Fin (n+1)) :
    Adapted ℱ (fun t ω => wallPath raw y c u hYc j i ω t) :=
  fun t => ((continuous_apply i).comp_stronglyMeasurable (walls_adapted raw y c u ℱ hYa hyM hYc j t)).measurable

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage
