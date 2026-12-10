module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartClock
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Countably many compact interior charts cover every finite mixed
coincidence shape, while retaining one prescribed small upper chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

section UpperSensor
variable {m : ℕ} [NeZero m]
local notation "Row" => Fin m → ℝ
local notation "Pair" => Row × Row

/-- The upper-only chart does not constrain the detached first lower point. -/
def finiteMixedUpperChartSensor (r s : ℝ) : C(Pair,ℝ) :=
  (jointIntervalChartSensor (ι := Fin m) (κ := Fin m) r s).comp
    ⟨fun z => (z.1,z.1),continuous_fst.prodMk continuous_fst⟩

theorem finiteMixedUpperChartSensor_eq (r s : ℝ) :
    finiteMixedUpperChartSensor (m := m) r s =
      (jointIntervalChartSensor (ι := Fin m) (κ := Fin m) r s).comp
        ⟨fun z => (z.1,z.1),continuous_fst.prodMk continuous_fst⟩ := rfl

theorem finiteMixedUpperChartSensor_pos_iff (r s : ℝ) (z : Pair) :
    0 < finiteMixedUpperChartSensor r s z ↔ ∀ i, z.1 i ∈ Ioo r s := by
  change (0 < jointIntervalChartSensor r s (z.1,z.1)) ↔ _
  rw [jointIntervalChartSensor_pos_iff]
  exact and_self_iff

theorem finiteMixedUpperChartSensor_nonneg_iff (r s : ℝ) (z : Pair) :
    0 ≤ finiteMixedUpperChartSensor r s z ↔ ∀ i, z.1 i ∈ Icc r s := by
  change (0 ≤ jointIntervalChartSensor r s (z.1,z.1)) ↔ _
  rw [jointIntervalChartSensor_nonneg_iff]
  exact and_self_iff

/-- Canonical left compact endpoint; it decreases to the physical left end. -/
def finiteMixedCoincidenceChartLower (l r : ℝ) (j : ℕ) : ℝ :=
  l+(r-l)/((j : ℝ)+2)

/-- A right compact endpoint beyond the prescribed upper chart. -/
def finiteMixedCoincidenceChartUpper (s u : ℝ) : ℝ := (s+u)/2

/-- The small upper chart intersected with one compact joint chart. -/
def finiteMixedCoincidenceChartSensor (l u r s : ℝ) (j : ℕ) : C(Pair,ℝ) :=
  ⟨fun z => min (finiteMixedUpperChartSensor r s z)
      (jointIntervalChartSensor (finiteMixedCoincidenceChartLower l r j)
        (finiteMixedCoincidenceChartUpper s u) z),
    (finiteMixedUpperChartSensor r s).continuous.min
      (jointIntervalChartSensor _ _).continuous⟩

theorem finiteMixedCoincidenceChartSensor_eq (l u r s : ℝ) (j : ℕ) (z : Pair) :
    finiteMixedCoincidenceChartSensor l u r s j z =
      min (finiteMixedUpperChartSensor r s z)
        (jointIntervalChartSensor (finiteMixedCoincidenceChartLower l r j)
          (finiteMixedCoincidenceChartUpper s u) z) := rfl

theorem finiteMixedCoincidenceChartSensor_nonneg_bounds
    (l u r s : ℝ) (j : ℕ) (z : Pair)
    (hz : 0 ≤ finiteMixedCoincidenceChartSensor l u r s j z) :
    (∀ i, z.1 i ∈ Icc (finiteMixedCoincidenceChartLower l r j) (finiteMixedCoincidenceChartUpper s u)) ∧
      (∀ i, z.2 i ∈ Icc (finiteMixedCoincidenceChartLower l r j) (finiteMixedCoincidenceChartUpper s u)) := by
  exact (jointIntervalChartSensor_nonneg_iff _ _ z).mp ((le_min_iff.mp hz).2)

theorem finiteMixedCoincidenceChartSensor_pos_upper
    (l u r s : ℝ) (j : ℕ) (z : Pair)
    (hz : 0 < finiteMixedCoincidenceChartSensor l u r s j z) :
    0 < finiteMixedUpperChartSensor r s z := (lt_min_iff.mp hz).1

end UpperSensor

/-- Each canonical compact interval lies strictly inside the physical interval
and strictly contains the whole closed small upper chart. -/
theorem finiteMixedCoincidenceChart_bounds {l u r s x₀ : ℝ}
    (hx : x₀ ∈ Ioo r s) (hseg : Icc r s ⊆ Ioo l u) (j : ℕ) :
    l < finiteMixedCoincidenceChartLower l r j ∧
    finiteMixedCoincidenceChartLower l r j < r ∧
    s < finiteMixedCoincidenceChartUpper s u ∧
    finiteMixedCoincidenceChartUpper s u < u := by
  have hrs : r < s := hx.1.trans hx.2
  have hlr : l < r := (hseg (left_mem_Icc.mpr hrs.le)).1
  have hsu : s < u := (hseg (right_mem_Icc.mpr hrs.le)).2
  have hden : (1 : ℝ) < (j : ℝ)+2 := by have hj := Nat.cast_nonneg (α := ℝ) j; linarith
  have hdiv : 0 < (r-l)/((j : ℝ)+2) := div_pos (sub_pos.mpr hlr) (by positivity)
  have hdivlt : (r-l)/((j : ℝ)+2) < r-l := div_lt_self (sub_pos.mpr hlr) hden
  dsimp only [finiteMixedCoincidenceChartLower,finiteMixedCoincidenceChartUpper]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem finiteMixedCoincidenceChart_compact_subset {l u r s x₀ : ℝ}
    (hx : x₀ ∈ Ioo r s) (hseg : Icc r s ⊆ Ioo l u) (j : ℕ) :
    Icc (finiteMixedCoincidenceChartLower l r j) (finiteMixedCoincidenceChartUpper s u) ⊆ Ioo l u := by
  obtain ⟨hl,_,_,hu⟩ := finiteMixedCoincidenceChart_bounds hx hseg j
  exact fun z hz => ⟨hl.trans_le hz.1,hz.2.trans_lt hu⟩

theorem finiteMixedCoincidenceChart_contains_upper_chart {l u r s x₀ : ℝ}
    (hx : x₀ ∈ Ioo r s) (hseg : Icc r s ⊆ Ioo l u) (j : ℕ) :
    Icc r s ⊆ Ioo (finiteMixedCoincidenceChartLower l r j) (finiteMixedCoincidenceChartUpper s u) := by
  obtain ⟨_,hl,hu,_⟩ := finiteMixedCoincidenceChart_bounds hx hseg j
  exact fun z hz => ⟨hl.trans_le hz.1,hz.2.trans_lt hu⟩

theorem finiteMixedCoincidenceChartLower_tendsto (l r : ℝ) :
    Tendsto (finiteMixedCoincidenceChartLower l r) atTop (𝓝 l) := by
  have hd := (tendsto_const_div_atTop_nhds_zero_nat (r-l)).comp (tendsto_add_atTop_nat 2)
  have hc : Tendsto (fun _ : ℕ => l) atTop (𝓝 l) := tendsto_const_nhds
  change Tendsto (fun j : ℕ => l+(r-l)/((j : ℝ)+2)) atTop (𝓝 l)
  simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,add_zero] using hc.add hd

/-- Every allowed initial first lower point is inside some compact member.
The remaining lower positions and the upper row are exactly coincident. -/
theorem finiteMixedCoincidenceChart_initial_shape {n : ℕ} {l u r s x₀ z : ℝ}
    (hx : x₀ ∈ Ioo r s) (hseg : Icc r s ⊆ Ioo l u) (hz : z ∈ Ioo l x₀) :
    ∃ j : ℕ, 0 < finiteMixedCoincidenceChartSensor (m := n+2) l u r s j
      ((fun _ => x₀),Fin.cases z (fun _ => x₀)) := by
  have hev := (finiteMixedCoincidenceChartLower_tendsto l r).eventually (isOpen_Iio.mem_nhds hz.1)
  obtain ⟨j,hj⟩ := hev.exists
  refine ⟨j,lt_min_iff.mpr ⟨?_,?_⟩⟩
  · exact (finiteMixedUpperChartSensor_pos_iff r s _).mpr fun _ => hx
  · apply (jointIntervalChartSensor_pos_iff _ _ _).mpr
    have hx' := finiteMixedCoincidenceChart_contains_upper_chart hx hseg j (Ioo_subset_Icc_self hx)
    refine ⟨fun _ => hx',?_⟩
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact ⟨hj,hz.2.trans hx'.2⟩
    · exact hx'

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
