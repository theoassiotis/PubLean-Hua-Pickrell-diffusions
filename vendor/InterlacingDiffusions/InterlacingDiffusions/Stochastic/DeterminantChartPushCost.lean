module

public import InterlacingDiffusions.Stochastic.LowerDiscountWeight
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartLowerChart
public import InterlacingDiffusions.Analysis.EvaluationDeterminantC2Chart

/-! A measurable physical majorant of the tilted unit-noise contact
generator. The singular terms are exactly the lower determinant
logarithmic derivatives and adjacent physical inverse gaps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {n : ℕ}

/-- Physical noise on a compact chart, continuously continued by clamping. -/
def compactChartNoise (a : ℝ → ℝ) (l u : ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (2*a (max l (min x u)))

theorem compactChartNoise_eq {a : ℝ → ℝ} {l u x : ℝ} (hx : x ∈ Icc l u) :
    compactChartNoise a l u x = Real.sqrt (2*a x) := by
  rw [compactChartNoise,min_eq_left hx.2,max_eq_right hx.1]

theorem continuous_compactChartNoise {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {l u : ℝ} (hlu : l ≤ u) (hSeg : Icc l u ⊆ I) :
    Continuous (compactChartNoise a l u) := by
  apply Real.continuous_sqrt.comp
  apply Continuous.mul continuous_const
  exact R.diffusion.continuousOn.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    (fun x => hSeg ⟨le_max_left _ _,max_le hlu (min_le_right _ _)⟩)

/-- The lower drift correction in Lamperti coordinates. -/
def compactChartLowerLogShift (a : ℝ → ℝ) (l u : ℝ)
    (H : (Fin (n+1) → ℝ) → ℝ) (i : Fin (n+1)) (y : Fin (n+1) → ℝ) : ℝ :=
  compactChartNoise a l u (y i)*(vectorPartial H i y / H y)

/-- A single majorant works for each interior coordinate, with a
fixed base-drift cap and the finite sums of the actual lower terms. -/
def physicalChartPushCost (a : ℝ → ℝ) (l u : ℝ) (H : (Fin (n+1) → ℝ) → ℝ)
    (D K : ℝ≥0) (y : Fin (n+1) → ℝ) : ℝ :=
  (D : ℝ) + (∑ j, |compactChartLowerLogShift a l u H j y|) +
    3*(K : ℝ)*(∑ j : Fin n, |(y j.succ-y j.castSucc)⁻¹|)

theorem physicalChartPushCost_nonneg (a : ℝ → ℝ) (l u : ℝ)
    (H : (Fin (n+1) → ℝ) → ℝ) (D K : ℝ≥0) (y : Fin (n+1) → ℝ) :
    0 ≤ physicalChartPushCost a l u H D K y := by
  unfold physicalChartPushCost
  positivity

theorem measurable_physicalChartPushCost {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {l u : ℝ} (hlu : l ≤ u) (hSeg : Icc l u ⊆ I)
    (H : (Fin (n+1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H) (D K : ℝ≥0) :
    Measurable (physicalChartPushCost a l u H D K) := by
  have hLog (i : Fin (n+1)) : Measurable (fun y => |compactChartLowerLogShift a l u H i y|) := by
    apply continuous_abs.measurable.comp
    exact ((continuous_compactChartNoise R hlu hSeg).measurable.comp (measurable_pi_apply i)).mul
      ((vectorPartial_continuous H hH i).measurable.div hH.continuous.measurable)
  have hGap (j : Fin n) : Measurable (fun (y : Fin (n+1) → ℝ) => |(y j.succ-y j.castSucc)⁻¹|) :=
    continuous_abs.measurable.comp (((measurable_pi_apply j.succ).sub (measurable_pi_apply j.castSucc)).inv)
  exact (measurable_const.add (Finset.measurable_sum _ fun i _ => hLog i)).add
    ((Finset.measurable_sum _ fun j _ => hGap j).const_mul _)

/-- A C² representative agrees with the literal determinant log shift
where it has the same local jets. -/
theorem compactChartLowerLogShift_eq_det {a : ℝ → ℝ} {l u : ℝ}
    {H : (Fin (n+1) → ℝ) → ℝ} (hH : ContDiff ℝ 2 H)
    (g : Fin (n+1) → ℝ → ℝ) (y : Fin (n+1) → ℝ)
    (hEq : H =ᶠ[𝓝 y] evaluationDeterminant g) (i : Fin (n+1)) (hy : y i ∈ Icc l u) :
    compactChartLowerLogShift a l u H i y =
      Real.sqrt (2*a (y i))*(deriv (fun r => evaluationDeterminant g (Function.update y i r)) (y i) /
        evaluationDeterminant g y) := by
  have he : ContinuousAt (Function.update y i) (y i) := (contDiff_update 2 y i : ContDiff ℝ 2 (Function.update y i)).continuous.continuousAt
  have ht : Tendsto (Function.update y i) (𝓝 (y i)) (𝓝 y) := by
    simpa only [ContinuousAt,Function.update_eq_self] using he
  have ht' := ht.eventually hEq
  have hJet : deriv (fun r => H (Function.update y i r)) (y i) =
      deriv (fun r => evaluationDeterminant g (Function.update y i r)) (y i) :=
    (show (fun r => H (Function.update y i r)) =ᶠ[𝓝 (y i)]
      fun r => evaluationDeterminant g (Function.update y i r) from ht').deriv_eq
  rw [compactChartLowerLogShift,compactChartNoise_eq hy,hEq.self_of_nhds,
    vectorPartial_eq_deriv_update _ (hH.differentiable (by norm_num)),hJet]

/-- The exact local interval cost for adjacent walls is bounded by the
fixed physical majorant. This estimate is independent of the auxiliary
gap and regulator cutoffs. -/
theorem intervalChartCost_le_physicalChartPushCost
    {a : ℝ → ℝ} {c l u : ℝ}
    (H : (Fin (n+1) → ℝ) → ℝ) (D K : ℝ≥0)
    (y : Fin (n+1) → ℝ) (hStrict : StrictMono y)
    (j : Fin n) (βx βl βr : ℝ)
    (hDrift : |βx|+|βl|+|βr| ≤ (D : ℝ))
    (hGap : (scalarLampertiPrimitive a c (y j.succ)-scalarLampertiPrimitive a c (y j.castSucc))⁻¹ ≤
      (K : ℝ)*(y j.succ-y j.castSucc)⁻¹) :
    3/(scalarLampertiPrimitive a c (y j.succ)-scalarLampertiPrimitive a c (y j.castSucc)) +
      (|βl+compactChartLowerLogShift a l u H j.castSucc y|+|βx|+
        |βr+compactChartLowerLogShift a l u H j.succ y|) ≤ physicalChartPushCost a l u H D K y := by
  let L (i : Fin (n+1)) := |compactChartLowerLogShift a l u H i y|
  let gap (i : Fin n) := |(y i.succ-y i.castSucc)⁻¹|
  have hLog : L j.castSucc + L j.succ ≤ ∑ i, L i := by
    classical
    rw [← Finset.sum_pair (ne_of_lt j.castSucc_lt_succ)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intro i _ _; exact abs_nonneg _)
  have hGapSum : (y j.succ-y j.castSucc)⁻¹ ≤ ∑ i, gap i := by
    have ht := Finset.single_le_sum (f := gap) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    simpa only [gap,abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (hStrict.monotone j.castSucc_lt_succ.le)))] using ht
  have hGap' : 3/(scalarLampertiPrimitive a c (y j.succ)-scalarLampertiPrimitive a c (y j.castSucc)) ≤
      3*(K : ℝ)*(∑ i, gap i) := by
    rw [div_eq_mul_inv,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact hGap.trans (mul_le_mul_of_nonneg_left hGapSum K.coe_nonneg)
  have hLeft := abs_add_le βl (compactChartLowerLogShift a l u H j.castSucc y)
  have hRight := abs_add_le βr (compactChartLowerLogShift a l u H j.succ y)
  change |βl+compactChartLowerLogShift a l u H j.castSucc y| ≤ |βl|+L j.castSucc at hLeft
  change |βr+compactChartLowerLogShift a l u H j.succ y| ≤ |βr|+L j.succ at hRight
  change _ ≤ (D : ℝ) + ∑ i, L i + 3*(K : ℝ)*(∑ i, gap i)
  linarith only [hLeft,hRight,hLog,hDrift,hGap']

end InterlacingDiffusions.Stochastic
