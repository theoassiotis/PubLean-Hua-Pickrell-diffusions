module

public import InterlacingDiffusions.Stochastic.RandomInitialTwoLevelPrefixData
public import InterlacingDiffusions.Stochastic.ReflectedScalarAdaptedUnitPrefix
public import InterlacingDiffusions.Stochastic.C12CompactJoinedPrefix
public import InterlacingDiffusions.Analysis.ScalarLampertiInverse
public import InterlacingDiffusions.Reflection.StieltjesStopped

/-! The actual physical two-level equations on one compact prefix give
a unit-noise vector in the original joint filtration. Both increasing
pushes preserve their physical moving-wall contact support. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

/-- The original-coefficient equations on one fixed compact time prefix.
The clock need only bound this stage, and can be truncated independently
of the lifetime of the reflected process. -/
structure TwoLevelPhysicalPrefixData {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (XB : ι → ℝ≥0 → Ω → ℝ) (hXB : ∀ i, IsBrownianReal (XB i) P)
    (hXBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P)
    (YB : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hYB : ∀ i, IsBrownianReal (YB i) P)
    (hYBa : ∀ i, StronglyAdapted ℱ (YB i))
    (hindY : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (w : InterlacingWallIndices ι (Fin (n+1)))
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ))
    (pL pU : ℝ≥0 → Ω → ι → ℝ) where
  clock : Ω → ℝ≥0
  chartLower : ℝ
  chartUpper : ℝ
  ordered : chartLower ≤ chartUpper
  inside : Icc chartLower chartUpper ⊆ I
  lowerWall : ι → Ω → C(ℝ≥0,ℝ)
  upperWall : ι → Ω → C(ℝ≥0,ℝ)
  upperEquation : ∀ i, ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i)
    (fun x => Real.sqrt (2*a x)) b (lowerWall i) (upperWall i) (clock)
  upper_lowerPush_adapted : ∀ i, StronglyAdapted ℱ (fun t ω => (upperEquation i).lowerPush ω t)
  upper_upperPush_adapted : ∀ i, StronglyAdapted ℱ (fun t ω => (upperEquation i).upperPush ω t)
  lowerEquation : ∀ i, UnreflectedPrefixEquation P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    (fun x => Real.sqrt (2*a x)) (fun x => deriv a x-b x) (clock)
  upper_eq : ∀ᵐ ω ∂P, ∀ t, t ≤ clock ω → ∀ i,
    (upperEquation i).path t ω = (Z t ω).1 i ∧
      (upperEquation i).lowerPush ω t = pL t ω i ∧
      (upperEquation i).upperPush ω t = pU t ω i
  lower_eq : ∀ᵐ ω ∂P, ∀ t, t ≤ clock ω → ∀ i,
    (lowerEquation i).path t ω = (Z t ω).2 i
  upper_range : ∀ᵐ ω ∂P, ∀ t, t ≤ clock ω → ∀ i,
    (Z t ω).1 i ∈ Icc chartLower chartUpper
  lower_range : ∀ᵐ ω ∂P, ∀ t, t ≤ clock ω → ∀ i,
    (Z t ω).2 i ∈ Icc chartLower chartUpper
  lower_strict : ∀ᵐ ω ∂P, ∀ t, t ≤ clock ω → StrictMono (Z t ω).2
  incidence : ∀ᵐ ω ∂P, ∀ t, t ≤ clock ω →
    (∀ i k, w.lower i = some k → (Z t ω).2 k ≤ (Z t ω).1 i) ∧
      (∀ i k, w.upper i = some k → (Z t ω).1 i ≤ (Z t ω).2 k)
  contact_lower : ∀ᵐ ω ∂P, ∀ i,
    ∀ᵐ t ∂((upperEquation i).lowerPush ω).measure.restrict (Iic (clock ω)),
      ∃ k, w.lower i = some k ∧ (Z t ω).1 i = (Z t ω).2 k
  contact_upper : ∀ᵐ ω ∂P, ∀ i,
    ∀ᵐ t ∂((upperEquation i).upperPush ω).measure.restrict (Iic (clock ω)),
      ∃ k, w.upper i = some k ∧ (Z t ω).1 i = (Z t ω).2 k
section OrdinaryInterior

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → ι → ℝ} {τ : Ω → WithTop ℝ≥0}
  (C : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU τ)
  (j : ℕ)

/-- Read one stage of the original lifetime exhaustion as a fixed compact prefix. -/
def TwoLevelInteriorPrefixData.physicalStage :
    TwoLevelPhysicalPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU where
  clock := C.clock j
  chartLower := C.chart.lower j
  chartUpper := C.chart.upper j
  ordered := ((C.chart.lower_initial j).trans (C.chart.upper_initial j)).le
  inside := C.chart.inside j
  lowerWall := C.lowerWall j
  upperWall := C.upperWall j
  upperEquation := C.upperEquation j
  upper_lowerPush_adapted := C.upper_lowerPush_adapted j
  upper_upperPush_adapted := C.upper_upperPush_adapted j
  lowerEquation := C.lowerEquation j
  upper_eq := C.upper_eq.mono fun _ h => h j
  lower_eq := C.lower_eq.mono fun _ h => h j
  upper_range := C.upper_range.mono fun _ h => h j
  lower_range := C.lower_range.mono fun _ h => h j
  lower_strict := C.lower_strict.mono fun _ h => h j
  incidence := C.incidence.mono fun _ h => h j
  contact_lower := C.contact_lower.mono fun _ h => h j
  contact_upper := C.contact_upper.mono fun _ h => h j

end OrdinaryInterior

section FixedStage

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → ι → ℝ}
  (C : TwoLevelPhysicalPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU)

local notation "J" => (ι ⊕ Fin (n+1))
local notation "κ" => C.clock
local notation "φ" => scalarLampertiPrimitive a c
local notation "B" => Sum.elim XB YB

/-- The transformed joint paths use the same physical cutoff and Brownian
vector. The lower row has no regulators. The upper row's two regulators
both control their respective physical increments. -/
structure TwoLevelLampertiStageData where
  path : ℝ≥0 → Ω → J → ℝ
  drift : ℝ≥0 → Ω → J → ℝ
  lowerPush : J → Ω → StieltjesFunction ℝ≥0
  upperPush : J → Ω → StieltjesFunction ℝ≥0
  path_adapted : StronglyAdapted ℱ path
  path_continuous : ∀ ω, Continuous (fun t => path t ω)
  drift_adapted : StronglyAdapted ℱ drift
  drift_continuous : ∀ ω, Continuous (fun t => drift t ω)
  lower_adapted : ∀ i, StronglyAdapted ℱ (fun t ω => lowerPush i ω t)
  upper_adapted : ∀ i, StronglyAdapted ℱ (fun t ω => upperPush i ω t)
  lower_continuous : ∀ i ω, Continuous (lowerPush i ω)
  upper_continuous : ∀ i ω, Continuous (upperPush i ω)
  lower_zero : ∀ i ω, lowerPush i ω 0 = 0
  upper_zero : ∀ i ω, upperPush i ω 0 = 0
  lowerRow_pushes_zero : ∀ k ω, lowerPush (.inr k) ω = 0 ∧ upperPush (.inr k) ω = 0
  physical_path : ∀ᵐ ω ∂P, ∀ t ≤ κ ω,
    path t ω = Sum.elim (fun i => φ ((Z t ω).1 i)) (fun k => φ ((Z t ω).2 k))
  physical_drift : ∀ᵐ ω ∂P, ∀ t ≤ κ ω,
    drift t ω = Sum.elim (fun i => scalarDiffusionGenerator a b φ ((Z t ω).1 i))
      (fun k => scalarDiffusionGenerator a (fun z => deriv a z-b z) φ ((Z t ω).2 k))
  lower_strict : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, StrictMono (fun k => path t ω (.inr k))
  incidence : ∀ᵐ ω ∂P, ∀ t ≤ κ ω,
    (∀ i k, w.lower i = some k → path t ω (.inr k) ≤ path t ω (.inl i)) ∧
      (∀ i k, w.upper i = some k → path t ω (.inl i) ≤ path t ω (.inr k))
  contact_lower : ∀ᵐ ω ∂P, ∀ i,
    ∀ᵐ t ∂(lowerPush (.inl i) ω).measure.restrict (Iic (κ ω)),
      ∃ k, w.lower i = some k ∧ path t ω (.inl i) = path t ω (.inr k)
  contact_upper : ∀ᵐ ω ∂P, ∀ i,
    ∀ᵐ t ∂(upperPush (.inl i) ω).measure.restrict (Iic (κ ω)),
      ∃ k, w.upper i = some k ∧ path t ω (.inl i) = path t ω (.inr k)
  physical_push : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ i,
    lowerPush (.inl i) ω t = stieltjesPrimitive ((C.upperEquation i).lowerPush ω)
      (fun r => scalarLampertiSlope a ((Z r ω).1 i)) t ∧
    upperPush (.inl i) ω t = stieltjesPrimitive ((C.upperEquation i).upperPush ω)
      (fun r => scalarLampertiSlope a ((Z r ω).1 i)) t
  dominating_pushes : ∃ m > 0, ∀ᵐ ω ∂P, ∀ s t, s ≤ t → t ≤ κ ω → ∀ i,
    m*(pL t ω i-pL s ω i) ≤ lowerPush (.inl i) ω t-lowerPush (.inl i) ω s ∧
    m*(pU t ω i-pU s ω i) ≤ upperPush (.inl i) ω t-upperPush (.inl i) ω s
  equation : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ i,
    path t ω i-path 0 ω i-(∫ r in Ioc (0 : ℝ) (t : ℝ), drift r.toNNReal ω i)-
      (lowerPush i ω t-upperPush i ω t)= B i t ω-B i 0 ω

variable [Fintype ι]

/-- Normalize an actual original compact stage to a single unit-noise vector.
All randomness and both physical components are those of the original stage. -/
theorem TwoLevelPhysicalPrefixData.exists_lampertiPrefixData
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    Nonempty (TwoLevelLampertiStageData C) := by
  let l := C.chartLower
  let u := C.chartUpper
  have hlu : l ≤ u := C.ordered
  have hSeg : Icc l u ⊆ I := C.inside
  let SX := C.upperEquation
  let SY := fun i => (C.lowerEquation i).toReflectedSelf
  have hXraw (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, (SX i).path t ω ∈ Icc l u := by
    filter_upwards [C.upper_eq,C.upper_range] with ω he hr t ht
    rw [(he t ht i).1]
    exact hr t ht i
  have hYraw (k : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, (SY k).path t ω ∈ Icc l u := by
    filter_upwards [C.lower_eq,C.lower_range] with ω he hr t ht
    change (C.lowerEquation k).path t ω ∈ Icc l u
    rw [he t ht k]
    exact hr t ht k
  let X (i : ι) := ((SX i).exists_scalarLampertiPrefixData R hc hlu hSeg hNull (hXraw i)
    (C.upper_lowerPush_adapted i) (C.upper_upperPush_adapted i)).some
  let Y (k : Fin (n+1)) := ((SY k).exists_scalarLampertiPrefixData R.dual hc hlu hSeg hNull (hYraw k)
    (by intro t; exact stronglyMeasurable_const) (by intro t; exact stronglyMeasurable_const)).some
  let V (t : ℝ≥0) (ω : Ω) : J → ℝ := Sum.elim (fun i => (X i).path t ω) (fun k => (Y k).path t ω)
  let β (t : ℝ≥0) (ω : Ω) : J → ℝ := Sum.elim (fun i => (X i).drift t ω) (fun k => (Y k).drift t ω)
  let L : J → Ω → StieltjesFunction ℝ≥0 := Sum.elim (fun i => (X i).lowerPush) (fun _ _ => 0)
  let U : J → Ω → StieltjesFunction ℝ≥0 := Sum.elim (fun i => (X i).upperPush) (fun _ _ => 0)
  have hV : ∀ᵐ ω ∂P, ∀ t ≤ κ ω,
      V t ω = Sum.elim (fun i => φ ((Z t ω).1 i)) (fun k => φ ((Z t ω).2 k)) := by
    filter_upwards [ae_all_iff.mpr fun i => (X i).physical_path,
      ae_all_iff.mpr fun k => (Y k).physical_path,C.upper_eq,C.lower_eq] with ω hx hy heX heY t ht
    funext i
    cases i with
    | inl i =>
      change (X i).path t ω = _
      exact (hx i t ht).trans (congrArg φ (heX t ht i).1)
    | inr k =>
      change (Y k).path t ω = _
      rw [hy k t ht]
      exact congrArg φ (heY t ht k)
  refine ⟨{
    path := V
    drift := β
    lowerPush := L
    upperPush := U
    path_adapted := ?_
    path_continuous := ?_
    drift_adapted := ?_
    drift_continuous := ?_
    lower_adapted := ?_
    upper_adapted := ?_
    lower_continuous := ?_
    upper_continuous := ?_
    lower_zero := ?_
    upper_zero := ?_
    lowerRow_pushes_zero := fun _ _ => ⟨rfl,rfl⟩
    physical_path := hV
    physical_drift := ?_
    lower_strict := ?_
    incidence := ?_
    contact_lower := ?_
    contact_upper := ?_
    physical_push := ?_
    dominating_pushes := ?_
    equation := ?_
  }⟩
  · intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    exact Measurable.of_eval fun i => by
      cases i with
      | inl i => exact ((X i).path_adapted t).measurable
      | inr k => exact ((Y k).path_adapted t).measurable
  · intro ω
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (X i).path_continuous ω
    | inr i => exact (Y i).path_continuous ω
  · intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    exact Measurable.of_eval fun i => by
      cases i with
      | inl i => exact ((X i).drift_adapted t).measurable
      | inr k => exact ((Y k).drift_adapted t).measurable
  · intro ω
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (X i).drift_continuous ω
    | inr i => exact (Y i).drift_continuous ω
  · intro i
    cases i with
    | inl i => exact (X i).lower_adapted
    | inr i => exact fun t => stronglyMeasurable_const
  · intro i
    cases i with
    | inl i => exact (X i).upper_adapted
    | inr i => exact fun t => stronglyMeasurable_const
  · intro i ω
    cases i with
    | inl i => exact (X i).lower_continuous ω
    | inr i =>
      change Continuous (fun t : ℝ≥0 => (0 : StieltjesFunction ℝ≥0) t)
      simp only [StieltjesFunction.zero_apply,continuous_const]
  · intro i ω
    cases i with
    | inl i => exact (X i).upper_continuous ω
    | inr i =>
      change Continuous (fun t : ℝ≥0 => (0 : StieltjesFunction ℝ≥0) t)
      simp only [StieltjesFunction.zero_apply,continuous_const]
  · intro i ω
    cases i with
    | inl i => exact (X i).lower_zero ω
    | inr i => exact StieltjesFunction.zero_apply _
  · intro i ω
    cases i with
    | inl i => exact (X i).upper_zero ω
    | inr i => exact StieltjesFunction.zero_apply _
  · filter_upwards [ae_all_iff.mpr fun i => (X i).physical_drift,
      ae_all_iff.mpr fun k => (Y k).physical_drift,C.upper_eq,C.lower_eq] with ω hx hy heX heY t ht
    funext i
    cases i with
    | inl i =>
      change (X i).drift t ω = _
      exact (hx i t ht).trans
        (congrArg (scalarDiffusionGenerator a b φ) (heX t ht i).1)
    | inr k =>
      change (Y k).drift t ω = _
      rw [hy k t ht]
      exact congrArg (scalarDiffusionGenerator a (fun z => deriv a z-b z) φ) (heY t ht k)
  · filter_upwards [hV,C.lower_range,C.lower_strict] with ω hv hr hs t ht k k' hkk'
    simp only [hv t ht,Sum.elim_inr]
    exact (R.lampertiPrimitive_strictMonoOn hc) (hSeg (hr t ht k)) (hSeg (hr t ht k'))
      (hs t ht hkk')
  · filter_upwards [hV,C.upper_range,C.lower_range,C.incidence] with ω hv hrX hrY hi t ht
    rw [hv t ht]
    exact ⟨fun i k h => (R.lampertiPrimitive_strictMonoOn hc).monotoneOn
      (hSeg (hrY t ht k)) (hSeg (hrX t ht i)) ((hi t ht).1 i k h),
      fun i k h => (R.lampertiPrimitive_strictMonoOn hc).monotoneOn
        (hSeg (hrX t ht i)) (hSeg (hrY t ht k)) ((hi t ht).2 i k h)⟩
  · filter_upwards [hV,C.contact_lower,ae_all_iff.mpr fun i => (X i).lower_ac] with ω hv hh ha i
    have h := ((ha i).restrict (Iic (κ ω))).ae_le (hh i)
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t hh' ht
    obtain ⟨k,hk,he⟩ := hh'
    exact ⟨k,hk,by rw [hv t ht]; exact congrArg φ he⟩
  · filter_upwards [hV,C.contact_upper,ae_all_iff.mpr fun i => (X i).upper_ac] with ω hv hh ha i
    have h := ((ha i).restrict (Iic (κ ω))).ae_le (hh i)
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t hh' ht
    obtain ⟨k,hk,he⟩ := hh'
    exact ⟨k,hk,by rw [hv t ht]; exact congrArg φ he⟩
  · filter_upwards [C.upper_eq,ae_all_iff.mpr fun i => (X i).physical_push] with ω he hK t ht i
    have convertWeight (k : StieltjesFunction ℝ≥0) :
        stieltjesPrimitive k (fun r => scalarLampertiSlope a ((SX i).path r ω)) t =
          stieltjesPrimitive k (fun r => scalarLampertiSlope a ((Z r ω).1 i)) t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      exact congrArg (scalarLampertiSlope a) (he r (hr.2.trans ht) i).1
    exact ⟨(hK i t ht).1.trans (convertWeight _),(hK i t ht).2.trans (convertWeight _)⟩
  · obtain ⟨m,hm,hmb⟩ := R.exists_lampertiSlope_lower_bound hlu hSeg
    refine ⟨m,hm,?_⟩
    filter_upwards [C.upper_eq,ae_all_iff.mpr hXraw,ae_all_iff.mpr fun i => (SX i).continuous_path,
      ae_all_iff.mpr fun i => (X i).physical_push] with ω he hr hC hK s t hst ht i
    have hcont : ContinuousOn (fun r => scalarLampertiSlope a ((SX i).path r ω)) (Icc 0 t) :=
      (R.lampertiSlope_contDiffOn.continuousOn.mono hSeg).comp (hC i).continuousOn
        (fun r h => hr i r (h.2.trans ht))
    have compare (k : StieltjesFunction ℝ≥0) := stieltjesPrimitive_increment_ge_of_weight_lower k
      hst hcont (fun r h => hmb _ (hr i r (h.2.trans ht)))
    change m * (pL t ω i-pL s ω i) ≤ (X i).lowerPush ω t-(X i).lowerPush ω s ∧
      m * (pU t ω i-pU s ω i) ≤ (X i).upperPush ω t-(X i).upperPush ω s
    constructor
    · rw [(hK i t ht).1,(hK i s (hst.trans ht)).1,← (he t ht i).2.1,← (he s (hst.trans ht) i).2.1]
      exact compare ((SX i).lowerPush ω)
    · rw [(hK i t ht).2,(hK i s (hst.trans ht)).2,← (he t ht i).2.2,← (he s (hst.trans ht) i).2.2]
      exact compare ((SX i).upperPush ω)
  · filter_upwards [ae_all_iff.mpr fun i => (X i).equation,ae_all_iff.mpr fun k => (Y k).equation,
      ae_all_iff.mpr fun k => (Y k).physical_push] with ω hx hy hK t ht i
    cases i with
    | inl i => exact hx i t ht
    | inr k =>
      have h := hy k t ht
      have h0 := hK k t ht
      change (Y k).lowerPush ω t = stieltjesPrimitive 0 _ t ∧
        (Y k).upperPush ω t = stieltjesPrimitive 0 _ t at h0
      simp only [StieltjesFunction.measure_zero,stieltjesPrimitive,Measure.restrict_zero,integral_zero_measure] at h0
      simpa only [V,β,L,U,Sum.elim_inr,StieltjesFunction.zero_apply,h0.1,h0.2] using h

end FixedStage

section OrdinaryInterior

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → ι → ℝ} {τ : Ω → WithTop ℝ≥0}
  (C : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU τ)
  (j : ℕ)

/-- The Lamperti stage on the indicated original lifetime-exhaustion clock. -/
abbrev TwoLevelLampertiPrefixData := TwoLevelLampertiStageData (C.physicalStage j)

/-- Normalize an actual original compact stage to a single unit-noise vector. -/
theorem TwoLevelInteriorPrefixData.exists_lampertiPrefixData [Fintype ι]
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    Nonempty (TwoLevelLampertiPrefixData C j) :=
  (C.physicalStage j).exists_lampertiPrefixData R hc hNull

end OrdinaryInterior

end InterlacingDiffusions.Stochastic
