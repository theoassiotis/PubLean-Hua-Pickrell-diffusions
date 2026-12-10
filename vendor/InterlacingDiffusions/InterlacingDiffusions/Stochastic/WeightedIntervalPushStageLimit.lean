module

public import InterlacingDiffusions.Stochastic.ActualTwoLevelChartStops
public import InterlacingDiffusions.Stochastic.IntervalPushExpectation

/-! Remove the original stage clock from a uniform physical-push bound.
The common physical chart and terminal survival are held fixed. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {n : ℕ}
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

local notation "Pair" => (ι → ℝ) × (Fin (n+1) → ℝ)

/-- Actual compact-stage bounds pass to the canonical exit from one fixed
physical chart. Before the observation horizon, no canonical path reader
or canonical exit needs to be adapted to the original filtration. -/
theorem TwoLevelInteriorPrefixData.integrable_chartPhysicalPushes_of_stage_bounds
    (Q : Measure Ω) (hQabs : Q ≪ P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (T : ℝ≥0) (hAlive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω)
    (sensor : C(Pair,ℝ)) (p : Ω → C(ℝ≥0,Pair))
    (hRead : ∀ᵐ ω ∂Q, ∀ t ≤ T, p ω t = Z t ω)
    (hInit : ∀ᵐ ω ∂P, 0 ≤ sensor (Z 0 ω))
    (i : ι) (M : ℝ)
    (hStage : ∀ (j : ℕ) (s : Ω → ℝ≥0),
      IsStoppingTime ℱ (fun ω => (s ω : WithTop ℝ≥0)) →
      (∀ ω, s ω ≤ C.clock j ω) → (∀ ω, s ω ≤ T) →
      (∀ᵐ ω ∂P, ∀ t ≤ s ω, 0 ≤ sensor (Z t ω)) →
      (∀ᵐ ω ∂Q, s ω ≤ continuousChartExit sensor T (p ω)) →
      Integrable (fun ω => (pL (s ω) ω i-pL 0 ω i) + (pU (s ω) ω i-pU 0 ω i)) Q ∧
      (∫ ω, ((pL (s ω) ω i-pL 0 ω i) + (pU (s ω) ω i-pU 0 ω i)) ∂Q) ≤ M) :
    let stop (ω : Ω) := continuousChartExit sensor T (p ω)
    let L (ω : Ω) := pL (stop ω) ω i-pL 0 ω i
    let U (ω : Ω) := pU (stop ω) ω i-pU 0 ω i
    0 ≤ᵐ[Q] L ∧ 0 ≤ᵐ[Q] U ∧ Integrable (fun ω => L ω + U ω) Q ∧
      (∫ ω, (L ω + U ω) ∂Q) ≤ M := by
  let stop (ω : Ω) := continuousChartExit sensor T (p ω)
  let L (ω : Ω) := pL (stop ω) ω i-pL 0 ω i
  let U (ω : Ω) := pU (stop ω) ω i-pU 0 ω i
  obtain ⟨sj,hsj,hCut,hChart,hClamps⟩ := C.exists_actualChartStops hNull sensor T
  have hBefore (ω : Ω) : stop ω ≤ T := continuousChartExit_le sensor T (p ω)
  have hEventually : ∀ᵐ ω ∂Q, ∀ᶠ j in atTop, sj j ω = stop ω := by
    filter_upwards [hAlive,hRead,hQabs.ae_le hClamps,hQabs.ae_le C.clock_mono]
      with ω hLife hP hEq hMono
    obtain ⟨j,hj⟩ := (C.clock_covers ω T).mp hLife
    filter_upwards [eventually_ge_atTop j] with k hk
    rw [hEq (p ω) hP k]
    exact min_eq_right ((hBefore ω).trans (hj.le.trans (hMono hk)))
  let G (j : ℕ) (ω : Ω) := (pL (sj j ω) ω i-pL 0 ω i) + (pU (sj j ω) ω i-pU 0 ω i)
  have hC (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ sj j ω, 0 ≤ sensor (Z t ω) := by
    filter_upwards [hChart,hInit] with ω hω h0 t ht
    exact hω h0 j t ht
  have hClampLe (j : ℕ) : ∀ᵐ ω ∂Q, sj j ω ≤ stop ω := by
    filter_upwards [hRead,hQabs.ae_le hClamps] with ω hP hEq
    rw [hEq (p ω) hP j]
    exact min_le_right _ _
  have hStageBound (j : ℕ) : Integrable (G j) Q ∧ (∫ ω, G j ω ∂Q) ≤ M :=
    hStage j (sj j) (hsj j) (fun ω => (hCut j ω).1) (fun ω => (hCut j ω).2) (hC j) (hClampLe j)
  have hNonneg (j : ℕ) : 0 ≤ᵐ[Q] G j := by
    apply hQabs.ae_le
    filter_upwards [C.upper_eq] with ω he
    have hEnd := he j (sj j ω) (hCut j ω).1 i
    have hZero := he j 0 zero_le i
    change 0 ≤ (pL (sj j ω) ω i-pL 0 ω i) + (pU (sj j ω) ω i-pU 0 ω i)
    rw [← hEnd.2.1,← hEnd.2.2,← hZero.2.1,← hZero.2.2]
    exact add_nonneg (sub_nonneg.mpr (((C.upperEquation j i).lowerPush ω).mono zero_le))
      (sub_nonneg.mpr (((C.upperEquation j i).upperPush ω).mono zero_le))
  have hLim : ∀ᵐ ω ∂Q, Tendsto (fun j => G j ω) atTop (𝓝 (L ω + U ω)) := by
    filter_upwards [hEventually] with ω he
    exact tendsto_const_nhds.congr' (he.mono fun j hj => by simp only [G,L,U,hj])
  have hFinalNonneg : ∀ᵐ ω ∂Q, 0 ≤ L ω ∧ 0 ≤ U ω := by
    filter_upwards [hAlive,hQabs.ae_le C.upper_eq] with ω hLife he
    obtain ⟨j,hj⟩ := (C.clock_covers ω T).mp hLife
    have hEnd := he j (stop ω) ((hBefore ω).trans hj.le) i
    have hZero := he j 0 zero_le i
    change 0 ≤ pL (stop ω) ω i-pL 0 ω i ∧ 0 ≤ pU (stop ω) ω i-pU 0 ω i
    rw [← hEnd.2.1,← hEnd.2.2,← hZero.2.1,← hZero.2.2]
    exact ⟨sub_nonneg.mpr (((C.upperEquation j i).lowerPush ω).mono zero_le),
      sub_nonneg.mpr (((C.upperEquation j i).upperPush ω).mono zero_le)⟩
  exact ⟨hFinalNonneg.mono fun _ h => h.1,hFinalNonneg.mono fun _ h => h.2,
    integrable_nonneg_limit_of_integral_le
      (fun j => (hStageBound j).1) hNonneg hLim (fun j => (hStageBound j).2)⟩

end InterlacingDiffusions.Stochastic
