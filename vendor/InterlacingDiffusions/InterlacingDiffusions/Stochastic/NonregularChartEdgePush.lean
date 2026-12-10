module

public import InterlacingDiffusions.Stochastic.NonregularPhysicalEdgePush
public import InterlacingDiffusions.Stochastic.ActualTwoLevelChartStops

/-! The direct physical edge estimate extends to a Borel pathwise chart
exit on any supplied continuous representation of the actual positions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 m}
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

include C in
/-- A canonical continuous readout need not be known progressive before
the observation horizon. Genuine original-filtration stops in each
compact stage give the same physical payoff after removing those clocks. -/
theorem TwoLevelInteriorPrefixData.lintegral_stoppedChartEdgePush_le
    (i : ι) (hWall : w.lower i = none ∨ w.upper i = none)
    (hBQ : IsBrownianReal (XB i) Q)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (T : ℝ≥0) (hAlive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω)
    (R : ScalarDiffusionRegularOn a b I) (l u : ℝ) (hSeg : Icc l u ⊆ I)
    (D : ℝ≥0) (hDrift : ∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ))
    (p : Ω → C(ℝ≥0,Pair)) (hp : ∀ᵐ ω ∂Q, ∀ t ≤ T, p ω t = Z t ω)
    (hInit : ∀ᵐ ω ∂Q, 0 ≤ jointIntervalChartSensor l u (Z 0 ω))
    (lower : Bool) :
    let ρ (ω : Ω) := continuousChartExit (jointIntervalChartSensor l u) T (p ω)
    (∫⁻ ω, ENNReal.ofReal (if lower then pL (ρ ω) ω i else pU (ρ ω) ω i) ∂Q) ≤
      ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ)) := by
  intro ρ
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor l u
  obtain ⟨ρj,hρj,hCut,hChart,hRead⟩ := C.exists_actualChartStops (fun N _ => hNull N) sensor T
  let G (j : ℕ) (ω : Ω) := pL (ρj j ω) ω i + pU (ρj j ω) ω i
  let F (ω : Ω) := pL (ρ ω) ω i + pU (ρ ω) ω i
  have hRange (j : ℕ) : ∀ᵐ ω ∂Q, ∀ t ≤ ρj j ω, (Z t ω).1 i ∈ Icc l u := by
    filter_upwards [hac.ae_le hChart,hInit] with ω hc hi t ht
    exact ((jointIntervalChartSensor_nonneg_iff l u (Z t ω)).mp (hc hi j t ht)).1 i
  have hEst (j : ℕ) : 0 ≤ᵐ[Q] G j ∧ Integrable (G j) Q ∧
      (∫ ω, G j ω ∂Q) ≤ u-l+(T : ℝ)*(D : ℝ) :=
    C.integrable_actualStoppedEdgePush_at_stage j i hWall hBQ hindQ hac hNull
      (ρj j) (hρj j) T (fun ω => (hCut j ω).2)
      (Eventually.of_forall fun ω => (hCut j ω).1) R l u hSeg (hRange j) D hDrift
  have hρT (ω : Ω) : ρ ω ≤ T := continuousChartExit_le sensor T (p ω)
  have hEventually : ∀ᵐ ω ∂Q, ∀ᶠ j in atTop, ρj j ω = ρ ω := by
    filter_upwards [hAlive,hp,hac.ae_le hRead,hac.ae_le C.clock_mono] with ω hl hω hρ hmono
    obtain ⟨j,hj⟩ := (C.clock_covers ω T).mp hl
    filter_upwards [eventually_ge_atTop j] with j' hj'
    rw [hρ (p ω) hω j']
    exact min_eq_right ((hρT ω).trans (hj.le.trans (hmono hj')))
  have hLim : ∀ᵐ ω ∂Q, Tendsto (fun j => G j ω) atTop (𝓝 (F ω)) := by
    filter_upwards [hEventually] with ω he
    exact tendsto_const_nhds.congr' (he.mono fun j hj => by simp only [G,F,hj])
  obtain ⟨hInt,hMean⟩ := integrable_nonneg_limit_of_integral_le
    (fun j => (hEst j).2.1) (fun j => (hEst j).1) hLim (fun j => (hEst j).2.2)
  have hLzero : ∀ᵐ ω ∂P, ∀ j, (C.upperEquation j i).lowerPush ω 0 = 0 :=
    ae_all_iff.mpr fun j => (C.upperEquation j i).lower_zero
  have hUzero : ∀ᵐ ω ∂P, ∀ j, (C.upperEquation j i).upperPush ω 0 = 0 :=
    ae_all_iff.mpr fun j => (C.upperEquation j i).upper_zero
  have hNonneg : ∀ᵐ ω ∂Q, 0 ≤ pL (ρ ω) ω i ∧ 0 ≤ pU (ρ ω) ω i := by
    filter_upwards [hAlive,hac.ae_le C.upper_eq,hac.ae_le hLzero,hac.ae_le hUzero] with ω ha he hl hu
    obtain ⟨j,hj⟩ := (C.clock_covers ω T).mp ha
    have hω := he j _ ((hρT ω).trans hj.le) i
    exact ⟨hω.2.1 ▸ (hl j ▸ ((C.upperEquation j i).lowerPush ω).mono zero_le),
      hω.2.2 ▸ (hu j ▸ ((C.upperEquation j i).upperPush ω).mono zero_le)⟩
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (F ω) ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [hNonneg] with ω hω
      apply ENNReal.ofReal_le_ofReal
      cases lower
      · exact le_add_of_nonneg_left hω.1
      · exact le_add_of_nonneg_right hω.2
    _ = ENNReal.ofReal (∫ ω, F ω ∂Q) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hInt (hNonneg.mono fun _ h => add_nonneg h.1 h.2)
    _ ≤ _ := ENNReal.ofReal_le_ofReal hMean

end InterlacingDiffusions.Stochastic
