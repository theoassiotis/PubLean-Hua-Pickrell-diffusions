module

public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival

/-! Comparison between an arbitrary compact stopped solution and the actual
interior lifetime path driven by the same Brownian motion. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Before the deterministic cap, the compact prefix stays in the chart
exactly when the actual interior path is alive and stays in the chart. On
either event their paths agree throughout the observation prefix. -/
theorem compactChartPrefix_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {l u x : ℝ} {Tcap : ℝ≥0}
    {E : ScalarInteriorExhaustion I x}
    (R : ScalarDiffusionRegularOn a b I) (hChart : Icc l u ⊆ I) (hx : x ∈ Ioo l u)
    (hTcap : 0 < Tcap)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2 * a y)) b l u x Tcap)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (K : ScalarInteriorFamily P B hB ℱ hBa hind a b E) :
    ∀ᵐ ω ∂P, ∀ T < Tcap,
      ((∀ s ≤ T, S.path s ω ∈ Ioo l u) ↔
        (T : WithTop ℝ≥0) < K.lifetime ω ∧ (∀ s ≤ T, K.path s ω ∈ Ioo l u)) ∧
      ((∀ s ≤ T, S.path s ω ∈ Ioo l u) → ∀ s ≤ T, K.path s ω = S.path s ω) := by
  obtain ⟨j₀, hj₀⟩ := E.eventually_contains_compact isCompact_Icc hChart
  obtain ⟨j₁, hj₁⟩ := scalarInteriorHorizon_covers Tcap
  let j := max j₀ j₁
  have hFit := hj₀ j (le_max_left _ _)
  have hlu := (hx.1.trans hx.2).le
  have hLower : E.lower j ≤ l := (hFit ⟨le_rfl, hlu⟩).1.le
  have hUpper : u ≤ E.upper j := (hFit ⟨hlu, le_rfl⟩).2.le
  have hCap : Tcap ≤ scalarInteriorHorizon j :=
    hj₁.le.trans (scalarInteriorHorizon_monotone (le_max_right _ _))
  have hNested := ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
    hLower hx.2 hx.1 hUpper (E.inside j) hTcap (scalarInteriorHorizon_pos j) hCap
    S (K.prefix_data j) C (K.noise_cap j) hC (K.noise_bound j)
  filter_upwards [hNested, K.path_prefix] with ω hNested hPrefix T hT
  let τ := scalarInteriorExit S.path l u Tcap ω
  have hClock : τ ≤ K.clock j ω := hNested.1
  have hEqual (s : ℝ≥0) (hs : s ≤ τ) : K.path s ω = S.path s ω :=
    (hPrefix j s (hs.trans hClock)).trans (hNested.2 s hs).symm
  have hSurvives := scalarInteriorExit_survives_iff S.path l u hT ω (S.continuous_path ω)
  have hAgree (h : ∀ s ≤ T, S.path s ω ∈ Ioo l u) (s : ℝ≥0) (hs : s ≤ T) :
      K.path s ω = S.path s ω := hEqual s (hs.trans (hSurvives.mpr h).le)
  refine ⟨⟨?_, ?_⟩, hAgree⟩
  · intro h
    have hAlive : T < K.clock j ω := (hSurvives.mpr h).trans_le hClock
    refine ⟨(K.clock_lt_lifetime_coverage ω T).mpr ⟨j, hAlive⟩, fun s hs => ?_⟩
    rw [hAgree h s hs]
    exact h s hs
  · rintro ⟨_, h⟩
    apply hSurvives.mp
    by_contra! hExit
    have hτcap : τ < Tcap := hExit.trans_lt hT
    have hEnd := scalarInteriorExit_terminal_eq_endpoint S.path l u Tcap ω
      (S.continuous_path ω) (by rw [S.initial]; exact hx.1) (by rw [S.initial]; exact hx.2) hτcap
    have hMem := h τ hExit
    rw [hEqual τ le_rfl] at hMem
    rcases hEnd with hl | hu
    · exact (ne_of_gt hMem.1) hl
    · exact (ne_of_lt hMem.2) hu

/-- Coordinatewise comparison on one event for all observation times, with
equality of the paths valued in the full vector space. -/
theorem compactChartPrefix_pi_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ} {x : Fin n → ℝ} {Tcap : ℝ≥0}
    {E : ∀ i, ScalarInteriorExhaustion I (x i)}
    (R : ScalarDiffusionRegularOn a b I) (hChart : Icc l u ⊆ I) (hx : ∀ i, x i ∈ Ioo l u)
    (hTcap : 0 < Tcap)
    (S : ∀ i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun y => Real.sqrt (2 * a y)) b l u (x i) Tcap)
    (C : Fin n → ℝ≥0) (hC : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖(S i).noise t ω‖ ≤ (C i : ℝ))
    (K : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b (E i)) :
    ∀ᵐ ω ∂P, ∀ T < Tcap,
      ((∀ i, ∀ s ≤ T, (S i).path s ω ∈ Ioo l u) ↔
        (∀ i, (T : WithTop ℝ≥0) < (K i).lifetime ω) ∧
        (∀ i, ∀ s ≤ T, (K i).path s ω ∈ Ioo l u)) ∧
      ((∀ i, ∀ s ≤ T, (S i).path s ω ∈ Ioo l u) →
        ∀ s ≤ T, (fun i => (K i).path s ω) = (fun i => (S i).path s ω)) := by
  filter_upwards [ae_all_iff.mpr fun i =>
    compactChartPrefix_ae R hChart (hx i) hTcap (S i) (C i) (hC i) (K i)] with ω h T hT
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hS
    exact ⟨fun i => ((h i T hT).1.mp (hS i)).1, fun i => ((h i T hT).1.mp (hS i)).2⟩
  · rintro ⟨hLive, hK⟩ i
    exact (h i T hT).1.mpr ⟨hLive i, hK i⟩
  · intro hS s hs
    exact funext fun i => (h i T hT).2 (hS i) s hs

end InterlacingDiffusions.Stochastic.ScalarStartLaw
