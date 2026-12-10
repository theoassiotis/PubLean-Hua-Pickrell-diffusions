module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomKilledBlock
public import InterlacingDiffusions.Stochastic.RandomInitialDualFeller

/-! The actual random-start cutoff for right reflection has lower
collision and right absorption traces. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction

variable {Ω : Type*} {nx n : ℕ} [Nonempty (Fin nx)]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (Fin nx ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices (Fin nx) (Fin (n+1))}
  {wall c : ℝ} {x : Fin nx → ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion I c}
  {S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w false wall x y}
  {G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
    ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i)}
  (A : SuppliedRandomStageConstruction S G) (C : CommonLowerCharts n false wall E x)

local notation "F" => RandomInitialDualClock.prefixes G
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "qY" => RandomInitialDualClock.stageSensor F
local notation "κ" => A.clock C


/-- A natural or exit primal left endpoint is inaccessible to the dual,
so the right-wall block uses only its right absorption and interior
lower collision traces. -/
theorem cutoffDeathAdmissible_of_rightRegular_lowerN
    (R : ScalarDiffusionRegularOn a b I)
    {c₀ k v : ℝ} (hc : c₀ ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hN : scalarFellerLowerN a b I c₀ k v = ⊤)
    (hy : ∀ ω, StrictMono (y ω)) :
    A.cutoffDeathAdmissible C c₀ k v := by
  intro T
  have hEnds := ae_all_iff.mpr fun i => (G i).finite_lifetime_endpoint_boundary R.dual
  have hk' : 0 < 1/(a c₀*k) := one_div_pos.mpr (mul_pos (R.positive c₀ hc) hk)
  have hNoLeft := ae_all_iff.mpr fun i =>
    (G i).ae_lower_endpoint_excluded_of_fellerSigma_eq_top R.dual hc hk' hv
      ((R.dual_fellerLowerSigma_eq_lowerN hc hk hv).trans hN)
  filter_upwards [A.clock_tendsto_of_finite_lifetime C hy,A.lifetime_eq,
    RandomInitialDualClock.finite_death_cases G hy,
    RandomInitialDualClock.tendsto_gap_zero_at_interior_death_of_subcutoff G hy,
    RandomInitialDualClock.eventually_compact_range_of_live_coordinate_subcutoff G,
    RandomInitialDualClock.tendsto_coordinate_endpoint_at_physical_death_of_subcutoff G R.dual,
    hEnds,hNoLeft]
    with ω hClock hLife hCases hColl hCompact hTrace hBoundary hNo hDead
  obtain ⟨u,huT,huEq,hCase⟩ := hCases T (fun h => hDead (h.trans_eq hLife.symm))
  let r (j : ℕ) := min T (κ j ω)
  have hR (j : ℕ) : r j ≤ τY j ω := (min_le_right _ _).trans (A.clock_le_lower C j ω)
  have hTr : Tendsto r atTop (𝓝 u) := by
    have ht := hClock u (hLife.trans huEq)
    simpa only [r,min_eq_right huT] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min ht
  rcases hCase with ⟨hPhysical,_⟩ | ⟨i,hAt⟩
  · obtain ⟨J,hJ,hJI,hJY⟩ := hCompact u hPhysical r hR hTr
    exact Or.inl ⟨J,hJ,hJI,hJY,hColl u huEq hPhysical r hR hTr⟩
  · have hCon := hTrace u i hAt r hR hTr
    obtain ⟨hIn,hOut⟩ := hBoundary i u hAt
    have hRight : (G i).endpoint ω = scalarAbsorbingUpper I := by
      apply (eq_endpoint_of_mem_interior_closure R.ordConnected hIn hOut).resolve_left
      intro hLeft
      have hcI : c ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
      apply hNo i u hAt
      rw [hLeft]
      exact scalarAbsorbingLower_lt_coe R.isOpen hcI
    have hw : scalarAbsorbingUpper I = (wall : EReal) := C.physical_endpoint_eq
    exact Or.inr (Or.inl ⟨i,hRight.trans hw ▸ hCon⟩)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
