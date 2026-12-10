module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightStageClock

/-! At the regular reflecting right endpoint, the actual equal-sized
clock dies at a lower collision or at the absorbing dual right wall.
The left nonarrival test is the dual of the primal Feller N condition. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 950000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (wall : ℝ) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

variable {δ : ℕ → ℝ} (C : Charts false wall E x)
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun r => Real.sqrt (2*a r)) b (C.outer.lower j) (C.outer.upper j)
    (scalarInteriorHorizon j) (lower F w δ C j) (upper F w δ C j) (fun i _ => x i))

local notation "τY" => DualInterlacingClock.lifetime F δ
local notation "κ" => clock F w δ C S

/-- The literal right-regular cutoff has only lower collision and right
absorption faces, when the opposite dual endpoint is inaccessible. The
latter follows from the primal left Feller (N) value being infinite. -/
theorem equalRightRegular_cutoff_death_faces
    (hRanked : ∀ i, ∃ j, w.lower i = some j)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hLeft : scalarFellerLowerN a b I c k v = ⊤)
    (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω)) (T : ℝ≥0) :
    let Y (j : ℕ) (ω : Ω) := DualInterlacingClock.raw F j (min T (κ j ω)) ω
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τY ω →
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ I ∧ (∀ᶠ j in atTop, ∀ i, Y j ω i ∈ J) ∧
        ∃ i j : Fin (n+1), i ≠ j ∧ Tendsto (fun m => dist (Y m ω i) (Y m ω j)) atTop (𝓝 0)) ∨
      (∃ i : Fin (n+1), Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (wall : EReal))) := by
  intro Y
  have hLife := equalRightRegular_lifetime_eq_lower F w wall x C S hRanked
  have hk' : 0 < 1/(a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hNo (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      (F i).lifetime ω = (u : WithTop ℝ≥0) → (F i).endpoint ω ≠ scalarAbsorbingLower I := by
    have hN := (F i).lower_endpoint_measure_zero_of_fellerSigma_eq_top hNull R.dual hc hk' hv
      ((R.dual_fellerLowerSigma_eq_lowerN hc hk hv).trans hLeft)
    have he : ∀ᵐ ω ∂P, ¬ ∃ u : ℝ≥0, (F i).lifetime ω = (u : WithTop ℝ≥0) ∧
        (F i).endpoint ω < (y i : EReal) := by
      apply ae_iff.mpr
      simpa only [not_not] using hN
    have hy : y i ∈ I := (E i).inside 0 ⟨((E i).lower_initial 0).le,((E i).upper_initial 0).le⟩
    exact he.mono fun ω hn u hu hz => hn ⟨u,hu,hz.symm ▸ scalarAbsorbingLower_lt_coe R.isOpen hy⟩
  have hBoundary := ae_all_iff.mpr fun i => (F i).finite_lifetime_endpoint_boundary hNull R.dual
  filter_upwards [hMono,ae_all_iff.mpr hNo,hBoundary,
      DualInterlacingClock.finite_death_cases F δ hδ hδ0 hGap,
      DualInterlacingClock.tendsto_gap_zero_at_interior_death_of_subcutoff F δ hδ hδ0 hGap,
      DualInterlacingClock.eventually_compact_range_of_live_coordinate_subcutoff F δ,
      DualInterlacingClock.tendsto_coordinate_endpoint_at_physical_death_of_subcutoff
        F δ hδ hδ0 hGap hNull R.dual]
    with ω hm hN hB hCases hColl hCompact hTrace hDead
  obtain ⟨u,huT,huEq,hCase⟩ := hCases T hDead
  let r (j : ℕ) := min T (κ j ω)
  have hR (j : ℕ) : r j ≤ DualInterlacingClock.stageClock F (δ j) j ω :=
    (min_le_right _ _).trans (clock_le_lower F w δ C S j ω)
  have hTr : Tendsto r atTop (𝓝 u) := by
    have ht := clock_tendsto_of_finite_lifetime C F w δ S ω hm
      ((congrFun hLife ω).trans huEq)
    simpa only [r,min_eq_right huT] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min ht
  rcases hCase with ⟨hPhysical,_⟩ | ⟨i,hi⟩
  · obtain ⟨J,hJ,hJI,hJY⟩ := hCompact u hPhysical r hR hTr
    exact Or.inl ⟨J,hJ,hJI,hJY,hColl u huEq hPhysical r hR hTr⟩
  · obtain ⟨hIn,hOut⟩ := hB i u hi
    have hE := (eq_endpoint_of_mem_interior_closure R.ordConnected hIn hOut).resolve_left (hN i u hi)
    have hw : scalarAbsorbingUpper I = (wall : EReal) := C.physical_endpoint_eq
    exact Or.inr ⟨i,(hE.trans hw) ▸ hTrace u huEq i hi r hR hTr⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
