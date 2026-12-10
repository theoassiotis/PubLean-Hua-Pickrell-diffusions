module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularStageConstruction
public import InterlacingDiffusions.Analysis.ScalarDiffusionClock
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! At a regular reflecting right endpoint, the equal-size lower row
shields every upper coordinate from the artificial left chart boundary. -/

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

/-- If every upper particle has a moving lower wall, the compact upper
spatial sensor stays positive through the autonomous lower cutoff.
The right physical contacts of exterior slots are omitted by the clock. -/
theorem rightRegular_clock_eq_lower_of_ranked_lower
    (hRanked : ∀ i, ∃ k, w.lower i = some k) (j : ℕ) (ω : Ω) :
    clock F w δ C S j ω = DualInterlacingClock.stageClock F (δ j) j ω := by
  let q := DualInterlacingClock.stageSensor F (δ j) j
  let qx := sensor F w δ C S j
  let T := scalarInteriorHorizon j
  let κ := DualInterlacingClock.stageClock F (δ j) j ω
  have hκ : κ = boundedClosedExitTime q T ω :=
    DualInterlacingClock.stageClock_eq_boundedClosedExitTime F (δ j) j ω
  have hs (t : ℝ≥0) (ht : t ≤ κ) :
      0 < regularWallVectorSensor (physicalLower w false) (physicalUpper w false)
        (C.inner.lower j) (C.inner.upper j) (rawX F w δ C S j t ω) := by
    have htT : t ≤ T := ht.trans (DualInterlacingClock.stageClock_le_horizon F (δ j) j ω)
    apply regularWallVectorSensor_pos_iff.mpr
    intro i
    have hB := (S j).bounds i ω t
    rw [min_eq_left htT] at hB
    constructor
    · intro _
      obtain ⟨k,hk⟩ := hRanked i
      have hLo : lower F w δ C j i ω t = DualInterlacingClock.walls F (δ j) j t ω k := by
        simp only [lower,InterlacingWallIndices.wall,hk,DualInterlacingClock.wallPath_apply]
      exact (wall_mem_inner F δ C j ω t k).1.trans_le (hLo ▸ hB.1)
    · intro hi
      cases h : w.upper i with
      | none => simp [physicalUpper,h] at hi
      | some k =>
        have hUp : upper F w δ C j i ω t = DualInterlacingClock.walls F (δ j) j t ω k := by
          simp only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply]
        exact (hUp ▸ hB.2).trans_lt (wall_mem_inner F δ C j ω t k).2
  change boundedClosedExitTime qx T ω = κ
  rw [hκ]
  symm
  apply boundedClosedExitTime_eq_of_prefix q qx T ω
    (DualInterlacingClock.stageSensor_continuous F (δ j) j ω)
    (sensor_continuous F w δ C S j ω)
  intro t ht
  have hx := hs t (hκ.symm ▸ ht)
  unfold qx sensor
  rw [min_le_iff]
  exact ⟨Or.inl,fun h => h.resolve_right (not_le_of_gt hx)⟩

/-- The lifetime of the right-regular equal-size stage is exactly the
autonomous lower lifetime. A moving lower wall covers every upper slot. -/
theorem equalRightRegular_lifetime_eq_lower
    (wEq : ∀ i, ∃ k, w.lower i = some k) :
    lifetime F w δ C S = DualInterlacingClock.lifetime F δ := by
  funext ω
  unfold lifetime DualInterlacingClock.lifetime
  exact congrArg iSup (funext fun j =>
    congrArg (fun t : ℝ≥0 => (t : WithTop ℝ≥0))
      (rightRegular_clock_eq_lower_of_ranked_lower F w wall x C S wEq j ω))

omit C S in
/-- The actual compact right-wall construction for equal ranks. Its
joint lifetime is the lower lifetime by rank geometry. -/
theorem exists_rightRegular_stageConstruction_of_ranked_lower
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hwall : wall ∈ closure I) (hside : ∀ z ∈ I, z < wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (hy : StrictMono y) (hx : ∀ i, x i ∈ insert wall I)
    (hInitL : ∀ i j, w.lower i = some j → y j ≤ x i)
    (hInitU : ∀ i j, w.upper i = some j → x i ≤ y j)
    (hRanked : ∀ i, ∃ k, w.lower i = some k) :
    Nonempty (StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w false wall x) := by
  obtain ⟨d,hd,hm,hzero,hGap⟩ := DualInterlacingClock.exists_gapSequence hy
  have hside' (z : ℝ) (hz : z ∈ I) : if false then wall < z else z < wall := by
    simpa only [Bool.false_eq_true,ite_false] using hside z hz
  obtain ⟨C⟩ := exists_charts E x R.ordConnected hwall hside' hx
  obtain ⟨S⟩ := exists_prefixes F w d C R D L hb hρ hnoise hd hGap
    XB hXB hXBa hindX (fun N _ hN => hNull N hN) hInitL hInitU
  have hAgree := stages_agree F w d C S hd hGap R D L hb hρ hnoise
  have hMono := clock_ae_monotone F w d C S hd hGap hm
    (hAgree.mono fun _ h j k t ht => funext fun i => (h j k t ht i).1)
  exact ⟨⟨C,d,S,hd,hm,hzero,hGap,hMono,patches_agree F w d C S hMono hAgree,
    ae_of_all _ (congrFun (equalRightRegular_lifetime_eq_lower F w wall x C S hRanked))⟩⟩

omit C S w in
/-- The source equal ranks supply every genuine moving lower wall. -/
theorem exists_equalRightRegular_stageConstruction
    {x' : Fin (n+1) → ℝ}
    {XB' : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB' : ∀ i, IsBrownianReal (XB' i) P}
    {hXBa' : ∀ i, StronglyAdapted ℱ (XB' i)}
    {hindX' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB' i t ω-XB' i s ω) inferInstance) (ℱ s) P}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hwall : wall ∈ closure I) (hside : ∀ z ∈ I, z < wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (hy : StrictMono y) (hx : ∀ i, x' i ∈ insert wall I) (hxy : equalInterlaces x' y) :
    Nonempty (StageConstruction (XB := XB') (hXB := hXB') (hXBa := hXBa') (hindX := hindX')
      F (InterlacingWallIndices.equal (n+1)) false wall x') := by
  obtain ⟨hL,hU⟩ := InterlacingWallIndices.equal_weak_incidence hxy
  exact exists_rightRegular_stageConstruction_of_ranked_lower
    F (InterlacingWallIndices.equal (n+1)) wall x' R D hNull hwall hside L hb hρ hnoise
    hy hx hL hU (fun i => ⟨i,InterlacingWallIndices.equal_lower i⟩)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
