module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialConstruction
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices
public import InterlacingDiffusions.Analysis.ScalarDiffusionClock

/-! The moving lower wall of every equal-rank upper coordinate keeps the
actual right-regular random-start clock away from the artificial left cutoff. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ} {wall : ℝ} {x : ι → ℝ}
  (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    a (fun z => deriv a z-b z) E (fun ω => y ω i))
  (w : InterlacingWallIndices ι (Fin (n+1)))

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G




variable (C : CommonLowerCharts n false wall E x)
  (S : ∀ j, CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    (fun r => Real.sqrt (2*a r)) b (C.outer.lower j) (C.outer.upper j)
    (scalarInteriorHorizon j) (randomLower (RandomInitialDualClock.prefixes G) w C j)
    (randomUpper (RandomInitialDualClock.prefixes G) w C j) (fun i _ => x i))

/-- The actual compact upper cutoff agrees with the autonomous lower
cutoff when every upper coordinate has a moving lower wall. -/
theorem rightRegular_randomClock_eq_lower_of_ranked_lower
    (hy : ∀ ω, StrictMono (y ω)) (hRanked : ∀ i, ∃ k, w.lower i = some k)
    (j : ℕ) (ω : Ω) :
    randomClock F w C S j ω = RandomInitialDualClock.stageClock F j ω := by
  let q := RandomInitialDualClock.stageSensor F j
  let qx := randomSensor F w C S j
  let T := scalarInteriorHorizon j
  let κ := RandomInitialDualClock.stageClock F j ω
  have hs (t : ℝ≥0) (ht : t ≤ κ) :
      0 < regularWallVectorSensor (physicalLower w false) (physicalUpper w false)
        (C.inner.lower j) (C.inner.upper j) (randomRawX F w C S j t ω) := by
    have htT : t ≤ T := ht.trans (RandomInitialDualClock.stageClock_le_horizon F j ω)
    apply regularWallVectorSensor_pos_iff.mpr
    intro i
    have hBounds := (S j).bounds i ω t
    rw [min_eq_left htT] at hBounds
    have hInside (k : Fin (n+1)) :=
      random_wall_mem_inner F C hy (fun j ω i => (G i).initial_mem j ω) j ω t k
    constructor
    · intro _
      obtain ⟨k,hk⟩ := hRanked i
      have hLo : randomLower F w C j i ω t = RandomInitialDualClock.walls F j t ω k := by
        simp only [randomLower,InterlacingWallIndices.wall,hk,RandomInitialDualClock.wallPath_apply]
      exact (hInside k).1.trans_le (hLo ▸ hBounds.1)
    · intro hi
      cases h : w.upper i with
      | none => simp [physicalUpper,h] at hi
      | some k =>
        have hUp : randomUpper F w C j i ω t = RandomInitialDualClock.walls F j t ω k := by
          simp only [randomUpper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply]
        exact (hUp ▸ hBounds.2).trans_lt (hInside k).2
  change boundedClosedExitTime qx T ω = boundedClosedExitTime q T ω
  symm
  apply boundedClosedExitTime_eq_of_prefix q qx T ω
    (RandomInitialDualClock.stageSensor_continuous F j ω) (randomSensor_continuous F w C S j ω)
  intro t ht
  have hx := hs t ht
  unfold qx randomSensor
  rw [min_le_iff]
  exact ⟨Or.inl,fun h => h.resolve_right (not_le_of_gt hx)⟩

/-- The random-start joint lifetime is the exact collision-and-boundary
lifetime of the autonomous lower row. -/
theorem rightRegular_randomLifetime_eq_lower_of_ranked_lower
    (hy : ∀ ω, StrictMono (y ω)) (hRanked : ∀ i, ∃ k, w.lower i = some k) :
    randomLifetime F w C S = RandomInitialDualClock.lifetime G := by
  funext ω
  unfold randomLifetime RandomInitialDualClock.lifetime
  exact congrArg iSup (funext fun j => congrArg (fun t : ℝ≥0 => (t : WithTop ℝ≥0))
    (rightRegular_randomClock_eq_lower_of_ranked_lower G w C S hy hRanked j ω))

omit C S in

/-- Actual right-wall compact stages and regulator patches above a random
lower row in a common family of charts. -/
theorem exists_rightRegular_randomInitialStageConstruction_of_ranked_lower
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hwall : wall ∈ closure I) (hside : ∀ z ∈ I, z < wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (hy : ∀ ω, StrictMono (y ω)) (hx : ∀ i, x i ∈ insert wall I)
    (hInitL : ∀ ω i j, w.lower i = some j → y ω j ≤ x i)
    (hInitU : ∀ ω i j, w.upper i = some j → x i ≤ y ω j)
    (hRanked : ∀ i, ∃ k, w.lower i = some k) :
    Nonempty (RandomInitialStageConstruction (isLower := false) (wall := wall) (x := x) G w) := by
  have hside' : ∀ z ∈ I, if false then wall < z else z < wall := by
    simpa only [Bool.false_eq_true,ite_false] using hside
  obtain ⟨C⟩ := exists_charts (fun _ : Fin (n+1) => E) x R.ordConnected hwall hside' hx
  have hY₀ (j : ℕ) (ω : Ω) (i : Fin (n+1)) := (G i).initial_mem j ω
  obtain ⟨S⟩ := exists_randomPrefixes F w C hy hY₀ R D L hb hρ hnoise
    (fun i => B (.inl i)) (fun i => hB (.inl i)) (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    hNull hInitL hInitU
  have hRaw := (RandomInitialDualClock.path_eq_raw_on_common_prefix G).mono
    (fun _ h j k t hj hk => (h j t hj).symm.trans (h k t hk))
  have hWallMono := RandomInitialDualClock.stageClock_ae_monotone G hy
  have hAgree := random_stages_agree F w C S hy hY₀ R D L hb hρ hnoise hRaw
  have hMono := randomClock_ae_monotone F w C S hWallMono
    (hAgree.mono fun _ h j k t ht => funext fun i => (h j k t ht i).1)
  exact ⟨⟨C,S,hMono,randomPatches_agree F w C S hMono hAgree,
    ae_of_all _ (congrFun (rightRegular_randomLifetime_eq_lower_of_ranked_lower G w C S hy hRanked))⟩⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
