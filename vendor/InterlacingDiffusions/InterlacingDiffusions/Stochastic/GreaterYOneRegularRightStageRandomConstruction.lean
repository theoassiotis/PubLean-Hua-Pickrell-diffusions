module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandom

/-! Actual compact random-start upper equations with a measurable initial-gap
selection, together with their original-driver path and regulator patches. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Ω → Fin (n+1) → ℝ} (G : LowerRow ℱ n I wall y)
  (E : ScalarOneWallExhaustion I false wall)
  (J : EqualRegularLeftStage.RandomStageGaps ℱ y)
  {a b : ℝ → ℝ} {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

/-- Actual upper compact equations above random strict lower starts. Only
the initial gap index is random; no uniform separation is assumed. -/
theorem exists_random_prefixes (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (x : Fin n → ℝ) (hleft : ∀ j ω i, E.cutoff j ≤ y ω i)
    (hside : ∀ z ∈ I, z < wall) (hxy : ∀ ω, greaterYInterlaces x (y ω))
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) (j : ℕ) :
    Nonempty (CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
      (fun z => Real.sqrt (2*a z)) b (E.cutoff j) wall (scalarInteriorHorizon j)
      (randomLower G E J j) (randomUpper G E J j) (fun i _ => x i)) := by
  obtain ⟨K,hbc,hσ,hN⟩ := exists_closed_coefficients R D E j L hb
  have hWa (i : Fin (n+1)) : Adapted ℱ (fun t ω => randomWallPath G E J j i ω t) :=
    fun t => ((continuous_apply i).comp_stronglyMeasurable (randomWalls_adapted G E J j t)).measurable
  exact exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX (fun N _ hN => hNull N hN) b
    (fun z => Real.sqrt (2*a z)) (E.cutoff j) wall (E.wall_gap j).le L hbc hσ scalarLinearYWModulus K
    (fun z hz v hv _ => hN z hz v hv) (fun i _ => x i) (fun _ => stronglyMeasurable_const)
    (randomLower G E J j) (randomUpper G E J j) (fun i => hWa i.castSucc) (fun i => hWa i.succ)
    (scalarInteriorHorizon j)
    (fun i ω t _ => random_strictMono_through G E J j ω _ (min_le_right t _) i.castSucc_lt_succ)
    (fun i ω => by simpa only [randomLower,randomWallPath,ContinuousMap.coe_mk,randomWalls_initial] using (hxy ω i).1)
    (fun i ω => by simpa only [randomUpper,randomWallPath,ContinuousMap.coe_mk,randomWalls_initial] using (hxy ω i).2)
    (fun i ω t _ => ⟨(random_domain_through G E J hleft hside j ω _ (min_le_right t _) i.castSucc).1,
      (random_domain_through G E J hleft hside j ω _ (min_le_right t _) i.succ).2⟩)

variable (x : Fin n → ℝ)
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun z => Real.sqrt (2*a z)) b (E.cutoff j) wall (scalarInteriorHorizon j)
    (randomLower G E J j) (randomUpper G E J j) (fun i _ => x i))

local notation "κ" => (randomClock G E J)
local notation "lo" => (randomLower G E J)
local notation "hi" => (randomUpper G E J)
local notation "σ" => (fun z => Real.sqrt (2*a z))

def randomRawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ := ((S j).equation i).path t ω

def randomPath (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatch (fun j s v => randomRawX G E J x S j s v i) t ω

def randomLowerPush (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s) t ω

def randomUpperPush (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatchedUpper (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s) t ω

/-- Same original upper Brownian drivers imply agreement of both upper
regulators as well as the paths on all overlapping physical lower prefixes. -/
theorem random_stages_agree (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      randomRawX G E J x S j t ω i = randomRawX G E J x S k t ω i ∧
      ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
      ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
  suffices h : ∀ j k, ∀ᵐ ω ∂P, ∀ i, ∀ t ≤ min (κ j ω) (κ k ω),
      randomRawX G E J x S j t ω i = randomRawX G E J x S k t ω i ∧
      ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
      ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (h j)] with ω hω j k t ht i
    exact hω j k i t ht
  intro j k
  apply ae_all_iff.mpr
  intro i
  let q := randomSensor G E J j
  let r := randomSensor G E J k
  let w : ℝ≥0 → Ω → ℝ := fun t ω => min (q t ω) (r t ω)
  let T := min (scalarInteriorHorizon j) (scalarInteriorHorizon k)
  let η := boundedClosedExitTime w T
  have hη (ω : Ω) : η ω = min (κ j ω) (κ k ω) :=
    boundedClosedExitTime_min_sensor_horizon q r _ _ ω
  have hL : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → lo j i ω t = lo k i ω t := by
    apply Eventually.of_forall
    intro ω t ht
    rw [hη] at ht
    exact congrFun ((randomWalls_eq_path G E J _ ω t (ht.trans (min_le_left _ _))).trans
      (randomWalls_eq_path G E J _ ω t (ht.trans (min_le_right _ _))).symm) i.castSucc
  have hU : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → hi j i ω t = hi k i ω t := by
    apply Eventually.of_forall
    intro ω t ht
    rw [hη] at ht
    exact congrFun ((randomWalls_eq_path G E J _ ω t (ht.trans (min_le_left _ _))).trans
      (randomWalls_eq_path G E J _ ω t (ht.trans (min_le_right _ _))).symm) i.succ
  let A := ((S j).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le w T ω).trans (min_le_left _ _))
    (lo k i) (hi k i) hL hU
  let C := ((S k).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le w T ω).trans (min_le_right _ _))
    (lo k i) (hi k i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hwa : StronglyAdapted ℱ w := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((randomSensor_adapted G E J j t).prodMk (randomSensor_adapted G E J k t))
  have hwc : ∀ᵐ ω ∂P, Continuous (fun t => w t ω) :=
    Eventually.of_forall fun ω => (randomSensor_continuous G E J j ω).min (randomSensor_continuous G E J k ω)
  obtain ⟨K,hbc,_,hN⟩ := exists_closed_coefficients R D E (max j k) L hb
  have h := A.path_push_unique_of_contact C hwa hwc scalarLinearYWModulus K
    (fun z hz v hv _ => hN z hz v hv)
    (Eventually.of_forall fun ω t _ => E.chart_mono (le_max_left j k) ((S j).domain i ω t))
    (Eventually.of_forall fun ω t _ => E.chart_mono (le_max_right j k) ((S k).domain i ω t)) L hbc
    (Eventually.of_forall fun ω => ((S j).initial i ω).trans ((S k).initial i ω).symm)
    (Eventually.of_forall fun ω t _ =>
      random_strictMono_through G E J k ω _ (min_le_right t _) i.castSucc_lt_succ)
  exact h.mono fun ω hω t ht => hω t (ht.trans_eq (hη ω).symm)

theorem randomPath_adapted : StronglyAdapted ℱ (randomPath G E J x S) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted ℱ _
    (fun j => ((S j).equation i).adapted) t).measurable).stronglyMeasurable

theorem randomPath_initial (ω : Ω) : randomPath G E J x S 0 ω = x :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => randomRawX G E J x S j s v i) _
    (fun j v => (S j).initial i v) ω

theorem random_patches_agree
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      randomRawX G E J x S j t ω i = randomRawX G E J x S k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      randomRawX G E J x S j t ω i = randomPath G E J x S t ω i ∧
        ((S j).equation i).lowerPush ω t = randomLowerPush G E J x S t ω i ∧
        ((S j).equation i).upperPush ω t = randomUpperPush G E J x S t ω i := by
  have hp (i : Fin n) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => randomRawX G E J x S j s v i) (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).1)
  have hl (i : Fin n) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
  have hu (i : Fin n) := ywLifetimePatchedUpper_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.2)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hp i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hl i),ae_all_iff.mpr fun i => ae_all_iff.mpr (hu i)]
    with ω hpω hlω huω j t ht i
  exact ⟨hpω i j t ht,hlω i j t ht,huω i j t ht⟩

omit J S in
/-- Constructed random-start stages and both actual upper regulators. -/
structure RandomStageConstruction where
  gaps : EqualRegularLeftStage.RandomStageGaps ℱ y
  prefixes : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
    (E.cutoff j) wall (scalarInteriorHorizon j)
    (randomLower G E gaps j) (randomUpper G E gaps j) (fun i _ => x i)
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ randomClock G E gaps j ω → ∀ i,
    randomRawX G E gaps x prefixes j t ω i = randomPath G E gaps x prefixes t ω i ∧
    ((prefixes j).equation i).lowerPush ω t = randomLowerPush G E gaps x prefixes t ω i ∧
    ((prefixes j).equation i).upperPush ω t = randomUpperPush G E gaps x prefixes t ω i

omit J S in
theorem exists_randomStageConstruction (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hy : ∀ ω, StrictMono (y ω)) (hleft : ∀ j ω i, E.cutoff j ≤ y ω i)
    (hside : ∀ z ∈ I, z < wall) (hxy : ∀ ω, greaterYInterlaces x (y ω))
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    Nonempty (RandomStageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB)
      (hXBa := hXBa) (hindX := hindX) G E x) := by
  have hyM : StronglyMeasurable[ℱ 0] y := by
    convert G.adapted 0 using 1
    funext ω
    exact (G.initial ω).symm
  obtain ⟨J⟩ := EqualRegularLeftStage.exists_randomStageGaps hyM hy
  let S (j : ℕ) := (exists_random_prefixes (XB := XB) (hXB := hXB) (hXBa := hXBa)
    (hindX := hindX) G E J R D L hb x hleft hside hxy hNull j).some
  have hAgree := random_stages_agree G E J x S R D L hb
  have hMono : ∀ᵐ ω ∂P, Monotone (fun j => randomClock G E J j ω) :=
    Eventually.of_forall (randomClock_monotone G E J)
  exact ⟨⟨J,S,random_patches_agree G E J x S hMono hAgree⟩⟩

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
