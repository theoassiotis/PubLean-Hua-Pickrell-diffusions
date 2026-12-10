module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomReadout

/-! Adapted readout, exact patches, and contact horizons for the
random-start finite mixed equal-size SDER. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage
open InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
  (twoRegularLowerContactGap twoRegularUpperContactGap)

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {𝒢 ℱ : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ) (YB := YB) (hYB := hYB)
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    a b d l u x y)

local notation "V" => Fin (n+1) → ℝ
local notation "κ" => C.cutoff
local notation "τ" => C.lifetime
local notation "lo" => wallPath C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "hi" => upperWall C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "T" => scalarInteriorHorizon
local notation "Y" => C.lower.path
local notation "ranked" => InterlacingWallIndices.equal (n+1)

/-- The genuine upper path and both its individual regulators agree
through every closed overlap. -/
theorem upper_stages_agree
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lx : ℝ≥0) (hb : LipschitzOnWith Lx b (Ioo l u)) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      C.rawUpper j t ω i = C.rawUpper k t ω i ∧
        ((C.upper j).equation i).lowerPush ω t = ((C.upper k).equation i).lowerPush ω t ∧
        ((C.upper j).equation i).upperPush ω t = ((C.upper k).equation i).upperPush ω t := by
  have hlu := C.capBase_mem.1.trans C.capBase_mem.2
  obtain ⟨K,hbC,_,hNoise⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dₗ Dᵤ Lx hb
  have hBoth (j k : ℕ) :
      ∀ᵐ ω ∂P, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
        C.rawUpper j t ω i = C.rawUpper k t ω i ∧
          ((C.upper j).equation i).lowerPush ω t = ((C.upper k).equation i).lowerPush ω t ∧
          ((C.upper j).equation i).upperPush ω t = ((C.upper k).equation i).upperPush ω t := by
    let q (t : ℝ≥0) (ω : Ω) := min (C.cutoffSensor j t ω) (C.cutoffSensor k t ω)
    let θ := min (T j) (T k)
    let η := boundedClosedExitTime q θ
    have hη (ω : Ω) : η ω = min (κ j ω) (κ k ω) := by
      rw [C.cutoff_eq_closedExit j,C.cutoff_eq_closedExit k]
      exact boundedClosedExitTime_min_sensor_horizon (C.cutoffSensor j) (C.cutoffSensor k) _ _ ω
    have hqa : StronglyAdapted ℱ q := fun t =>
      (continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((C.cutoffSensor_adapted j t).prodMk (C.cutoffSensor_adapted k t))
    have hqc : ∀ᵐ ω ∂P, Continuous (q · ω) := Eventually.of_forall fun ω =>
      (C.cutoffSensor_continuous j ω).min (C.cutoffSensor_continuous k ω)
    have hCutJ (ω : Ω) : η ω ≤ κ j ω := (hη ω).trans_le (min_le_left _ _)
    have hCutK (ω : Ω) : η ω ≤ κ k ω := (hη ω).trans_le (min_le_right _ _)
    have hL : ∀ᵐ ω ∂P, ∀ t ≤ η ω, ∀ i, lo j i ω t = lo k i ω t := by
      filter_upwards [C.local_walls_eq_lower] with ω h t ht i
      exact congrFun ((h j t (ht.trans (hCutJ ω))).trans (h k t (ht.trans (hCutK ω))).symm) i
    have hU : ∀ᵐ ω ∂P, ∀ t ≤ η ω, ∀ i, hi j i ω t = hi k i ω t := by
      filter_upwards [hL] with ω hl t ht i
      by_cases he : i = Fin.last n
      · rw [he,upperWall_last,upperWall_last]
      · obtain ⟨k',hk'⟩ := all_ranked_except_last i he
        rw [upperWall_of_rank C.lower.raw y C.capBase u C.lower.raw_continuous j hk',
          upperWall_of_rank C.lower.raw y C.capBase u C.lower.raw_continuous k hk',hl t ht k']
    have hB (i : Fin (n+1)) :
        ∀ᵐ ω ∂P, ∀ t ≤ η ω,
          C.rawUpper j t ω i = C.rawUpper k t ω i ∧
            ((C.upper j).equation i).lowerPush ω t = ((C.upper k).equation i).lowerPush ω t ∧
            ((C.upper j).equation i).upperPush ω t = ((C.upper k).equation i).upperPush ω t := by
      let S := (C.upperEquation j i).restrictPrefix η (Eventually.of_forall hCutJ) (lo k i) (hi k i)
        (hL.mono fun _ h t ht => h t ht i) (hU.mono fun _ h t ht => h t ht i)
      let R' := (C.upperEquation k i).restrictPrefix η (Eventually.of_forall hCutK) (lo k i) (hi k i)
        (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
      exact S.path_push_unique_of_contact R' hqa hqc scalarLinearYWModulus K
        (fun p hp q hq _ => hNoise p hp q hq)
        (Eventually.of_forall fun ω t _ => (C.upper j).domain i ω t)
        (Eventually.of_forall fun ω t _ => (C.upper k).domain i ω t) Lx hbC
        (Eventually.of_forall fun ω => ((C.upper j).initial i ω).trans ((C.upper k).initial i ω).symm)
        (Eventually.of_forall fun ω t _ => C.walls_separated_on_stage k ω t i)
    filter_upwards [ae_all_iff.mpr hB] with ω h t ht i
    exact h i t (ht.trans_eq (hη ω).symm)
  exact ae_all_iff.mpr fun j => ae_all_iff.mpr (hBoth j)

/-- Upper path and regulators patched on the original joint basis. -/
def upperPath (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ywLifetimePatch (fun j s v => C.rawUpper j s v i) t ω

def upwardPush (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ywLifetimePatch (fun j s v => ((C.upper j).equation i).lowerPush v s) t ω

def downwardPush (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ywLifetimePatch (fun j s v => ((C.upper j).equation i).upperPush v s) t ω

/-- The upper and autonomous lower observations on the physical basis. -/
def observation (t : ℝ≥0) (ω : Ω) : V × V := (C.upperPath t ω,Y t ω)

def blockPath (t : ℝ≥0) (ω : Ω) : (Fin (n+1) ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (C.upperPath t ω) (Y t ω)

theorem upperPath_initial (ω : Ω) : C.upperPath 0 ω = x :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => C.rawUpper j s v i) _
    (fun j v => (C.upper j).initial i v) ω

theorem observation_initial (ω : Ω) : C.observation 0 ω = (x,y ω) := by
  simp only [observation,C.upperPath_initial,C.lower.path_initial]

theorem upperPath_adapted : StronglyAdapted ℱ C.upperPath := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted ℱ
    (fun j s v => C.rawUpper j s v i) (fun j => ((C.upper j).equation i).adapted) t).measurable).stronglyMeasurable

theorem snd_observation_adapted_lower : StronglyAdapted 𝒢 (fun t ω => (C.observation t ω).2) :=
  C.lower.path_adapted

theorem observation_adapted : StronglyAdapted ℱ C.observation := fun t =>
  (C.upperPath_adapted t).prodMk ((C.lower.path_adapted t).mono (C.lower_to_joint t))

theorem blockPath_initial (ω : Ω) : C.blockPath 0 ω = Sum.elim x (y ω) := by
  simp only [blockPath,C.upperPath_initial,C.lower.path_initial]

theorem blockPath_adapted : StronglyAdapted ℱ C.blockPath := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  cases i with
  | inl i => exact (measurable_pi_apply i).comp (C.upperPath_adapted t).measurable
  | inr i =>
    have hy := ((C.lower.path_adapted t).mono (C.lower_to_joint t)).measurable
    exact (measurable_pi_apply i).comp hy

theorem pushes_adapted : StronglyAdapted ℱ C.upwardPush ∧ StronglyAdapted ℱ C.downwardPush := by
  have hReg (j : ℕ) := (C.upper j).individual_regulators_adapted
    (C.lowerWall_adapted_joint j) (C.upperWall_adapted_joint j)
  constructor
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      (ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (hReg j i).1) t).measurable).stronglyMeasurable
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      (ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (hReg j i).2) t).measurable).stronglyMeasurable

/-- The literal overlap property enabling arbitrary horizon readouts. -/
def UpperPatch : Prop :=
  ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
    C.rawUpper j t ω i = C.upperPath t ω i ∧
      ((C.upper j).equation i).lowerPush ω t = C.upwardPush t ω i ∧
      ((C.upper j).equation i).upperPush ω t = C.downwardPush t ω i

theorem upperPatch_of_bcPlus
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lx : ℝ≥0) (hb : LipschitzOnWith Lx b (Ioo l u)) : C.UpperPatch := by
  have hAgree := C.upper_stages_agree R Dₗ Dᵤ Lx hb
  have hMono := C.cutoff_ae_monotone
  have hp (i : Fin (n+1)) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => C.rawUpper j s v i) (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).1)
  have hl (i : Fin (n+1)) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((C.upper j).equation i).lowerPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
  have hu (i : Fin (n+1)) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((C.upper j).equation i).upperPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.2)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hp i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hl i),ae_all_iff.mpr fun i => ae_all_iff.mpr (hu i)]
    with ω hP hL hU j t ht i
  exact ⟨hP i j t ht,hL i j t ht,hU i j t ht⟩

theorem rawBlock_eq (hPatch : C.UpperPatch) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → C.rawBlock j t ω = C.blockPath t ω := by
  filter_upwards [hPatch,C.lower_patch] with ω hp hy j t ht
  funext i
  cases i with
  | inl i => exact (hp j t ht i).1
  | inr i => exact congrFun (hy j t (ht.trans (C.cutoff_le_horizon j ω))).symm i

theorem live_geometry (hPatch : C.UpperPatch) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      equalInterlaces (C.upperPath t ω) (Y t ω) ∧
        (∀ i, C.upperPath t ω i ∈ Icc l u) ∧ (∀ i, Y t ω i ∈ Ico l u) ∧
        StrictMono (Y t ω) := by
  filter_upwards [hPatch,C.lower_patch] with ω hp hy t ht
  obtain ⟨j,hj⟩ := (C.lt_lifetime_iff ω t).mp ht
  have hX : C.upperPath t ω = C.rawUpper j t ω :=
    funext fun i => (hp j t hj.le i).1.symm
  have hY := hy j t (hj.le.trans (C.cutoff_le_horizon j ω))
  rw [hX,hY]
  have hL := C.rawLower_on_cutoff j ω hj.le
  exact ⟨C.rawUpper_interlaces j ω hj.le,fun i => (C.upper j).domain i ω t,
    fun i => ⟨(hL.2 i).1,(hL.2 i).2.trans_lt (rightCap_lt C.capBase_mem.2 j)⟩,hL.1⟩

theorem continuous_live (hPatch : C.UpperPatch) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (C.observation · ω) t ∧ ContinuousAt (C.upwardPush · ω) t ∧
        ContinuousAt (C.downwardPush · ω) t := by
  have hL (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((C.upper j).equation i).lowerPush ω s) :=
    ae_all_iff.mpr fun i => ((C.upper j).equation i).continuous_lower
  have hU (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((C.upper j).equation i).upperPush ω s) :=
    ae_all_iff.mpr fun i => ((C.upper j).equation i).continuous_upper
  filter_upwards [hPatch,ae_all_iff.mpr hL,ae_all_iff.mpr hU,C.lower.path_regular C.lower_patch]
    with ω hp hl hu hy t ht
  obtain ⟨j,hj⟩ := (C.lt_lifetime_iff ω t).mp ht
  have he : ∀ᶠ s in 𝓝 t, s ≤ κ j ω := by
    filter_upwards [Iio_mem_nhds hj] with s hs
    exact hs.le
  have hX := ((C.upper j).continuous ω).continuousAt.congr_of_eventuallyEq
    (he.mono fun s hs => funext fun i => (hp j s hs i).1.symm)
  refine ⟨hX.prodMk hy.1.continuousAt,
    (continuous_pi (hl j)).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi (hu j)).continuousAt.congr_of_eventuallyEq ?_⟩
  · exact he.mono fun s hs => funext fun i => (hp j s hs i).2.1.symm
  · exact he.mono fun s hs => funext fun i => (hp j s hs i).2.2.symm

theorem contacts_on_prefix (hPatch : C.UpperPatch) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      (C.rawUpper j t ω i = lo j i ω t →
        twoRegularLowerContactGap ranked l i (C.observation t ω) = 0) ∧
      (C.rawUpper j t ω i = hi j i ω t →
        twoRegularUpperContactGap ranked u i (C.observation t ω) = 0) := by
  filter_upwards [hPatch,C.local_walls_eq_lower] with ω hp hy j t ht i
  have hx := (hp j t ht i).1
  constructor
  · intro h
    change C.upperPath t ω i - (((ranked).lower i).map (Y t ω)).getD l = 0
    rw [InterlacingWallIndices.equal_lower,Option.map_some,Option.getD_some,sub_eq_zero]
    exact hx.symm.trans (h.trans (congrFun (hy j t ht) i))
  · intro h
    change (((ranked).upper i).map (Y t ω)).getD u - C.upperPath t ω i = 0
    rw [sub_eq_zero]
    by_cases he : i = Fin.last n
    · have hk : (ranked).upper i = none := InterlacingWallIndices.equal_upper_eq_none_of_last (by simp [he])
      rw [hk,Option.map_none,Option.getD_none]
      have h₁ : hi j i ω t = u := by rw [he,upperWall_last,ContinuousMap.const_apply]
      exact (hx.symm.trans (h.trans h₁)).symm
    · obtain ⟨k,hk⟩ := all_ranked_except_last i he
      rw [hk,Option.map_some,Option.getD_some]
      have h₁ : hi j i ω t = Y t ω k :=
        (congrArg (fun f : Ω → C(ℝ≥0,ℝ) => f ω t)
          (upperWall_of_rank C.lower.raw y C.capBase u C.lower.raw_continuous j hk)).trans
          (congrFun (hy j t ht) k)
      exact (hx.symm.trans (h.trans h₁)).symm

/-- Upper moving-wall and genuine reflecting-right contacts survive
the absolutely continuous finite-horizon change of measure. -/
def reflectedContactHorizon (hPatch : C.UpperPatch)
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hBQ : ∀ i, IsBrownianReal (XB i) Q)
    (hindQ : ∀ (i : Fin (n+1)) s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (U : ℝ≥0) (hSurvive : ∀ᵐ ω ∂Q, (U : WithTop ℝ≥0) < τ ω) :
    ReflectedContactHorizon Q hBQ ℱ hXBa hindQ a b
      (twoRegularLowerContactGap ranked l) (twoRegularUpperContactGap ranked u) C.observation U :=
  ReflectedContactHorizon.of_aligned_prefixes C.upwardPush C.downwardPush
    C.pushes_adapted.1 C.pushes_adapted.2 κ lo hi
    (fun j i => (C.upperEquation j i).changeMeasure (hBQ i) (hindQ i) hac)
    (hSurvive.mono fun ω ht => Exists.imp (fun _ => le_of_lt) ((C.lt_lifetime_iff ω U).mp ht))
    (by
      intro i
      filter_upwards [hPatch.filter_mono hac.ae_le] with ω h j t ht
      exact h j t ht i)
    (by
      intro i
      filter_upwards [(C.contacts_on_prefix hPatch).filter_mono hac.ae_le] with ω h j t ht
      exact h j t ht i)

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction
