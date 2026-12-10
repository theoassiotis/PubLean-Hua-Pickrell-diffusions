module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomDeathGeometry
public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix

/-! The literal upper positions and two original regulators glued from
the compatible stopped source stages. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ ℱY : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ s) P}
  {hYL : ∀ i, StronglyAdapted ℱY (YB i)}
  {hindL : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱY s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)

set_option quotPrecheck false
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "τ" => C.jointLifetime
local notation "Y" => RandomLowerFamily.path C.lower

/-- The actual X row through the common joint lifetime. -/
def upperPath (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ywLifetimePatch (fun j s v => (S j).rawX s v i) t ω

/-- The upward moving-wall regulators of the actual X row. -/
def upperLowerPush (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).upper.equation i).lowerPush v s) t ω

/-- The downward moving-wall regulators. The final one vanishes on all
surviving prefixes, because its auxiliary right wall is artificial. -/
def upperUpperPush (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).upper.equation i).upperPush v s) t ω

def blockPath (t : ℝ≥0) (ω : Ω) : (Fin (n+1) ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (C.upperPath t ω) (Y t ω)

theorem upperPath_adapted : StronglyAdapted ℱ C.upperPath := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i =>
    (ywLifetimePatch_stronglyAdapted ℱ (fun j s v => (S j).rawX s v i)
      (fun j => ((S j).upper.equation i).adapted) t).measurable).stronglyMeasurable

theorem upperPath_initial (ω : Ω) : C.upperPath 0 ω = x :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => (S j).rawX s v i) _
    (fun j v => (S j).upper.initial i v) ω

theorem lowerPath_adapted : StronglyAdapted ℱY Y := by
  intro t
  let : MeasurableSpace Ω := ℱY t
  exact (Measurable.of_eval fun i => ((C.lower i).path_adapted t).measurable).stronglyMeasurable

theorem lowerPath_initial (ω : Ω) : Y 0 ω = y ω :=
  funext fun i => (C.lower i).path_initial ω

theorem blockPath_adapted : StronglyAdapted ℱ C.blockPath := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  cases i with
  | inl i => exact (measurable_pi_apply i).comp (C.upperPath_adapted t).measurable
  | inr i => exact (measurable_pi_apply i).comp ((C.lowerPath_adapted t).mono (C.lower_le t)).measurable

theorem blockPath_initial (ω : Ω) : C.blockPath 0 ω = Sum.elim x (y ω) := by
  simp only [blockPath,C.upperPath_initial,C.lowerPath_initial]

theorem upper_pushes_adapted :
    StronglyAdapted ℱ C.upperLowerPush ∧ StronglyAdapted ℱ C.upperUpperPush := by
  have hReg (j : ℕ) : ∀ i,
      StronglyAdapted ℱ (fun t ω => ((S j).upper.equation i).lowerPush ω t) ∧
        StronglyAdapted ℱ (fun t ω => ((S j).upper.equation i).upperPush ω t) := by
    let G := C.gaps.enlargeFiltration C.lower_le
    have hW := G.stoppedWall_adapted (S j).lower.raw j (C.charts.lower.cutoff j)
      (scalarInteriorHorizon j) (S j).lower.raw_adapted (S j).lower.raw_continuous
    exact (S j).upper.individual_regulators_adapted hW
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hW)
  constructor
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      (ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (hReg j i).1) t).measurable).stronglyMeasurable
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      (ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (hReg j i).2) t).measurable).stronglyMeasurable

/-- A single a.e. event retains all actual states and regulators
on every common closed joint prefix. -/
theorem patches_agree
    (hMono : ∀ᵐ ω ∂P, Monotone fun j => κ j ω)
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      (S j).rawX t ω i = (S k).rawX t ω i ∧
        ((S j).upper.equation i).lowerPush ω t = ((S k).upper.equation i).lowerPush ω t ∧
        ((S j).upper.equation i).upperPush ω t = ((S k).upper.equation i).upperPush ω t) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      (S j).rawX t ω i = C.upperPath t ω i ∧
        ((S j).upper.equation i).lowerPush ω t = C.upperLowerPush t ω i ∧
        ((S j).upper.equation i).upperPush ω t = C.upperUpperPush t ω i := by
  have hP (i : Fin (n+1)) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => (S j).rawX s v i) (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).1)
  have hL (i : Fin (n+1)) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).upper.equation i).lowerPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
  have hU (i : Fin (n+1)) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).upper.equation i).upperPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.2)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hP i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hL i),ae_all_iff.mpr fun i => ae_all_iff.mpr (hU i)]
    with ω hPω hLω hUω j t ht i
  exact ⟨hPω i j t ht,hLω i j t ht,hUω i j t ht⟩

/-- Direct readout of the full stopped trace for the determinant
martingale and its surviving-stage limit. -/
theorem blockPaths_eq
    (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i, (S j).rawX t ω i = C.upperPath t ω i) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → (S j).blockPath t ω = C.blockPath t ω := by
  filter_upwards [hPatch,C.rawY_eq_path] with ω hp hy j t ht
  funext i
  cases i with
  | inl i => exact hp j t ht i
  | inr i => exact congrFun (hy j t ht) i

theorem interlaces_before_lifetime
    (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → (S j).blockPath t ω = C.blockPath t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → equalInterlaces (C.upperPath t ω) (Y t ω) := by
  filter_upwards [hPatch] with ω hp t ht
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp ht
  have hx : (S j).rawX t ω = C.upperPath t ω :=
    funext fun i => congrFun (hp j t hj.le) (Sum.inl i)
  have hy : (S j).lower.raw t ω = Y t ω :=
    funext fun i => congrFun (hp j t hj.le) (Sum.inr i)
  rw [← hx,← hy]
  exact (S j).interlaces ω hj.le

theorem blockPath_continuousAt_before_lifetime
    (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → (S j).blockPath t ω = C.blockPath t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ContinuousAt (C.blockPath · ω) t := by
  filter_upwards [hPatch] with ω hp t ht
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp ht
  have hc : Continuous ((S j).blockPath · ω) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp ((S j).upper.continuous ω)
    | inr i => exact (continuous_apply i).comp ((S j).lower.raw_continuous ω)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hj] with s hs
  exact (hp j s hs.le).symm

/-- The primary source outcome, carrying the original equations on
cofinal compact prefixes, their literal patches, and exact killing. -/
structure Glued : Prop where
  clock_mono : ∀ᵐ ω ∂P, Monotone fun j => κ j ω
  patches : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
    (S j).rawX t ω i = C.upperPath t ω i ∧
      ((S j).upper.equation i).lowerPush ω t = C.upperLowerPush t ω i ∧
      ((S j).upper.equation i).upperPush ω t = C.upperUpperPush t ω i
  lifetime_eq : τ =ᵐ[P] RandomLowerFamily.lifetime C.lower C.gaps

/-- Original upper diffusion and Brownian drivers, with no inaccessible
right exit of X before the actual lower collision or physical death. -/
theorem glued_of_bcPlus (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) {k v : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k v = ⊤)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|) :
    Glued C := by
  have hg := C.stages_agree R D L hb hρ hNoise
  have hm := C.cutoff_ae_monotone (hg.mono fun _ h j k t ht => funext fun i => (h j k t ht i).1)
  exact ⟨hm,C.patches_agree hm hg,C.jointLifetime_eq_lower_of_feller R D hc hk hv hSigma⟩

theorem Glued.block_paths (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → (S j).blockPath t ω = C.blockPath t ω :=
  C.blockPaths_eq (G.patches.mono fun _ h j t ht i => (h j t ht i).1)

/-- Pair-valued observation on the same random-start basis. The lower
component stays measurable in the smaller filtration. -/
def observation (t : ℝ≥0) (ω : Ω) : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) :=
  (C.upperPath t ω,Y t ω)

theorem observation_initial (ω : Ω) : C.observation 0 ω = (x,y ω) :=
  Prod.ext (C.upperPath_initial ω) (C.lowerPath_initial ω)

theorem observation_adapted : StronglyAdapted ℱ C.observation := fun t =>
  (C.upperPath_adapted t).prodMk ((C.lowerPath_adapted t).mono (C.lower_le t))

theorem observation_lower_adapted : StronglyAdapted ℱY (fun t ω => (C.observation t ω).2) :=
  C.lowerPath_adapted

theorem blockPath_eq_observation (t : ℝ≥0) (ω : Ω) :
    C.blockPath t ω = Sum.elim (C.observation t ω).1 (C.observation t ω).2 := rfl

theorem Glued.observation_continuousAt (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ContinuousAt (C.observation · ω) t := by
  filter_upwards [C.blockPath_continuousAt_before_lifetime G.block_paths] with ω h t ht
  have hX : Continuous (fun z : (Fin (n+1) ⊕ Fin (n+1)) → ℝ => fun i : Fin (n+1) => z (Sum.inl i)) :=
    continuous_pi fun i => continuous_apply (Sum.inl i)
  have hY : Continuous (fun z : (Fin (n+1) ⊕ Fin (n+1)) → ℝ => fun i : Fin (n+1) => z (Sum.inr i)) :=
    continuous_pi fun i => continuous_apply (Sum.inr i)
  exact (hX.continuousAt.comp (h t ht)).prodMk (hY.continuousAt.comp (h t ht))

theorem Glued.regulators_continuousOn (G : Glued C) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < τ ω →
      ContinuousOn (C.upperLowerPush · ω) (Iic T) ∧ ContinuousOn (C.upperUpperPush · ω) (Iic T) := by
  have hC (j : ℕ) (i : Fin (n+1)) :=
    ((S j).upper.equation i).continuous_lower.and ((S j).upper.equation i).continuous_upper
  filter_upwards [G.patches,ae_all_iff.mpr fun j => ae_all_iff.mpr (hC j)] with ω hp hc T ht
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω T).mp ht
  constructor
  · apply ContinuousOn.congr
      (continuous_pi (fun i => (hc j i).1)).continuousOn
    exact fun s hs => funext fun i => (hp j s (hs.trans hj.le) i).2.1.symm
  · apply ContinuousOn.congr
      (continuous_pi (fun i => (hc j i).2)).continuousOn
    exact fun s hs => funext fun i => (hp j s (hs.trans hj.le) i).2.2.symm

/-- The actual stopped state law, killed upon lower collision or the
first source absorbing exit. -/
def killedLaw (t : ℝ≥0) : Measure ((Fin (n+1) ⊕ Fin (n+1)) → ℝ) :=
  Measure.map (C.blockPath t) (P.restrict {ω | (t : WithTop ℝ≥0) < τ ω})

theorem Glued.killedLaw_eq_source_event (G : Glued C) (t : ℝ≥0) :
    C.killedLaw t = Measure.map (C.blockPath t) (P.restrict
      ((collisionEvent Y t)ᶜ ∩ {ω | ∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω})) := by
  unfold killedLaw
  congr 1
  apply Measure.restrict_congr_set
  exact (C.lt_jointLifetime_iff_no_collision G.lifetime_eq).mono fun _ h => propext (h t)

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.RandomStageSequence
