module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageLifetime
public import InterlacingDiffusions.Stochastic.RegularOneWallConstruction

/-! Constructing actual compact upper stages with the original coefficients.
Endpoint extensions are used only to obtain deterministic compact bounds. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

/-- Original coefficients on each closed right-reflecting chart satisfy the
compact uniqueness bounds. No global boundedness at the opposite end is used. -/
theorem exists_closed_coefficients {a b : ℝ → ℝ} {I : Set ℝ} {wall : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (E : ScalarOneWallExhaustion I false wall) (j : ℕ)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) :
    ∃ K : ℝ≥0, LipschitzOnWith L b (Icc (E.cutoff j) wall) ∧
      ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc (E.cutoff j) wall) ∧
      ∀ z ∈ Icc (E.cutoff j) wall, ∀ v ∈ Icc (E.cutoff j) wall,
        (Real.sqrt (2*a z)-Real.sqrt (2*a v))^2 ≤ (K : ℝ)*|z-v| := by
  obtain ⟨A⟩ := E.exists_twoRegularExtension_of_bcPlus R D j
  let g (r : ℝ) := Real.sqrt (2*A.diffusion r)
  have hg : ContDiffOn ℝ 1 g univ :=
    (contDiffOn_const.mul A.regular.diffusion).sqrt (fun z hz =>
      (mul_pos (by norm_num) (A.regular.positive z hz)).ne')
  have hgc := (hg.continuousOn_deriv_of_isOpen isOpen_univ le_rfl).mono
    (subset_univ (Icc (E.cutoff j) wall))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hLip : LipschitzOnWith C.toNNReal g (Icc (E.cutoff j) wall) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun z _ => (hg.differentiableOn_one z (mem_univ _)).differentiableAt univ_mem)
      (fun z hz => NNReal.coe_le_coe.mp ((hC z hz).trans (Real.le_coe_toNNReal C)))
      (convex_Icc _ _)
  have hbc : ContinuousOn b (Icc (E.cutoff j) wall) :=
    (A.regular.drift.mono (subset_univ _)).congr (fun _ hz => (A.drift_eq hz).symm)
  have heq : EqOn g (fun z => Real.sqrt (2*a z)) (Icc (E.cutoff j) wall) := fun _ hz =>
    congrArg (fun r => Real.sqrt (2*r)) (A.diffusion_eq hz)
  have hσ : LipschitzOnWith C.toNNReal (fun z => Real.sqrt (2*a z)) (Icc (E.cutoff j) wall) :=
    fun z hz v hv => by rw [← heq hz,← heq hv]; exact hLip hz hv
  refine ⟨C.toNNReal^2*(wall-E.cutoff j).toNNReal,?_,hσ.continuousOn,
    ScalarStartLaw.fixedWall_noise_linearModulus (E.wall_gap j).le C.toNNReal hσ⟩
  have hbI : LipschitzOnWith L b (Ioo (E.cutoff j) wall) :=
    hb.mono fun z hz => E.inside j ⟨hz.1.le,hz.2⟩
  rw [← closure_Ioo (E.wall_gap j).ne] at hbc ⊢
  exact hbI.closure hbc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Fin (n+1) → ℝ} (G : LowerRow ℱ n I wall (fun _ => y))
  (E : ScalarOneWallExhaustion I false wall)

private theorem gapControl_le {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    {z : Fin (n+1) → ℝ} (hz : StrictMono z) : adjacentGapControl δ z ≤ adjacentGapControl ε z := by
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max le_rfl
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hz i.castSucc_lt_succ).le) hδ hδε

/-- Smaller gaps, more distant left cutoffs and larger time caps yield later
stages. This is a pathwise statement and includes physical right-wall contact. -/
theorem clock_mono {δ ε l r : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hδε : δ ≤ ε) (hrl : r ≤ l)
    (hgap : ∀ i : Fin n, 2*ε ≤ y i.succ-y i.castSucc)
    {T U : ℝ≥0} (hTU : T ≤ U) (ω : Ω) : clock G ε l T ω ≤ clock G δ r U ω := by
  by_contra! hbad
  let s := clock G δ r U ω
  have hsT : s < T := hbad.trans_le (clock_le_horizon G _ _ _ ω)
  have hmono := strictMono_through G hε (fun _ => hgap) T ω s hbad.le
  have hbefore := boundedClosedExitTime_before (sensor G ε l) T ω s hbad
  have htouch := boundedClosedExitTime_touch (sensor G δ r) U ω
    (sensor_continuous G δ r ω) (hsT.trans_le hTU)
  have hparts : 0 < interlacingGapSensor ε G.path s ω ∧
      0 < regularWallVectorSensor (fun _ : Fin (n+1) => false) (fun _ => true) l wall (G.path s ω) :=
    lt_min_iff.mp hbefore
  have hg : 0 < interlacingGapSensor δ G.path s ω := by
    have hle := gapControl_le hδ hδε hmono
    have hq := hparts.1
    change 0 < 1-adjacentGapControl ε (G.path s ω) at hq
    change 0 < 1-adjacentGapControl δ (G.path s ω)
    linarith
  have hx : 0 < regularWallVectorSensor (fun _ : Fin (n+1) => false) (fun _ => true) r wall (G.path s ω) := by
    apply regularWallVectorSensor_pos_iff.mpr
    intro i
    have h := regularWallVectorSensor_pos_iff.mp hparts.2 i
    exact ⟨fun _ => hrl.trans_lt (h.1 rfl),fun h => Bool.noConfusion h⟩
  exact (not_le_of_gt (lt_min hg hx)) htouch

variable (δ : ℕ → ℝ) (x : Fin n → ℝ)
  {a b : ℝ → ℝ} {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun z => Real.sqrt (2*a z)) b (E.cutoff j) wall (scalarInteriorHorizon j)
    (lower G (δ j) (E.cutoff j) (scalarInteriorHorizon j))
    (upper G (δ j) (E.cutoff j) (scalarInteriorHorizon j)) (fun i _ => x i))

local notation "κ" => (fun j => clock G (δ j) (E.cutoff j) (scalarInteriorHorizon j))
local notation "lo" => (fun j => lower G (δ j) (E.cutoff j) (scalarInteriorHorizon j))
local notation "hi" => (fun j => upper G (δ j) (E.cutoff j) (scalarInteriorHorizon j))
local notation "σ" => (fun z => Real.sqrt (2*a z))

def rawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ := ((S j).equation i).path t ω

def path (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatch (fun j s v => rawX G E δ x S j s v i) t ω

def lowerPush (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s) t ω

def upperPush (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatchedUpper (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s) t ω

/-- Same original upper Brownian drivers imply agreement of both upper
regulators as well as the paths on all overlapping physical lower prefixes. -/
theorem stages_agree (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hδ : ∀ j, 0 < δ j) (hgap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      rawX G E δ x S j t ω i = rawX G E δ x S k t ω i ∧
      ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
      ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
  suffices h : ∀ j k, ∀ᵐ ω ∂P, ∀ i, ∀ t ≤ min (κ j ω) (κ k ω),
      rawX G E δ x S j t ω i = rawX G E δ x S k t ω i ∧
      ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
      ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (h j)] with ω hω j k t ht i
    exact hω j k i t ht
  intro j k
  apply ae_all_iff.mpr
  intro i
  let q := sensor G (δ j) (E.cutoff j)
  let r := sensor G (δ k) (E.cutoff k)
  let w : ℝ≥0 → Ω → ℝ := fun t ω => min (q t ω) (r t ω)
  let T := min (scalarInteriorHorizon j) (scalarInteriorHorizon k)
  let η := boundedClosedExitTime w T
  have hη (ω : Ω) : η ω = min (κ j ω) (κ k ω) :=
    boundedClosedExitTime_min_sensor_horizon q r _ _ ω
  have hL : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → lo j i ω t = lo k i ω t := by
    apply Eventually.of_forall
    intro ω t ht
    rw [hη] at ht
    exact congrFun ((walls_eq_path G _ _ _ ω t (ht.trans (min_le_left _ _))).trans
      (walls_eq_path G _ _ _ ω t (ht.trans (min_le_right _ _))).symm) i.castSucc
  have hU : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → hi j i ω t = hi k i ω t := by
    apply Eventually.of_forall
    intro ω t ht
    rw [hη] at ht
    exact congrFun ((walls_eq_path G _ _ _ ω t (ht.trans (min_le_left _ _))).trans
      (walls_eq_path G _ _ _ ω t (ht.trans (min_le_right _ _))).symm) i.succ
  let A := ((S j).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le w T ω).trans (min_le_left _ _))
    (lo k i) (hi k i) hL hU
  let C := ((S k).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le w T ω).trans (min_le_right _ _))
    (lo k i) (hi k i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hwa : StronglyAdapted ℱ w := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((sensor_adapted G _ _ t).prodMk (sensor_adapted G _ _ t))
  have hwc : ∀ᵐ ω ∂P, Continuous (fun t => w t ω) :=
    Eventually.of_forall fun ω => (sensor_continuous G _ _ ω).min (sensor_continuous G _ _ ω)
  obtain ⟨K,hbc,_,hN⟩ := exists_closed_coefficients R D E (max j k) L hb
  have h := A.path_push_unique_of_contact C hwa hwc scalarLinearYWModulus K
    (fun z hz v hv _ => hN z hz v hv)
    (Eventually.of_forall fun ω t _ => E.chart_mono (le_max_left j k) ((S j).domain i ω t))
    (Eventually.of_forall fun ω t _ => E.chart_mono (le_max_right j k) ((S k).domain i ω t)) L hbc
    (Eventually.of_forall fun ω => ((S j).initial i ω).trans ((S k).initial i ω).symm)
    (Eventually.of_forall fun ω t _ =>
      strictMono_through G (hδ k) (fun _ => hgap k) _ ω _ (min_le_right t _) i.castSucc_lt_succ)
  exact h.mono fun ω hω t ht => hω t (ht.trans_eq (hη ω).symm)

theorem path_adapted : StronglyAdapted ℱ (path G E δ x S) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted ℱ _
    (fun j => ((S j).equation i).adapted) t).measurable).stronglyMeasurable

theorem path_initial (ω : Ω) : path G E δ x S 0 ω = x :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => rawX G E δ x S j s v i) _
    (fun j v => (S j).initial i v) ω

theorem patches_agree
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      rawX G E δ x S j t ω i = rawX G E δ x S k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      rawX G E δ x S j t ω i = path G E δ x S t ω i ∧
        ((S j).equation i).lowerPush ω t = lowerPush G E δ x S t ω i ∧
        ((S j).equation i).upperPush ω t = upperPush G E δ x S t ω i := by
  have hp (i : Fin n) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => rawX G E δ x S j s v i) (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).1)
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

omit δ S in
/-- Constructed original-driver compact equations and both genuine moving
regulators, patched consistently to the exact lower collision lifetime. -/
structure StageConstruction where
  delta : ℕ → ℝ
  prefixes : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
    (E.cutoff j) wall (scalarInteriorHorizon j)
    (lower G (delta j) (E.cutoff j) (scalarInteriorHorizon j))
    (upper G (delta j) (E.cutoff j) (scalarInteriorHorizon j)) (fun i _ => x i)
  delta_pos : ∀ j, 0 < delta j
  delta_antitone : Antitone delta
  delta_zero : Tendsto delta atTop (𝓝 0)
  gap : ∀ j (i : Fin n), 2*delta j ≤ y i.succ-y i.castSucc
  patch : ∀ᵐ ω ∂P, ∀ j t,
    t ≤ clock G (delta j) (E.cutoff j) (scalarInteriorHorizon j) ω → ∀ i,
      rawX G E delta x prefixes j t ω i = path G E delta x prefixes t ω i ∧
      ((prefixes j).equation i).lowerPush ω t = lowerPush G E delta x prefixes t ω i ∧
      ((prefixes j).equation i).upperPush ω t = upperPush G E delta x prefixes t ω i

omit δ S in
theorem exists_stageConstruction (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hy : StrictMono y) (hleft : ∀ j i, E.cutoff j ≤ y i)
    (hside : ∀ z ∈ I, z < wall) (hxy : greaterYInterlaces x y)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    Nonempty (StageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G E x) := by
  obtain ⟨ε,hε,hm,hzero,hgap⟩ := DualInterlacingClock.exists_gapSequence hy
  have hS (j : ℕ) : Nonempty (CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
      (E.cutoff j) wall (scalarInteriorHorizon j)
      (lower G (ε j) (E.cutoff j) (scalarInteriorHorizon j))
      (upper G (ε j) (E.cutoff j) (scalarInteriorHorizon j)) (fun i _ => x i)) := by
    obtain ⟨K,hbc,hσ,hN⟩ := exists_closed_coefficients R D E j L hb
    exact exists_prefixes G (ε j) (E.cutoff j) (scalarInteriorHorizon j) x (E.wall_gap j)
      (hε j) (fun _ => hgap j) (fun _ => hleft j) hside (fun _ => hxy) L K hbc hσ hN
      (fun N _ hN => hNull N hN)
  let J (j : ℕ) := (hS j).some
  have hAgree := stages_agree G E ε x J R D L hb hε hgap
  have hMono : ∀ᵐ ω ∂P, Monotone (fun j => clock G (ε j) (E.cutoff j) (scalarInteriorHorizon j) ω) := by
    apply Eventually.of_forall
    intro ω j k hjk
    exact clock_mono G (hε k) (hε j) (hm hjk) (E.ordered j k hjk) (hgap j)
      (scalarInteriorHorizon_monotone hjk) ω
  exact ⟨⟨ε,J,hε,hm,hzero,hgap,patches_agree G E ε x J hMono hAgree⟩⟩

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
