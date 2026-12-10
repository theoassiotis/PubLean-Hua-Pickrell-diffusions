module

public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch

/-! Actual random compact upper paths and their two individual moving
regulators glue on the physical lower collision prefixes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : EqualFiniteMixedRandomStage.LowerFamily P YB hYB ℱ hYBa hindY a d l u y)
  (J : EqualRegularLeftStage.RandomStageGaps ℱ y) (ξ : Fin n → Ω → ℝ)
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun z => Real.sqrt (2*a z)) b l u (scalarInteriorHorizon j)
    (fun i => stoppedWall G J j i.castSucc)
    (fun i => stoppedWall G J j i.succ) ξ)

local notation "κ" => (fun j => clock G J j)
local notation "lo" => (fun j (i : Fin n) => stoppedWall G J j i.castSucc)
local notation "hi" => (fun j (i : Fin n) => stoppedWall G J j i.succ)
local notation "σ" => (fun z => Real.sqrt (2*a z))

/-- Actual upper paths at each compact lower stage. -/
def rawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ := (S j).equation i |>.path t ω

/-- Upper equations and both individual moving pushes agree on every
common lower prefix, on one full-probability event. -/
theorem stages_agree (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u, (σ z-σ v)^2 ≤ (K : ℝ)*|z-v|)
    (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      rawX G J ξ S j t ω i = rawX G J ξ S k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
  suffices h : ∀ j k, ∀ᵐ ω ∂P, ∀ i, ∀ t ≤ min (κ j ω) (κ k ω),
      rawX G J ξ S j t ω i = rawX G J ξ S k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (h j)] with ω hω j k t ht i
    exact hω j k i t ht
  intro j k
  apply ae_all_iff.mpr
  intro i
  let q := sensor G J j
  let r := sensor G J k
  let w : ℝ≥0 → Ω → ℝ := fun t ω => min (q t ω) (r t ω)
  let T := min (scalarInteriorHorizon j) (scalarInteriorHorizon k)
  let η := boundedClosedExitTime w T
  have hη (ω : Ω) : η ω = min (κ j ω) (κ k ω) :=
    boundedClosedExitTime_min_sensor_horizon q r _ _ ω
  have hL : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → lo j i ω t = lo k i ω t := by
    filter_upwards [hPatch] with ω hp t ht
    rw [hη] at ht
    have hj := ht.trans (min_le_left _ _)
    have hk := ht.trans (min_le_right _ _)
    change G.raw j (min t (κ j ω)) ω i.castSucc = G.raw k (min t (κ k ω)) ω i.castSucc
    rw [min_eq_left hj,min_eq_left hk]
    exact congrFun ((hp j t (hj.trans (clock_le_horizon G J j ω))).symm.trans
      (hp k t (hk.trans (clock_le_horizon G J k ω)))) i.castSucc
  have hU : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → hi j i ω t = hi k i ω t := by
    filter_upwards [hPatch] with ω hp t ht
    rw [hη] at ht
    have hj := ht.trans (min_le_left _ _)
    have hk := ht.trans (min_le_right _ _)
    change G.raw j (min t (κ j ω)) ω i.succ = G.raw k (min t (κ k ω)) ω i.succ
    rw [min_eq_left hj,min_eq_left hk]
    exact congrFun ((hp j t (hj.trans (clock_le_horizon G J j ω))).symm.trans
      (hp k t (hk.trans (clock_le_horizon G J k ω)))) i.succ
  let A := ((S j).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le w T ω).trans (min_le_left _ _))
    (lo k i) (hi k i) hL hU
  let C := ((S k).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le w T ω).trans (min_le_right _ _))
    (lo k i) (hi k i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hqa := sensor_adapted G J j
  have hra := sensor_adapted G J k
  have hwa : StronglyAdapted ℱ w := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hqa t).prodMk (hra t))
  have hwc : ∀ᵐ ω ∂P, Continuous (fun t => w t ω) :=
    Eventually.of_forall fun ω => (sensor_continuous G J j ω).min (sensor_continuous G J k ω)
  have h := A.path_push_unique_of_contact C hwa hwc scalarLinearYWModulus K
    (fun z hz v hv _ => hN z hz v hv)
    (Eventually.of_forall fun ω t _ => (S j).domain i ω t)
    (Eventually.of_forall fun ω t _ => (S k).domain i ω t) L hb
    (Eventually.of_forall fun ω => ((S j).initial i ω).trans ((S k).initial i ω).symm)
    (Eventually.of_forall fun ω t _ => stoppedWalls_separated G J k i ω t)
  exact h.mono fun ω hω t ht => hω t (ht.trans_eq (hη ω).symm)

/-- Upper path glued from the actual compact equations. -/
def path (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatch (fun j s v => rawX G J ξ S j s v i) t ω

def lowerPush (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s) t ω

def upperPush (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatchedUpper (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s) t ω

local notation "X" => path G J ξ S
local notation "Lpush" => lowerPush G J ξ S
local notation "Upush" => upperPush G J ξ S

theorem path_adapted : StronglyAdapted ℱ X := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted ℱ _
    (fun j => ((S j).equation i).adapted) t).measurable).stronglyMeasurable

theorem path_initial (ω : Ω) : X 0 ω = fun i => ξ i ω :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => rawX G J ξ S j s v i) _
    (fun j v => (S j).initial i v) ω

theorem patches_agree
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      rawX G J ξ S j t ω i = rawX G J ξ S k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      rawX G J ξ S j t ω i = X t ω i ∧
        ((S j).equation i).lowerPush ω t = Lpush t ω i ∧
        ((S j).equation i).upperPush ω t = Upush t ω i := by
  have hp (i : Fin n) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => rawX G J ξ S j s v i) (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).1)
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



/-- All three patched upper quantities agree with every actual equation
on its common lower prefix. The only consistency input is same-driver
uniqueness for the original lower coefficients. -/
theorem patches_agree_of_coefficients (hlu : l < u) (Lσ Ld L K : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hd : LipschitzOnWith Ld d (Icc l u))
    (hb : LipschitzOnWith L b (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u, (σ z-σ v)^2 ≤ (K : ℝ)*|z-v|)
    :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      rawX G J ξ S j t ω i = path G J ξ S t ω i ∧
        ((S j).equation i).lowerPush ω t = lowerPush G J ξ S t ω i ∧
        ((S j).equation i).upperPush ω t = upperPush G J ξ S t ω i :=
  patches_agree G J ξ S
    (clocks_ae_monotone G J hlu Lσ Ld hσ hd)
    (stages_agree G J ξ S L K hb hN (GreaterYRegularRandomStage.path_ae_eq_raw G hlu Lσ Ld hσ hd))

omit S in
/-- Construct every upper stage against the prescribed physical lower
family, retaining both genuine moving-wall regulators. -/
theorem exists_upperStages (hlu : l ≤ u) (L K : ℝ≥0)
    (hb : LipschitzOnWith L b (Icc l u)) (hσc : ContinuousOn σ (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u, (σ z-σ v)^2 ≤ (K : ℝ)*|z-v|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hξ : ∀ i, StronglyMeasurable[ℱ 0] (ξ i))
    (hxy : ∀ ω, greaterYInterlaces (fun i => ξ i ω) (y ω))
    :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b l u
      (scalarInteriorHorizon j) (lo j) (hi j) ξ) := by
  have hS (j : ℕ) : Nonempty (CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b l u
      (scalarInteriorHorizon j) (lo j) (hi j) ξ) := by
    exact exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull b σ l u hlu
      L hb hσc scalarLinearYWModulus K (fun z hz v hv _ => hN z hz v hv)
      ξ hξ (lo j) (hi j)
      (fun i => stoppedWall_adapted G J j i.castSucc)
      (fun i => stoppedWall_adapted G J j i.succ)
      (scalarInteriorHorizon j)
      (fun i ω t _ => stoppedWalls_separated G J j i ω t)
      (fun i ω => by simpa only [stoppedWall_initial] using (hxy ω i).1)
      (fun i ω => by simpa only [stoppedWall_initial] using (hxy ω i).2)
      (fun i ω t _ => ⟨(stoppedWall_domain G J j i.castSucc ω t).1,
        (stoppedWall_domain G J j i.succ ω t).2⟩)
  exact ⟨fun j => (hS j).some⟩

end InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage
