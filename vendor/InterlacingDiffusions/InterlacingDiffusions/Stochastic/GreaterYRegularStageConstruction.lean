module

public import InterlacingDiffusions.Stochastic.GreaterYRegularStageLifetime
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch

/-! Constructing and patching the greater-Y regular compact stages on the
original Brownian basis. The lower row is genuinely reflected at both
physical endpoints and dies only at its first collision. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a d l u y)
  (δ : ℕ → ℝ) (x : Fin n → ℝ)
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun z => Real.sqrt (2*a z)) b l u (scalarInteriorHorizon j)
    (lower G (δ j) (scalarInteriorHorizon j)) (upper G (δ j) (scalarInteriorHorizon j))
    (fun i _ => x i))

local notation "κ" => (fun j => clock G (δ j) (scalarInteriorHorizon j))
local notation "lo" => (fun j => lower G (δ j) (scalarInteriorHorizon j))
local notation "hi" => (fun j => upper G (δ j) (scalarInteriorHorizon j))
local notation "σ" => (fun z => Real.sqrt (2*a z))

/-- Actual upper paths at each compact lower stage. -/
def rawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ := (S j).equation i |>.path t ω

/-- Upper equations and both individual moving pushes agree on every
common lower prefix, on one full-probability event. -/
theorem stages_agree (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u, (σ z-σ v)^2 ≤ (K : ℝ)*|z-v|)
    (hδ : ∀ j, 0 < δ j) (hgap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      rawX G δ x S j t ω i = rawX G δ x S k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
  suffices h : ∀ j k, ∀ᵐ ω ∂P, ∀ i, ∀ t ≤ min (κ j ω) (κ k ω),
      rawX G δ x S j t ω i = rawX G δ x S k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (h j)] with ω hω j k t ht i
    exact hω j k i t ht
  intro j k
  apply ae_all_iff.mpr
  intro i
  let q := interlacingGapSensor (δ j) G.path
  let r := interlacingGapSensor (δ k) G.path
  let w : ℝ≥0 → Ω → ℝ := fun t ω => min (q t ω) (r t ω)
  let T := min (scalarInteriorHorizon j) (scalarInteriorHorizon k)
  let η := boundedClosedExitTime w T
  have hη (ω : Ω) : η ω = min (κ j ω) (κ k ω) :=
    boundedClosedExitTime_min_sensor_horizon q r _ _ ω
  have hL : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → lo j i ω t = lo k i ω t := by
    apply Eventually.of_forall
    intro ω t ht
    rw [hη] at ht
    exact congrFun ((walls_eq_path G _ _ ω (ht.trans (min_le_left _ _))).trans
      (walls_eq_path G _ _ ω (ht.trans (min_le_right _ _))).symm) i.castSucc
  have hU : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → hi j i ω t = hi k i ω t := by
    apply Eventually.of_forall
    intro ω t ht
    rw [hη] at ht
    exact congrFun ((walls_eq_path G _ _ ω (ht.trans (min_le_left _ _))).trans
      (walls_eq_path G _ _ ω (ht.trans (min_le_right _ _))).symm) i.succ
  let A := ((S j).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le w T ω).trans (min_le_left _ _))
    (lo k i) (hi k i) hL hU
  let C := ((S k).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le w T ω).trans (min_le_right _ _))
    (lo k i) (hi k i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hq := interlacingGapControl_process ℱ (δ j) G.path G.adapted G.continuous
  have hr := interlacingGapControl_process ℱ (δ k) G.path G.adapted G.continuous
  have hwa : StronglyAdapted ℱ w := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hq.2.2.1 t).prodMk (hr.2.2.1 t))
  have hwc : ∀ᵐ ω ∂P, Continuous (fun t => w t ω) :=
    Eventually.of_forall fun ω => (hq.2.2.2 ω).min (hr.2.2.2 ω)
  have h := A.path_push_unique_of_contact C hwa hwc scalarLinearYWModulus K
    (fun z hz v hv _ => hN z hz v hv)
    (Eventually.of_forall fun ω t _ => (S j).domain i ω t)
    (Eventually.of_forall fun ω t _ => (S k).domain i ω t) L hb
    (Eventually.of_forall fun ω => ((S j).initial i ω).trans ((S k).initial i ω).symm)
    (Eventually.of_forall fun ω t _ => walls_strictMono G (hδ k) (hgap k) _ ω t i.castSucc_lt_succ)
  exact h.mono fun ω hω t ht => hω t (ht.trans_eq (hη ω).symm)

/-- Upper path glued from the actual compact equations. -/
def path (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatch (fun j s v => rawX G δ x S j s v i) t ω

def lowerPush (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s) t ω

def upperPush (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ywLifetimePatchedUpper (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s) t ω

local notation "X" => path G δ x S
local notation "Lpush" => lowerPush G δ x S
local notation "Upush" => upperPush G δ x S

theorem path_adapted : StronglyAdapted ℱ X := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted ℱ _
    (fun j => ((S j).equation i).adapted) t).measurable).stronglyMeasurable

theorem path_initial (ω : Ω) : X 0 ω = x :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => rawX G δ x S j s v i) _
    (fun j v => (S j).initial i v) ω

theorem patches_agree
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      rawX G δ x S j t ω i = rawX G δ x S k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      rawX G δ x S j t ω i = X t ω i ∧
        ((S j).equation i).lowerPush ω t = Lpush t ω i ∧
        ((S j).equation i).upperPush ω t = Upush t ω i := by
  have hp (i : Fin n) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => rawX G δ x S j s v i) (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).1)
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
/-- Constructed genuine upper stages, retaining the actual two moving
pushes through the physical lower collision lifetime. -/
structure StageConstruction where
  delta : ℕ → ℝ
  prefixes : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b l u
    (scalarInteriorHorizon j) (lower G (delta j) (scalarInteriorHorizon j))
    (upper G (delta j) (scalarInteriorHorizon j)) (fun i _ => x i)
  delta_pos : ∀ j, 0 < delta j
  delta_antitone : Antitone delta
  delta_zero : Tendsto delta atTop (𝓝 0)
  gap : ∀ j (i : Fin n), 2*delta j ≤ y i.succ-y i.castSucc
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock G (delta j) (scalarInteriorHorizon j) ω → ∀ i,
    rawX G delta x prefixes j t ω i = path G delta x prefixes t ω i ∧
      ((prefixes j).equation i).lowerPush ω t = lowerPush G delta x prefixes t ω i ∧
      ((prefixes j).equation i).upperPush ω t = upperPush G delta x prefixes t ω i

omit δ S in
theorem exists_stageConstruction
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hy : StrictMono y) (hxy : greaterYInterlaces x y)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    Nonempty (StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G x) := by
  obtain ⟨ε,hε,hm,hzero,hgap⟩ := DualInterlacingClock.exists_gapSequence hy
  obtain ⟨K,hbc,hσ,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dₗ Dᵤ L hb
  have hS (j : ℕ) := exists_prefixes (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    G (ε j) (scalarInteriorHorizon j) x hlu (hε j) (hgap j) hxy L K hbc hσ hN
    (fun N _ hN => hNull N hN)
  let J (j : ℕ) := (hS j).some
  have hAgree := stages_agree G ε x J L K hbc hN hε hgap
  have hMono : ∀ᵐ ω ∂P, Monotone (fun j => clock G (ε j) (scalarInteriorHorizon j) ω) :=
    Eventually.of_forall (clocks_monotone G ε hε hm hgap)
  exact ⟨⟨ε,J,hε,hm,hzero,hgap,patches_agree G ε x J hMono hAgree⟩⟩

omit G δ S in
/-- All lower reflected equations and all moving-gap upper equations are
constructed from regular endpoint data on the original supplied drivers. -/
theorem exists_source_stageConstruction
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hy : StrictMono y) (hyD : ∀ i, y i ∈ Icc l u) (hxy : greaterYInterlaces x y)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    ∃ E : ScalarTwoRegularExtension a b l u,
      ∃ G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a E.dualDrift l u y,
        Nonempty (StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G x) := by
  obtain ⟨E,⟨G⟩⟩ := PhysicalReflectedLowerRow.exists_dual_of_bcPlus
    (B := YB) (hB := hYB) (hBa := hYBa) (hind := hindY) R hlu Dₗ Dᵤ hyD hNull
  exact ⟨E,G,exists_stageConstruction G x R hlu Dₗ Dᵤ L hb hy hxy hNull⟩

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
