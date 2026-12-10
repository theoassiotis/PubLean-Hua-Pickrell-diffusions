module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomSuppliedOriginalPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularInteriorPrefix
public import InterlacingDiffusions.Stochastic.NonregularPhysicalEdgePush

/-! On a compact interior chart the actual finite mixed construction
retains the original joint equations, drivers and separate upper
pushes. The physical endpoints are outside this earlier chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 m} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ d d' : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0,ℝ)} {τ : Ω → ℝ≥0}

/-- A prefix with no physical push is the same unreflected equation
with any drift agreeing along the actual stopped path. -/
def ReflectedPrefixEquation.toUnreflected_of_zeroPush
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ d lower upper τ)
    (hDrift : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, d (S.path t ω) = d' (S.path t ω))
    (hZero : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.lowerPush ω t = 0 ∧ S.upperPush ω t = 0) :
    UnreflectedPrefixEquation P B hB ℱ hBa hind σ d' τ where
  path := S.path
  noise := S.noise
  drift := S.drift
  adapted := S.adapted
  continuous_path := S.continuous_path
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted := S.drift_adapted
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := S.noise_prefix
  drift_prefix := by
    filter_upwards [S.drift_prefix,hDrift] with ω hp hd t ht
    exact (hp t ht).trans (hd t ht)
  integral_equation := by
    filter_upwards [S.integral_equation,hZero] with ω he hz t ht
    simpa only [(hz t ht).1,(hz t ht).2,sub_zero] using he t ht

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction

open TwoRegularJointRandomStage
open EqualRegularLeftStage.CompactStage (stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 ℱ : Filtration ℝ≥0 m}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindY : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ) (YB := YB) (hYB := hYB)
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB)
    (hXBa := hXBa) (hindX := hindX) a b d l u x y)
  {hYJ : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindYJ : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}

local notation "Row" => Fin (n+1) → ℝ
local notation "Pair" => Row × Row
local notation "κ" => C.cutoff
local notation "τ" => C.lifetime
local notation "Z" => C.observation
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "B" => Sum.elim XB YB
local notation "hB" => stageBrownian_isBrownian (hXB := hXB) (hYB := hYB)
local notation "hBa" => stageBrownian_adapted (hXBa := hXBa) (hYBa := hYJ)
local notation "hind" => stageBrownian_increment (hindX := hindX) (hindY := hindYJ)
local notation "lo" => wallPath C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "hi" => upperWall C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "λL" => (fun _ : Ω => ContinuousMap.const ℝ≥0 l)
local notation "λU" => (fun _ : Ω => ContinuousMap.const ℝ≥0 u)

include hYJ hindYJ in
/-- The stopped interior chart prefixes of the actual finite mixed pair
use both original Brownian rows on the original joint filtration. The
dual left regulator, and the primal right regulator, cannot increase
inside this chart. The lower starting coordinates need only be inside
the chart almost surely under their actual initial law. -/
theorem exists_interiorChartPrefixData
    (hPatch : C.UpperPatch)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hd : EqOn d (fun r => deriv a r-b r) (Ioo l u))
    {r s : ℝ} (hI : Icc r s ⊆ Ioo l u)
    (hX0 : ∀ i, x i ∈ Ioo r s) (hY0 : ∀ᵐ ω ∂P, ∀ i, y ω i ∈ Ioo r s)
    {T : ℝ≥0} (hT : 0 < T) :
    Nonempty (TwoLevelInteriorChartPrefixData P ℱ B hB hBa hind a b w Z
      C.upwardPush C.downwardPush κ τ r s T) := by
  let raw (j : ℕ) (t : ℝ≥0) (ω : Ω) : Pair := (C.rawUpper j t ω,C.lower.raw j t ω)
  have hRawA (j : ℕ) : StronglyAdapted ℱ (raw j) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    have hx : Measurable (fun ω => C.rawUpper j t ω) :=
      Measurable.of_eval fun i => (((C.upper j).equation i).adapted t).measurable
    exact (hx.prodMk ((C.lower.raw_adapted j t).mono (C.lower_to_joint t)).measurable).stronglyMeasurable
  have hRawC (j : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => raw j t ω) :=
    Eventually.of_forall fun ω => ((C.upper j).continuous ω).prodMk (C.lower.raw_continuous j ω)
  have hEq : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → raw j t ω = Z t ω := by
    filter_upwards [hPatch,C.lower_patch] with ω hx hy j t ht
    exact Prod.ext (funext fun i => (hx j t ht i).1)
      (hy j t (ht.trans (C.cutoff_le_horizon j ω))).symm
  have hStopκ (j : ℕ) : IsStoppingTime ℱ (fun ω => (κ j ω : WithTop ℝ≥0)) :=
    fun t => C.lower_to_joint t _ (C.cutoff_isStoppingTime_lower j t)
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor r s
  obtain ⟨ρ,hStop,hCut,hTrace,hRead,hPos⟩ := exists_actualChartStops_of_observationPrefixes P ℱ
    hNull Z raw hRawA hRawC κ hStopκ hEq (0 : Pair) sensor T
  have hInit : ∀ᵐ ω ∂P, 0 < sensor (Z 0 ω) := by
    filter_upwards [hY0] with ω hy
    rw [C.observation_initial ω]
    exact (jointIntervalChartSensor_pos_iff r s (x,y ω)).mpr ⟨hX0,hy⟩
  have hRange : ∀ᵐ ω ∂P, ∀ j t, t ≤ ρ j ω →
      (∀ i, (Z t ω).1 i ∈ Icc r s) ∧ (∀ k, (Z t ω).2 k ∈ Icc r s) := by
    filter_upwards [hTrace,hInit] with ω he h0 j t ht
    exact (jointIntervalChartSensor_nonneg_iff r s (Z t ω)).mp (he h0.le j t ht)
  have hLive : ∀ᵐ ω ∂P, ∀ j, (ρ j ω : WithTop ℝ≥0) < τ ω := by
    filter_upwards [C.cutoff_lt_lifetime] with ω hl j
    exact (WithTop.coe_le_coe.mpr (hCut j ω).1).trans_lt (hl j)
  let upper (j : ℕ) (i : Fin (n+1)) := (C.upperEquation j i).restrictPrefix (ρ j)
    (Eventually.of_forall fun ω => (hCut j ω).1) (lo j i) (hi j i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  let lowerRef (j : ℕ) (i : Fin (n+1)) :=
    let S := (C.lowerEquation j T i).monotoneFiltrationLift (hBg := hYJ i) (hindg := hindYJ i) C.lower_to_joint
    S.restrictPrefix (ρ j) (Eventually.of_forall fun ω => le_min (hCut j ω).2 (hCut j ω).1)
      λL λU (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hLowerEq (j : ℕ) (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ t ≤ ρ j ω, (lowerRef j i).path t ω = (Z t ω).2 i := by
    filter_upwards [hEq] with ω he t ht
    exact congrFun (congrArg Prod.snd (he j t (ht.trans (hCut j ω).1))) i
  have hLowerRange (j : ℕ) (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ t ≤ ρ j ω, (lowerRef j i).path t ω ∈ Ioo l u := by
    filter_upwards [hLowerEq j i,hRange] with ω he hr t ht
    rw [he t ht]
    exact hI ((hr j t ht).2 i)
  have hLowerZero (j : ℕ) (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ t ≤ ρ j ω, (lowerRef j i).lowerPush ω t = 0 ∧ (lowerRef j i).upperPush ω t = 0 := by
    let S := lowerRef j i
    filter_upwards [hLowerRange j i,S.lower_contact,S.upper_contact,S.lower_zero,S.upper_zero]
      with ω hr hl hu hl0 hu0 t ht
    constructor
    · apply stieltjes_eq_zero_of_no_contact (S.lowerPush ω) hl0 ht
      filter_upwards [hl,ae_restrict_mem measurableSet_Iic] with v hv hvρ
      have hv' : S.path v ω = l := hv
      exact (hr v hvρ).1.ne hv'.symm
    · apply stieltjes_eq_zero_of_no_contact (S.upperPush ω) hu0 ht
      filter_upwards [hu,ae_restrict_mem measurableSet_Iic] with v hv hvρ
      have hv' : S.path v ω = u := hv
      exact (hr v hvρ).2.ne hv'
  let lower (j : ℕ) (i : Fin (n+1)) := (lowerRef j i).toUnreflected_of_zeroPush
    (d' := fun z => deriv a z-b z)
    ((hLowerRange j i).mono fun _ h t ht => hd (h t ht)) (hLowerZero j i)
  have hAdapt (j : ℕ) (i : Fin (n+1)) :
      StronglyAdapted ℱ (fun t ω => (upper j i).lowerPush ω t) ∧
        StronglyAdapted ℱ (fun t ω => (upper j i).upperPush ω t) :=
    (C.upper j).individual_regulators_adapted (C.lowerWall_adapted_joint j)
      (C.upperWall_adapted_joint j) i
  refine ⟨{
    clock := ρ
    clock_isStoppingTime := hStop
    clock_le := hCut
    clock_live := hLive
    stage_eventually_ge := ?_
    clock_eventually_pos := ?_
    clock_eq_min_of_readout := hRead
    lowerWall := lo
    upperWall := hi
    upperEquation := upper
    lowerEquation := lower
    lowerPush_adapted := fun j i => (hAdapt j i).1
    upperPush_adapted := fun j i => (hAdapt j i).2
    upper_eq := ?_
    lower_eq := ?_
    range := hRange
    lower_strict := ?_
    incidence := ?_
    lower_contact := ?_
    upper_contact := ?_
  }⟩
  · filter_upwards [C.cutoff_ae_monotone] with ω hmono t ht
    obtain ⟨j,hj⟩ := (C.lt_lifetime_iff ω t).mp ht
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hj.le.trans (hmono hk)
  · filter_upwards [hPos,hInit] with ω hp h0
    exact Eventually.of_forall fun j => hp h0 hT j (C.cutoff_pos j ω)
  · filter_upwards [hPatch] with ω hp j t ht i
    exact hp j t (ht.trans (hCut j ω).1) i
  · filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hLowerEq j)] with ω he j t ht i
    exact he j i t ht
  · filter_upwards [hLive,C.live_geometry hPatch] with ω hl hg j t ht
    exact (hg t ((WithTop.coe_le_coe.mpr ht).trans_lt (hl j))).2.2.2
  · filter_upwards [hLive,C.live_geometry hPatch] with ω hl hg j t ht
    exact InterlacingWallIndices.equal_weak_incidence (hg t ((WithTop.coe_le_coe.mpr ht).trans_lt (hl j))).1
  · filter_upwards [C.contacts_on_prefix hPatch,
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (upper j i).lower_contact]
      with ω hc hs j i
    filter_upwards [hs j i,ae_restrict_mem measurableSet_Iic] with t ht htρ
    exact ⟨i,InterlacingWallIndices.equal_lower i,by
      have hGap := (hc j t (htρ.trans (hCut j ω).1) i).1 ht
      simpa [twoRegularLowerContactGap,sub_eq_zero] using hGap⟩
  · filter_upwards [hRange,C.contacts_on_prefix hPatch,
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (upper j i).upper_contact]
      with ω hr hc hs j i
    filter_upwards [hs j i,ae_restrict_mem measurableSet_Iic] with t ht htρ
    have hGap := (hc j t (htρ.trans (hCut j ω).1) i).2 ht
    cases hW : (w).upper i with
    | none =>
      have he : u = (Z t ω).1 i := by simpa [twoRegularUpperContactGap,hW,sub_eq_zero] using hGap
      exact ((hI ((hr j t htρ).1 i)).2.ne he.symm).elim
    | some k =>
      exact ⟨k,rfl,(by simpa [twoRegularUpperContactGap,hW,sub_eq_zero] using hGap :
        (Z t ω).2 k = (Z t ω).1 i).symm⟩

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction
