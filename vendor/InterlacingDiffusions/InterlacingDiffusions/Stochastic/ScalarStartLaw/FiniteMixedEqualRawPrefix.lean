module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomSuppliedOriginalPrefix
public import InterlacingDiffusions.Stochastic.TwoRegularInitialContactReflectedAttachment

/-! The actual finite mixed raw joint equations up to the original
lower killing exhaustion. Both upper pushes and the lower left
physical push remain available even when the first lower coordinate
lies below the upper chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

open TwoRegularJointRandomStage

/-- The original combined upper and autonomous lower equations. The
fixed lower-wall pushes are retained as individual Stieltjes functions. -/
structure FiniteMixedEqualRawPrefixData {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 m)
    (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b d : ℝ → ℝ) (l u : ℝ)
    (Z : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ))
    (pL pU : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (κ : ℕ → Ω → ℝ≥0) (τ : Ω → WithTop ℝ≥0) where
  clock_isStoppingTime : ∀ j, IsStoppingTime ℱ (fun ω => (κ j ω : WithTop ℝ≥0))
  clock_live : ∀ᵐ ω ∂P, ∀ j, (κ j ω : WithTop ℝ≥0) < τ ω
  stage_eventually_ge : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
    ∀ᶠ j in atTop, t ≤ κ j ω
  lowerWall : ℕ → (Fin (n+1) ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ)
  upperWall : ℕ → (Fin (n+1) ⊕ Fin (n+1)) → Ω → C(ℝ≥0,ℝ)
  equation : ∀ j (T : ℝ≥0) i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun z => Real.sqrt (2*a z)) (Sum.elim (fun _ => b) (fun _ => d) i)
    (lowerWall j i) (upperWall j i) (fun ω => min T (κ j ω))
  path_eq : ∀ᵐ ω ∂P, ∀ j T t, t ≤ min T (κ j ω) → ∀ i,
    (equation j T i).path t ω = Sum.elim (Z t ω).1 (Z t ω).2 i
  upper_push_eq : ∀ᵐ ω ∂P, ∀ j T t, t ≤ min T (κ j ω) → ∀ i,
    (equation j T (.inl i)).lowerPush ω t = pL t ω i ∧
    (equation j T (.inl i)).upperPush ω t = pU t ω i
  upper_lowerPush_adapted : ∀ j T i, StronglyAdapted ℱ (fun t ω => (equation j T (.inl i)).lowerPush ω t)
  upper_upperPush_adapted : ∀ j T i, StronglyAdapted ℱ (fun t ω => (equation j T (.inl i)).upperPush ω t)
  geometry : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
    equalInterlaces (Z t ω).1 (Z t ω).2 ∧
    (∀ i, (Z t ω).1 i ∈ Icc l u) ∧ (∀ i, (Z t ω).2 i ∈ Ico l u) ∧ StrictMono (Z t ω).2
  upper_lower_contact : ∀ᵐ ω ∂P, ∀ j T i,
    ∀ᵐ t ∂((equation j T (.inl i)).lowerPush ω).measure.restrict (Iic (min T (κ j ω))),
      (Z t ω).1 i = (Z t ω).2 i
  upper_upper_contact : ∀ᵐ ω ∂P, ∀ j T i,
    ∀ᵐ t ∂((equation j T (.inl i)).upperPush ω).measure.restrict (Iic (min T (κ j ω))),
      twoRegularUpperContactGap (InterlacingWallIndices.equal (n+1)) u i (Z t ω) = 0
  lower_left_contact : ∀ᵐ ω ∂P, ∀ j T i,
    ∀ᵐ t ∂((equation j T (.inr i)).lowerPush ω).measure.restrict (Iic (min T (κ j ω))),
      (Z t ω).2 i = l
  lower_inactive : ∀ᵐ ω ∂P, ∀ j T t, t ≤ min T (κ j ω) → ∀ i,
      (equation j T (.inr i)).upperPush ω t = 0 ∧
      (i ≠ 0 → (equation j T (.inr i)).lowerPush ω t = 0)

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

local notation "κ" => C.cutoff
local notation "τ" => C.lifetime
local notation "Z" => C.observation
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "B" => Sum.elim XB YB
local notation "hB" => stageBrownian_isBrownian (hXB := hXB) (hYB := hYB)
local notation "hBa" => stageBrownian_adapted (hXBa := hXBa) (hYBa := hYJ)
local notation "hind" => stageBrownian_increment (hindX := hindX) (hindY := hindYJ)
local notation "S" => C.blockEquation (hYJ := hYJ) (hindYJ := hindYJ)

include hYJ hindYJ in
/-- Read the original mixed block equations and exact contacts on all
actual compact stages, preserving the dual's left physical regulator. -/
theorem exists_rawPrefixData (hPatch : C.UpperPatch) :
    Nonempty (FiniteMixedEqualRawPrefixData P ℱ B hB hBa hind a b d l u Z
      C.upwardPush C.downwardPush κ τ) := by
  have hStage : ∀ᵐ ω ∂P, ∀ j, (κ j ω : WithTop ℝ≥0) < τ ω := C.cutoff_lt_lifetime
  have hEq : ∀ᵐ ω ∂P, ∀ j T t, t ≤ min T (κ j ω) → ∀ i,
      (S j T i).path t ω = Sum.elim (Z t ω).1 (Z t ω).2 i := by
    filter_upwards [C.rawBlock_eq hPatch] with ω he j T t ht i
    rw [C.blockEquation_path]
    exact congrFun (he j t (ht.trans (min_le_right _ _))) i
  refine ⟨{
    clock_isStoppingTime := fun j t => C.lower_to_joint t _ (C.cutoff_isStoppingTime_lower j t)
    clock_live := hStage
    stage_eventually_ge := ?_
    lowerWall := C.lowerBarrier
    upperWall := C.upperBarrier
    equation := S
    path_eq := hEq
    upper_push_eq := ?_
    upper_lowerPush_adapted := ?_
    upper_upperPush_adapted := ?_
    geometry := ?_
    upper_lower_contact := ?_
    upper_upper_contact := ?_
    lower_left_contact := ?_
    lower_inactive := ?_
  }⟩
  · filter_upwards [C.cutoff_ae_monotone] with ω hmono t ht
    obtain ⟨j,hj⟩ := (C.lt_lifetime_iff ω t).mp ht
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hj.le.trans (hmono hk)
  · filter_upwards [hPatch] with ω hp j T t ht i
    exact (hp j t (ht.trans (min_le_right _ _)) i).2
  · intro j T i
    exact ((C.upper j).individual_regulators_adapted (C.lowerWall_adapted_joint j) (C.upperWall_adapted_joint j) i).1
  · intro j T i
    exact ((C.upper j).individual_regulators_adapted (C.lowerWall_adapted_joint j) (C.upperWall_adapted_joint j) i).2
  · filter_upwards [hStage,C.live_geometry hPatch] with ω hk hg j t ht
    exact hg t ((WithTop.coe_le_coe.mpr ht).trans_lt (hk j))
  · filter_upwards [C.contacts_on_prefix hPatch,
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (C.upperEquation j i).lower_contact] with ω hc hs j T i
    have hSmall : Iic (min T (κ j ω)) ⊆ Iic (κ j ω) := Iic_subset_Iic.mpr (min_le_right _ _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSmall (hs j i),ae_restrict_mem measurableSet_Iic]
      with t ht ht'
    have he := (hc j t (ht'.trans (min_le_right _ _)) i).1 ht
    simpa [twoRegularLowerContactGap,sub_eq_zero] using he
  · filter_upwards [C.contacts_on_prefix hPatch,
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (C.upperEquation j i).upper_contact] with ω hc hs j T i
    have hSmall : Iic (min T (κ j ω)) ⊆ Iic (κ j ω) := Iic_subset_Iic.mpr (min_le_right _ _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSmall (hs j i),ae_restrict_mem measurableSet_Iic]
      with t ht ht'
    exact (hc j t (ht'.trans (min_le_right _ _)) i).2 ht
  · filter_upwards [C.lower_patch,
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ((C.lower j i).equation).lower_contact] with ω he hs j T i
    have hSmall : Iic (min T (κ j ω)) ⊆ Iic (scalarInteriorHorizon j) :=
      Iic_subset_Iic.mpr ((min_le_right _ _).trans (C.cutoff_le_horizon j ω))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSmall (hs j i),ae_restrict_mem measurableSet_Iic]
      with t ht ht'
    have he' := congrFun (he j t ((ht'.trans (min_le_right _ _)).trans (C.cutoff_le_horizon j ω))) i
    exact he'.trans ht
  · filter_upwards [C.lower_inactive_pushes] with ω h j T t ht i
    exact h j i t (ht.trans (min_le_right _ _))

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction
