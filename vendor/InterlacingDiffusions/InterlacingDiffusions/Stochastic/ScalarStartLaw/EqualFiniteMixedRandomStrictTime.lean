module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomGluing
public import InterlacingDiffusions.Stochastic.MovingWallContactAtomlessness

/-! Positive deterministic surviving observations belong to the physical
strict ranked chamber, also for random initial lower coordinates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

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

local notation "κ" => C.cutoff
local notation "τ" => C.lifetime
local notation "lo" => wallPath C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "hi" => upperWall C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "T" => scalarInteriorHorizon
local notation "J" => Icc l u
local notation "I" => Ioo l u
local notation "ranked" => InterlacingWallIndices.equal (n+1)

variable {hYJ : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindYJ : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}

include hYJ hindYJ in
theorem fixedTime_strict_moving
    (A : ScalarTwoRegularExtension a b l u)
    (hdC : ContinuousOn d J)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω →
      (∀ i, C.lower.raw j t ω i < C.rawUpper j t ω i) ∧
      (∀ i k, (ranked).upper i = some k →
        C.rawUpper j t ω i < C.lower.raw j t ω k) := by
  let X (i : Fin (n+1)) := C.upperEquation j i
  let Y (k : Fin (n+1)) := (C.lower j k).equation.monotoneFiltrationLift
    (hBg := hYJ k) (hindg := hindYJ k) C.lower_to_joint
  have hlu := C.capBase_mem.1.trans C.capBase_mem.2
  obtain ⟨hbC,hσ,hσpos,f,hf,hN⟩ := scalarTwoRegularUnitNoise_data A
  have hAtom (i k : Fin (n+1)) :=
    (X i).fixedTime_reflectedWallContact_null_of_C2 (Y k) (hInd i k) hlu (Subset.rfl : J ⊆ J)
      f hf hbC hdC hσ hσpos hN
      (Eventually.of_forall fun ω s _ => (C.upper j).domain i ω s) ht
  have hLo (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, t ≤ κ j ω → C.lower.raw j t ω i < C.rawUpper j t ω i := by
    have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ T j → lo j i ω s = (Y i).path s ω :=
      Eventually.of_forall fun ω s hs _ => congrFun
        (walls_eq_raw C.lower.raw y C.capBase u j ω hs) i
    have hNull := (hAtom i i).1 hWall
    have hAE : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ t ≤ T j ∧ lo j i ω t < hi j i ω t ∧
        (X i).path t ω = (Y i).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
    filter_upwards [hAE] with ω h hκ
    exact lt_of_le_of_ne ((C.rawUpper_interlaces j ω hκ).1 i) (fun he =>
      h ⟨hκ,hκ.trans (C.cutoff_le_horizon j ω),C.walls_separated_on_stage j ω t i,he.symm⟩)
  have hHi (i k : Fin (n+1)) :
      ∀ᵐ ω ∂P, t ≤ κ j ω → (ranked).upper i = some k →
        C.rawUpper j t ω i < C.lower.raw j t ω k := by
    by_cases hik : (ranked).upper i = some k
    · have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ T j → hi j i ω s = (Y k).path s ω := by
        apply Eventually.of_forall
        intro ω s hs _
        rw [upperWall_of_rank C.lower.raw y C.capBase u C.lower.raw_continuous j hik]
        exact congrFun (walls_eq_raw C.lower.raw y C.capBase u j ω hs) k
      have hNull := (hAtom i k).2 hWall
      have hAE : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ t ≤ T j ∧ lo j i ω t < hi j i ω t ∧
          (X i).path t ω = (Y k).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
      filter_upwards [hAE] with ω h hκ _
      exact lt_of_le_of_ne ((InterlacingWallIndices.equal_weak_incidence
        (C.rawUpper_interlaces j ω hκ)).2 i k hik) (fun he =>
          h ⟨hκ,hκ.trans (C.cutoff_le_horizon j ω),C.walls_separated_on_stage j ω t i,he⟩)
    · exact Eventually.of_forall fun _ _ h => (hik h).elim
  filter_upwards [ae_all_iff.mpr hLo,ae_all_iff.mpr fun i => ae_all_iff.mpr (hHi i)] with ω hL hU htj
  exact ⟨fun i => hL i htj,fun i k => hU i k htj⟩

theorem fixedTime_raw_mem_interior
    (A : ScalarTwoRegularExtension a b l u) (hdC : ContinuousOn d J)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω → ∀ i, C.rawBlock j t ω i ∈ I := by
  have hlu := C.capBase_mem.1.trans C.capBase_mem.2
  obtain ⟨hbC,hσ,hσpos,f,hf,hN⟩ := scalarTwoRegularUnitNoise_data A
  have hNoL (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ¬ (t ≤ T j ∧ C.lower.raw j t ω i = l) := by
    have h := (C.lower j i).equation.fixedTime_null_of_C2_unitNoise
      f hf hdC hσ hσpos hN hlu ht l
    exact ae_iff.mpr (by simpa only [not_not,LowerFamily.raw] using h)
  let i₀ := Fin.last n
  let X := C.upperEquation j i₀
  have hRange : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, X.path s ω ∈ J :=
    Eventually.of_forall fun ω s _ => (C.upper j).domain i₀ ω s
  have hUzero := (X.fixedTime_compactEndpoint_null_of_C2 f hf hbC hσ hσpos hN hRange ht).2
  have hNoU : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ hi j i₀ ω t = u ∧
      lo j i₀ ω t < hi j i₀ ω t ∧ X.path t ω = u) :=
    ae_iff.mpr (by simpa only [not_not] using hUzero)
  filter_upwards [ae_all_iff.mpr hNoL,hNoU] with ω hl hu htj i
  have hL (k : Fin (n+1)) : C.lower.raw j t ω k ∈ I := by
    have h := (C.rawLower_on_cutoff j ω htj).2 k
    exact ⟨lt_of_le_of_ne h.1 (fun he => hl k ⟨htj.trans (C.cutoff_le_horizon j ω),he.symm⟩),
      h.2.trans_lt (rightCap_lt C.capBase_mem.2 j)⟩
  cases i with
  | inr k => exact hL k
  | inl k =>
    change C.rawUpper j t ω k ∈ I
    have hInt := C.rawUpper_interlaces j ω htj
    refine ⟨(hL k).1.trans_le (hInt.1 k),?_⟩
    by_cases he : k = i₀
    · subst k
      have hWall : hi j i₀ ω t = u := by
        change hi j (Fin.last n) ω t = u
        rw [upperWall_last,ContinuousMap.const_apply]
      exact lt_of_le_of_ne ((C.upper j).domain i₀ ω t).2 (fun h =>
        hu ⟨htj,hWall,C.walls_separated_on_stage j ω t i₀,h⟩)
    · obtain ⟨k',hk'⟩ := all_ranked_except_last k he
      exact ((InterlacingWallIndices.equal_weak_incidence hInt).2 k k' hk').trans_lt (hL k').2

include hYJ hindYJ in
/-- The fixed-time state is strictly interlaced and belongs to the open
finite physical interval, even when a start lies on a moving contact. -/
theorem fixedTime_blockPath_rank_interior (hPatch : C.UpperPatch)
    (A : ScalarTwoRegularExtension a b l u) (hdC : ContinuousOn d J)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      C.blockPath t ω ∘ equalFlowRankEquiv (n+1) ∈ interiorStrictChamber I (2*(n+1)) := by
  filter_upwards [C.rawBlock_eq hPatch,ae_all_iff.mpr fun j => C.fixedTime_raw_mem_interior A hdC j ht,
    ae_all_iff.mpr fun j => C.fixedTime_strict_moving (hYJ := hYJ) (hindYJ := hindYJ) A hdC hInd j ht]
    with ω hp hI hS hτ
  obtain ⟨j,hj⟩ := (C.lt_lifetime_iff ω t).mp hτ
  rw [← hp j t hj.le]
  obtain ⟨hL,hU⟩ := hS j hj.le
  refine ⟨?_,fun i => hI j hj.le (equalFlowRankEquiv (n+1) i)⟩
  change StrictMono (Sum.elim (C.rawUpper j t ω) (C.lower.raw j t ω) ∘ equalFlowRankEquiv (n+1))
  apply InterlacingWallIndices.strictMono_equal_rank_of_incidence (C.rawUpper j t ω) (C.lower.raw j t ω)
  · intro i k h
    have he : i = k := Option.some.inj h
    subst k
    exact hL i
  · exact hU

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction
