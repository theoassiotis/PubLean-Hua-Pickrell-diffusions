module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomConstruction

/-! Closed joint prefixes and their exact contact geometry for the
random-start finite mixed equal-size system. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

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

local notation "Idx" => Fin (n+1) ⊕ Fin (n+1)
local notation "σ" => (fun z => Real.sqrt (2*a z))
local notation "κ" => C.cutoff
local notation "c₀" => C.capBase
local notation "lo" => wallPath C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "hi" => upperWall C.lower.raw y C.capBase u C.lower.raw_continuous
local notation "yl" => (fun _ : Ω => ContinuousMap.const ℝ≥0 l)
local notation "yu" => (fun _ : Ω => ContinuousMap.const ℝ≥0 u)

theorem lowerWall_adapted_joint (j : ℕ) (i : Fin (n+1)) :
    Adapted ℱ (fun t ω => lo j i ω t) := fun t =>
  (wallPath_adapted C.lower.raw y c₀ u 𝒢 C.lower.raw_adapted C.y_measurable
    C.lower.raw_continuous j i t).mono (C.lower_to_joint t) le_rfl

theorem upperWall_adapted_joint (j : ℕ) (i : Fin (n+1)) :
    Adapted ℱ (fun t ω => hi j i ω t) :=
  InterlacingWallIndices.wall_adapted ℱ _ _ _ i (C.lowerWall_adapted_joint j)

theorem walls_separated_on_stage (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) :
    lo j i ω t < hi j i ω t :=
  walls_separated C.lower.raw y c₀ u C.lower.raw_continuous C.capBase_mem.2 C.lower.raw_initial
    C.y_strict C.y_lt_capBase j ω t i

/-- The autonomous lower equation, with the original left push, through
each closed lower cutoff. Its use of the right boundary is only to continue
the fixed-wall path beyond the cutoff. -/
def lowerEquation (j : ℕ) (U : ℝ≥0) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (YB i) (hYB i) 𝒢 (hYBa i) (hindY i) σ d
      yl yu (fun ω => min U (κ j ω)) :=
  (C.lower j i).equation.restrictPrefix (fun ω => min U (κ j ω))
    (Eventually.of_forall fun ω => (min_le_right _ _).trans (C.cutoff_le_horizon j ω))
    yl yu (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- On the physical mixed interval the fixed-wall right push contributes
nothing through a closed joint cutoff. A strictly higher lower coordinate
also never receives a left push there. -/
theorem lower_inactive_pushes :
    ∀ᵐ ω ∂P, ∀ j i t, t ≤ κ j ω →
      (C.lower j i).equation.upperPush ω t = 0 ∧
      (i ≠ 0 → (C.lower j i).equation.lowerPush ω t = 0) := by
  have h (j : ℕ) (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ t, t ≤ κ j ω →
        (C.lower j i).equation.upperPush ω t = 0 ∧
        (i ≠ 0 → (C.lower j i).equation.lowerPush ω t = 0) := by
    let S := (C.lower j i).equation
    filter_upwards [S.continuous_upper,S.upper_zero,S.upper_contact,
      S.continuous_lower,S.lower_zero,S.lower_contact] with ω hUc hU0 hU hLc hL0 hL t ht
    have ht' := ht.trans (C.cutoff_le_horizon j ω)
    constructor
    · apply regulator_zero_through_of_no_contact (S.upperPush ω) hUc hU0 ht' hU
      intro s hs he
      change C.lower.raw j s ω i = u at he
      have hb := (C.rawLower_on_cutoff j ω (hs.le.trans ht)).2 i
      exact (ne_of_lt (hb.2.trans_lt (rightCap_lt C.capBase_mem.2 j))) he
    · intro hi₀
      apply regulator_zero_through_of_no_contact (S.lowerPush ω) hLc hL0 ht' hL
      intro s hs he
      change C.lower.raw j s ω i = l at he
      have hb := C.rawLower_on_cutoff j ω (hs.le.trans ht)
      have hp := hb.1 (Fin.pos_iff_ne_zero.mpr hi₀)
      exact (ne_of_gt ((hb.2 0).1.trans_lt hp)) he
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (h j)] with ω hω j i t ht
  exact hω j i t ht

/-- The compact primal prefix capped at a prescribed horizon. -/
def upperEquationCapped (j : ℕ) (U : ℝ≥0) (i : Fin (n+1)) :
    ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i) σ b
      (lo j i) (hi j i) (fun ω => min U (κ j ω)) :=
  (C.upperEquation j i).restrictPrefix (fun ω => min U (κ j ω))
    (Eventually.of_forall fun _ => min_le_right _ _) (lo j i) (hi j i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

def lowerBarrier (j : ℕ) : Idx → Ω → C(ℝ≥0,ℝ) := Sum.elim (lo j) (fun _ => yl)

def upperBarrier (j : ℕ) : Idx → Ω → C(ℝ≥0,ℝ) := Sum.elim (hi j) (fun _ => yu)

variable {hYJ : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindYJ : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}

/-- The combined literal equations on the filtration used for the
determinant Itô calculation. -/
def blockEquation (j : ℕ) (U : ℝ≥0) (i : Idx) :
    ReflectedPrefixEquation P (stageBrownian (XB := XB) (YB := YB) i)
      (stageBrownian_isBrownian (hXB := hXB) (hYB := hYB) i) ℱ
      (stageBrownian_adapted (hXBa := hXBa) (hYBa := hYJ) i)
      (stageBrownian_increment (hindX := hindX) (hindY := hindYJ) i)
      σ (Sum.elim (fun _ => b) (fun _ => d) i) (C.lowerBarrier j i) (C.upperBarrier j i)
      (fun ω => min U (κ j ω)) :=
  match i with
  | .inl i => C.upperEquationCapped j U i
  | .inr i => (C.lowerEquation j U i).monotoneFiltrationLift C.lower_to_joint

def rawBlock (j : ℕ) (t : ℝ≥0) (ω : Ω) : Idx → ℝ :=
  Sum.elim (C.rawUpper j t ω) (C.lower.raw j t ω)

theorem rawBlock_continuous (j : ℕ) (ω : Ω) : Continuous (C.rawBlock j · ω) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact (continuous_apply i).comp ((C.upper j).continuous ω)
  | inr i => exact (continuous_apply i).comp (C.lower.raw_continuous j ω)

theorem blockEquation_path (j : ℕ) (U : ℝ≥0) (i : Idx) :
    (C.blockEquation (hYJ := hYJ) (hindYJ := hindYJ) j U i).path = fun t ω => C.rawBlock j t ω i := by
  cases i <;> rfl

theorem upper_contact_geometry (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ κ j ω)
    (i : Fin (n+1))
    (h : C.rawUpper j t ω i = lo j i ω t ∨ C.rawUpper j t ω i = hi j i ω t) :
    C.rawUpper j t ω i = u ∨ ∃ k, C.rawUpper j t ω i = C.lower.raw j t ω k := by
  rcases h with h | h
  · exact Or.inr ⟨i,h.trans (congrFun (walls_eq_raw C.lower.raw y c₀ u j ω ht) i)⟩
  · by_cases he : i = Fin.last n
    · left
      rw [he] at h ⊢
      simpa only [upperWall_last,ContinuousMap.const_apply] using h
    · obtain ⟨k,hk⟩ := all_ranked_except_last i he
      have heq : hi j i ω t = lo j k ω t :=
        congrArg (fun f : Ω → C(ℝ≥0,ℝ) => f ω t)
          (upperWall_of_rank C.lower.raw y c₀ u C.lower.raw_continuous j hk)
      exact Or.inr ⟨k,h.trans (heq.trans (congrFun (walls_eq_raw C.lower.raw y c₀ u j ω ht) k))⟩

theorem lower_contact_geometry (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ κ j ω)
    (i : Fin (n+1))
    (h : C.lower.raw j t ω i = l ∨ C.lower.raw j t ω i = u) :
    C.lower.raw j t ω i = l :=
  h.resolve_right (ne_of_lt (((C.rawLower_on_cutoff j ω ht).2 i).2.trans_lt
    (rightCap_lt C.capBase_mem.2 j)))

theorem rawBlock_mem (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ κ j ω) (i : Idx) :
    C.rawBlock j t ω i ∈ Sum.elim (fun _ => Icc l u) (fun _ => Icc l (rightCap c₀ u j)) i := by
  cases i with
  | inl i => exact (C.upper j).domain i ω t
  | inr i => exact (C.rawLower_on_cutoff j ω ht).2 i

end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage.Construction
