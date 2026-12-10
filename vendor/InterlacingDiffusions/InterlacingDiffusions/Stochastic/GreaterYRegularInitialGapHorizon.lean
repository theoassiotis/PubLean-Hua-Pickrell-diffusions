module

public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapLivePrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks

/-! Original upper reflected equations on any absolutely continuous
surviving horizon, with both patched moving regulators unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage.StageConstruction
open GreaterYRegularInitialGapStage
open TwoRegularJointRandomStage (twoRegularLowerContactGap twoRegularUpperContactGap)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  {G : EqualFiniteMixedRandomStage.LowerFamily P YB hYB ℱ hYBa hindY a d l u y}
  {J : EqualRegularLeftStage.RandomStageGaps ℱ y} {ξ : Fin n → Ω → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}


variable (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G J ξ)

include C

local notation "κ" => (fun j => clock G J j)
local notation "X" => GreaterYRegularInitialGapStage.path G J ξ C.prefixes
local notation "LP" => GreaterYRegularInitialGapStage.lowerPush G J ξ C.prefixes
local notation "UP" => GreaterYRegularInitialGapStage.upperPush G J ξ C.prefixes
local notation "lo" => (fun j (i : Fin n) => stoppedWall G J j i.castSucc)
local notation "hi" => (fun j (i : Fin n) => stoppedWall G J j i.succ)
local notation "w" => InterlacingWallIndices.greaterY n

/-- The two actual physical rows in pair coordinates. -/
def observation (t : ℝ≥0) (ω : Ω) : (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  (X t ω,G.path t ω)

theorem observation_adapted : StronglyAdapted ℱ C.observation :=
  fun t => (GreaterYRegularInitialGapStage.path_adapted G J ξ C.prefixes t).prodMk (G.path_adapted t)

theorem observation_initial (ω : Ω) : C.observation 0 ω = ((fun i => ξ i ω),y ω) :=
  Prod.ext (GreaterYRegularInitialGapStage.path_initial G J ξ C.prefixes ω) (G.path_initial ω)

/-- Each actual compact moving contact is a zero of the literal observed
adjacent-rank gap, simultaneously on all physical prefixes. -/
theorem contacts_on_prefix :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      (rawX G J ξ C.prefixes j t ω i = lo j i ω t →
        twoRegularLowerContactGap w l i (C.observation t ω) = 0) ∧
      (rawX G J ξ C.prefixes j t ω i = hi j i ω t →
        twoRegularUpperContactGap w u i (C.observation t ω) = 0) := by
  filter_upwards [C.patch,C.lower_patch] with ω hp hl j t ht i
  have hw (k : Fin (n+1)) : stoppedWall G J j k ω t = G.path t ω k := by
    rw [stoppedWall_eq_path G J ω hl j k t,min_eq_left ht]
  have hx := (hp j t ht i).1
  constructor
  · intro h
    change X t ω i - (((InterlacingWallIndices.greaterY n).lower i).map (G.path t ω)).getD l = 0
    rw [InterlacingWallIndices.greaterY_lower,Option.map_some,Option.getD_some,sub_eq_zero]
    exact hx.symm.trans (h.trans (hw i.castSucc))
  · intro h
    change (((InterlacingWallIndices.greaterY n).upper i).map (G.path t ω)).getD u - X t ω i = 0
    rw [InterlacingWallIndices.greaterY_upper,Option.map_some,Option.getD_some,sub_eq_zero]
    exact (hx.symm.trans (h.trans (hw i.succ))).symm

/-- Any absolutely continuous horizon tilt preserving the upper Brownian
contract retains the original upper equation and both individual pushes. -/
def reflectedContactHorizon (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hBQ : ∀ i : Fin n, IsBrownianReal (XB i) Q)
    (hindQ : ∀ (i : Fin n) s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (T : ℝ≥0)
    (hSurvive : ∀ᵐ ω ∂Q,
      (T : WithTop ℝ≥0) < ScalarStartLaw.reflectedFirstCollisionTime G.path ω) :
    ReflectedContactHorizon Q hBQ ℱ hXBa hindQ a b
      (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u) C.observation T :=
  ReflectedContactHorizon.of_aligned_prefixes LP UP
    C.individual_pushes_adapted.1 C.individual_pushes_adapted.2 κ lo hi
    (fun j i => (C.upperPrefix j i).changeMeasure (hBQ i) (hindQ i) hac)
    (by
      filter_upwards [C.lifetime_ae_eq_collisionTime.filter_mono hac.ae_le,hSurvive] with ω hl ht
      exact Exists.imp (fun _ h => le_of_lt h) ((lt_lifetime_iff G J ω T).mp (hl ▸ ht)))
    (by
      intro i
      filter_upwards [C.patch.filter_mono hac.ae_le] with ω hp j t ht
      exact hp j t ht i)
    (by
      intro i
      filter_upwards [C.contacts_on_prefix.filter_mono hac.ae_le] with ω hc j t ht
      exact hc j t ht i)

end InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage.StageConstruction
