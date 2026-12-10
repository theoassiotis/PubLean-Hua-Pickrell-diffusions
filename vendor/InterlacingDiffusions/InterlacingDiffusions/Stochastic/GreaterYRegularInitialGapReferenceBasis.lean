module

public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapTerminalLimit
public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapHorizon
public import InterlacingDiffusions.Stochastic.RandomInitialFixedTimeDoobHorizons

/-! Actual selected compact stages give a random reference with
interior deterministic-time observations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 550000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage
open ScalarStartLaw
open TwoRegularJointRandomStage (twoRegularLowerContactGap twoRegularUpperContactGap)
open ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  {G : EqualFiniteMixedRandomStage.LowerFamily P YB hYB ℱ hYBa hindY a d l u y}
  {J : EqualRegularLeftStage.RandomStageGaps ℱ y}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}


variable {x : Fin n → ℝ}
variable (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G J (fun i _ => x i))

local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "Phys" => twoRegularGreaterYBlockLiveSet l u n
local notation "Z" => C.pairObservation
local notation "τ" => reflectedFirstCollisionTime G.path
local notation "w" => InterlacingWallIndices.greaterY n
local notation "LP" => lowerPush G J (fun i _ => x i) C.prefixes
local notation "UP" => upperPush G J (fun i _ => x i) C.prefixes

/-- Package the checked killed law and the original reflected equations
on the joint and autonomous lower filtrations. -/
theorem exists_fixedTimeKernelBasis_of_selected_stages
    (ℱY : Filtration ℝ≥0 mΩ) (hLe : ℱY ≤ ℱ)
    (hY : StronglyAdapted ℱY G.path)
    (hTL : IsStoppingTime ℱY τ)
    (hy : ∀ ω, StrictMono (y ω))
    (K : ℝ≥0 → Kernel Pair Pair)
    (hFixed : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ Pair)
    (hStrict : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      (Z t ω).1 ∈ interiorStrictChamber (Ioo l u) n)
    (hKilled : ∀ z₀ : Pair, ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s))) :
    ∃ C₀ : ReflectedFixedTimeKernelBasis P ℱ ℱY XB a b
      (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u) x y K,
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C₀.lifetime ω → C₀.observation t ω ∈ Phys) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < C₀.lifetime ω →
        (C₀.observation t ω).1 ∈ interiorStrictChamber (Ioo l u) n := by
  have hRegCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousOn (LP · ω) (Iic t) ∧ ContinuousOn (UP · ω) (Iic t) :=
    C.path_push_continuousAt_before_collision.mono (fun _ hr t ht =>
      ⟨fun r hs => (hr r ((WithTop.coe_le_coe.mpr (show r ≤ t from hs)).trans_lt ht)).2.1.continuousWithinAt,
        fun r hs => (hr r ((WithTop.coe_le_coe.mpr (show r ≤ t from hs)).trans_lt ht)).2.2.continuousWithinAt⟩)
  let C₀ : ReflectedFixedTimeKernelBasis P ℱ ℱY XB a b
      (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u) x y K :=
    { observation := Z
      lowerPush := LP
      upperPush := UP
      lifetime := τ
      lowerLifetime := τ
      initial := C.pairObservation_initial
      adapted := C.pairObservation_adapted
      lower_adapted := hY
      lowerPush_adapted := C.individual_pushes_adapted.1
      upperPush_adapted := C.individual_pushes_adapted.2
      lifetime_isStoppingTime := fun t => hLe t _ (hTL t)
      lowerLifetime_isStoppingTime := hTL
      lifetime_eq_lower := EventuallyEq.rfl
      lifetime_pos := collision_pos C hy
      continuous_live := C.pairObservation_continuousAt_before_collision
      regulator_continuous_live := hRegCont
      fixedTime_live := hFixed
      killed := hKilled
      reflected := by
        intro μt _ hBQ _ hindQ hAC T hSurv
        exact ⟨C.reflectedContactHorizon μt hBQ hindQ hAC T hSurv,rfl,rfl⟩ }
  refine ⟨C₀,?_,hStrict⟩
  filter_upwards [live_state_mem_twoRegular C hy] with ω h t ht
  have hw := h t ht
  exact ⟨hw.1,hw.2.1,(fun i => hw.2.2 (.inl i)),fun i => hw.2.2 (.inr i)⟩

end InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapStage
