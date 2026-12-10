module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedStageSequence
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedLifetimeLaw

/-! A same-Brownian realization of the lower mixed paths, identifying
the scalar cutoff suprema with the physical right absorbing hits. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ s) P}

namespace StageSequence

variable {a b d : ℝ → ℝ} {l u c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d l u c x y)

variable (E : ScalarTwoRegularExtension a d l u)

/-- For each lower Brownian driver we use the same finite coefficient
chart. Only its path through the first right hit represents the mixed
coordinate. The continuous continuation is useful to take a trace. -/
abbrev LowerPhysicalFamily :=
  ∀ i : Fin (n+1), ScalarCompactReflectedScaleFamily P (YB i) (hYB i) ℱ
    (hYBa i) (hindY i) E.diffusion E.drift univ (l-1) l (y i) u (u+1) ((l+u)/2)

theorem exists_lowerPhysicalFamily (hlu : l < u) (hy : ∀ i, y i ∈ Icc l u)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    Nonempty (LowerPhysicalFamily (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
      (hindY := hindY) (y := y) E) := by
  have h (i : Fin (n+1)) := exists_compact_reflectedScaleFamily_of_regular
    (hYB i) ℱ (hYBa i) (hindY i) hNull E.regular (A := l-1) (C := u+1)
      (c := (l+u)/2) (mem_univ _) (by linarith) hlu (by linarith) (subset_univ _) (hy i)
  exact ⟨fun i => (h i).some⟩

variable (G : LowerPhysicalFamily (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (y := y) E)

def lowerPhysicalPath (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  (G i).path t ω

local notation "Z" => lowerPhysicalPath E G
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)

theorem lowerPhysicalPath_regular (hlu : l < u) :
    ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) ∧ ∀ t i, Z t ω i ∈ Icc l u := by
  have h (i : Fin (n+1)) := (G i).path_regular E.regular (mem_univ _) (by linarith)
    hlu (by linarith) (subset_univ _)
  filter_upwards [ae_all_iff.mpr h] with ω h
  exact ⟨continuous_pi fun i => (h i).1,fun t i => (h i).2 t⟩

theorem lowerPhysical_scalarLifetime (hlu : l < u)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∀ᵐ ω ∂P, ∀ i, (C.lower i).lifetime ω =
      compactScalarOneWallLifetime true l u (G i).path ω ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω →
        (C.lower i).path t ω = (G i).path t ω) ∧
      ∀ t : ℝ≥0, (C.lower i).absorbedPath t ω = ((G i).mixedPath true t ω : EReal) :=
  ae_all_iff.mpr fun i =>
    (C.lower i).ae_lifetime_and_absorbedPath_eq_finiteMixed E (G i) rfl hlu hNull

theorem lowerPhysical_stage_agreement (hlu : l < u)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → (S j).lower.raw t ω = Z t ω := by
  have h (i : Fin (n+1)) (j : ℕ) := (C.lower i).compactClock_agrees_finiteMixedPath E (G i) rfl hlu
    hNull j
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i),C.lower_comparison] with ω he hC j t ht
  have hp : t ≤ LowerFamily.physicalClock C.lower j ω :=
    (ht.trans_eq (hC j).1).trans (LowerFamily.stageClock_le_physical C.lower _ j ω)
  rw [(hC j).2 t hp |>.1]
  funext i
  exact (he i j).2 t ((LowerFamily.le_physicalClock_iff C.lower j ω t).mp hp i)

private theorem compactRightMixed_lt_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hC : Continuous (fun s => X s ω)) {t : ℝ≥0} :
    (t : WithTop ℝ≥0) < compactScalarOneWallLifetime true l u X ω ↔ ∀ s ≤ t, X s ω < u := by
  constructor
  · intro ht s hs
    exact sub_pos.mp (halfLineLifetime_before false u X ω t s ht hs)
  · intro hp
    let T := t+1
    have hT : t < T := lt_add_of_pos_right t zero_lt_one
    by_contra! hc
    have hk : (compactScalarOneWallExit true l u X T ω : WithTop ℝ≥0) =
        compactScalarOneWallLifetime true l u X ω := by
      rw [compactScalarOneWallExit_eq_min_lifetime, min_eq_right (hc.trans (WithTop.coe_le_coe.mpr hT.le))]
    have hkt : compactScalarOneWallExit true l u X T ω ≤ t :=
      WithTop.coe_le_coe.mp (hk.trans_le hc)
    have htouch := boundedClosedExitTime_touch (halfLineSensor false u X) T ω
      (halfLineSensor_continuous false u X ω hC) (hkt.trans_lt hT)
    exact (not_le_of_gt (sub_pos.mpr (hp _ hkt))) htouch

/-- Strict joint survival is exactly survival of the physical lower
coordinates and absence of a lower collision up to observation. -/
theorem lt_jointLifetime_iff_physical_lower (hlu : l < u)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.jointLifetime ω ↔
      ω ∉ collisionEvent Z t ∧ ∀ s ≤ t, ∀ i, Z s ω i < u := by
  filter_upwards [C.lt_jointLifetime_iff_no_collision,C.lowerPhysical_scalarLifetime E G hlu hNull,
    lowerPhysicalPath_regular E G hlu] with ω hC hL hZ t
  have hI (i : Fin (n+1)) : (t : WithTop ℝ≥0) < (C.lower i).lifetime ω ↔
      ∀ s ≤ t, Z s ω i < u := by
    rw [(hL i).1]
    exact compactRightMixed_lt_iff ((continuous_apply i).comp hZ.1)
  have hY' : (∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω) ↔
      ∀ s ≤ t, ∀ i, Z s ω i < u :=
    ⟨fun hp s hs i => (hI i).mp (hp i) s hs,fun hp i => (hI i).mpr fun s hs => hp s hs i⟩
  have hPath (hp : ∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω) :
      ∀ s ≤ t, LowerFamily.path C.lower s ω = Z s ω :=
    fun s hs => funext fun i => (hL i).2.1 s ((WithTop.coe_le_coe.mpr hs).trans_lt (hp i))
  have hEvent (hp : ∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω) :
      (ω ∈ collisionEvent (LowerFamily.path C.lower) t ↔ ω ∈ collisionEvent Z t) := by
    constructor <;> rintro ⟨s,hs,he⟩
    · exact ⟨s,hs,hPath hp s hs ▸ he⟩
    · exact ⟨s,hs,(hPath hp s hs).symm ▸ he⟩
  rw [hC t]
  exact ⟨fun h => ⟨fun hc => h.1 ((hEvent h.2).mpr hc),hY'.mp h.2⟩,
    fun h => ⟨fun hc => h.1 ((hEvent (hY'.mpr h.2)).mp hc),hY'.mpr h.2⟩⟩

/-- At a finite joint killing time a lower collision or the actual right
absorbing endpoint is present. -/
theorem lowerPhysical_killing_face (hlu : l < u)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, C.jointLifetime ω = (L : WithTop ℝ≥0) →
      (¬ Function.Injective (Z L ω)) ∨ ∃ i, Z L ω i = u := by
  filter_upwards [C.lt_jointLifetime_iff_physical_lower E G hlu hNull,
    lowerPhysicalPath_regular E G hlu] with ω hLive hZ L hL
  have hDead : ¬ (ω ∉ collisionEvent Z L ∧ ∀ s ≤ L, ∀ i, Z s ω i < u) :=
    fun h => (lt_irrefl (L : WithTop ℝ≥0)) (((hLive L).mpr h).trans_eq hL)
  by_cases hCol : ω ∈ collisionEvent Z L
  · obtain ⟨s,hs,hCol⟩ := hCol
    have hsL : s = L := by
      by_contra! hn
      have hs' := (hLive s).mp ((WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hs hn)).trans_eq hL.symm)
      exact hs'.1 ⟨s,le_rfl,hCol⟩
    exact Or.inl (hsL ▸ hCol)
  · have hAbs : ¬ ∀ s ≤ L, ∀ i, Z s ω i < u := fun h => hDead ⟨hCol,h⟩
    push Not at hAbs
    obtain ⟨s,hs,i,hi⟩ := hAbs
    have hsL : s = L := by
      by_contra! hn
      have hs' := (hLive s).mp ((WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hs hn)).trans_eq hL.symm)
      exact (not_le_of_gt (hs'.2 s le_rfl i)) hi
    exact Or.inr ⟨i, hsL ▸ ((hZ.2 s i).2.antisymm hi)⟩

end StageSequence
end InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
