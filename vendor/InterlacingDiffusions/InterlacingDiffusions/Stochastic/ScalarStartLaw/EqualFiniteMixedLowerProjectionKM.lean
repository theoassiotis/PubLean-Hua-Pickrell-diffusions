module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedLowerProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedScalarKM

/-! The lower projection of the actual mixed reflected system is its Karlin–McGregor transition. -/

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

local notation "Y" => LowerFamily.path C.lower
local notation "τ" => C.jointLifetime
local notation "Idx" => (Fin (n+1) ⊕ Fin (n+1))

/-- The lower readout on an earlier event and at strict survival of
the common literal collision/absorption lifetime. -/
def lowerKilledEventLaw (A : Set Ω) (t : ℝ≥0) : Measure (Fin (n+1) → ℝ) :=
  Measure.map (Y t) (P.restrict (A ∩ {ω | (t : WithTop ℝ≥0) < τ ω}))

/-- Comparison with arbitrary same-basis families of the same scalar
one-wall law. Auxiliary exhaustions may differ coordinate by coordinate. -/
theorem lowerKilledEventLaw_eq_sameBasis
    {W : ScalarOneWallExhaustion (Ioo l u) true l}
    (Rd : ScalarDiffusionRegularOn a d (Ioo l u)) (Dd : ScalarRegularEndpointLimits a d (Ioo l u) l)
    (L : ℝ≥0) (hd : LipschitzOnWith L d (Ioo l u))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ Ioo l u, ∀ q ∈ Ioo l u, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (V : ∀ i, ScalarStartLaw.OneWallLifetimeKernelFamily a d W (hYB i) ℱ (hYBa i) (hindY i))
    (hy : ∀ i, y i ∈ insert l (Ioo l u)) (t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet A) :
    C.lowerKilledEventLaw A t =
      Measure.map (ScalarStartLaw.oneWallUpperVectorPath V (fun i => ⟨y i,hy i⟩) t)
        (P.restrict (A ∩ ScalarStartLaw.oneWallUpperSurvival V (fun i => ⟨y i,hy i⟩) t)) := by
  let U i := (V i).actual ⟨y i,hy i⟩
  let Y' (s : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (U i).path s ω
  let E := {ω | (t : WithTop ℝ≥0) < τ ω}
  let E' := (collisionEvent Y' t)ᶜ ∩ {ω | ∀ i, (t : WithTop ℝ≥0) < (U i).lifetime ω}
  have hU := ae_all_iff.mpr fun i => (C.lower i).path_push_lifetime_unique_of_bcPlus Rd Dd L hd hρ hNoise (U i)
  have hLive := C.lt_jointLifetime_iff_no_collision
  have hCmp :
      ∀ᵐ ω ∂P, (∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω) ↔
        (∀ i, (t : WithTop ℝ≥0) < (U i).lifetime ω) := by
    filter_upwards [hU] with ω h
    exact ⟨fun hi i => (h i).1 ▸ hi i,fun hi i => (h i).1.symm ▸ hi i⟩
  have hY : ∀ᵐ ω ∂P, (∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω) →
      ∀ s ≤ t, Y s ω = Y' s ω := by
    filter_upwards [hU] with ω h hT s hs
    funext i
    exact ((h i).2 s ((WithTop.coe_le_coe.mpr hs).trans_lt (hT i))).1
  have hEvents : E' =ᵐ[P] E := by
    filter_upwards [hCmp,hY,hLive] with ω hcmp hy hLiveω
    have hNC (hSurv : ∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω) :
        ω ∈ collisionEvent Y' t ↔ ω ∈ collisionEvent Y t :=
      ⟨fun ⟨s,hs,h⟩ => ⟨s,hs,(hy hSurv s hs).symm ▸ h⟩,
        fun ⟨s,hs,h⟩ => ⟨s,hs,(hy hSurv s hs) ▸ h⟩⟩
    apply propext
    constructor
    · intro he
      have hS := hcmp.mpr he.2
      exact (hLiveω t).mpr ⟨fun h => he.1 ((hNC hS).mpr h),hS⟩
    · intro he
      obtain ⟨hnc,hs⟩ := (hLiveω t).mp he
      exact ⟨fun h => hnc ((hNC hs).mp h),hcmp.mp hs⟩
  have hE : MeasurableSet E := by
    rw [show E = {ω | C.jointLifetime ω ≤ (t : WithTop ℝ≥0)}ᶜ by ext ω; simp [E]]
    exact (ℱ.le t _ (C.jointLifetime_isStoppingTime t)).compl
  have hSame : Y t =ᵐ[P.restrict (A ∩ E)] Y' t :=
    (ae_restrict_iff' (hA.inter hE)).mpr (hY.mp (hLive.mono fun _ hl hY he =>
      hY ((hl t).mp he.2).2 t le_rfl))
  have hAEvents : A ∩ E' =ᵐ[P] A ∩ E := by
    filter_upwards [hEvents] with ω h
    exact propext (and_congr_right' (Iff.of_eq h))
  change Measure.map (Y t) (P.restrict (A ∩ E)) = Measure.map (Y' t) (P.restrict (A ∩ E'))
  rw [Measure.restrict_congr_set hAEvents]
  exact Measure.map_congr hSame

/-- The projected joint killed marginal is the same-basis autonomous one-wall law. -/
theorem map_killedLaw_lower_eq_oneWallCollisionKilledLaw
    {W : ScalarOneWallExhaustion (Ioo l u) true l}
    (Rd : ScalarDiffusionRegularOn a d (Ioo l u)) (Dd : ScalarRegularEndpointLimits a d (Ioo l u) l)
    (L : ℝ≥0) (hd : LipschitzOnWith L d (Ioo l u))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ Ioo l u, ∀ q ∈ Ioo l u, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (V : ∀ i, ScalarStartLaw.OneWallLifetimeKernelFamily a d W (hYB i) ℱ (hYBa i) (hindY i))
    (hy : ∀ i, y i ∈ insert l (Ioo l u)) (t : ℝ≥0) :
    Measure.map (fun z : Idx → ℝ => fun i => z (.inr i)) (C.killedLaw t) =
      ScalarStartLaw.oneWallUpperCollisionKilledLaw V (fun i => ⟨y i,hy i⟩) t := by
  have h := C.lowerKilledEventLaw_eq_sameBasis Rd Dd L hd hρ hNoise V hy t univ MeasurableSet.univ
  simp only [lowerKilledEventLaw,univ_inter] at h
  rw [C.map_killedLaw_lower t,ScalarStartLaw.lifetimeCollisionKilledLaw,
    ScalarStartLaw.oneWallUpperCollisionKilledLaw,ScalarStartLaw.lifetimeCollisionKilledLaw]
  have hSource : (collisionEvent Y t)ᶜ ∩ {ω | ∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω} =ᵐ[P]
      {ω | (t : WithTop ℝ≥0) < τ ω} :=
    (C.lt_jointLifetime_iff_no_collision).mono fun _ he => propext (he t).symm
  rw [Measure.restrict_congr_set hSource]
  exact h

/-- The actual lower joint projection has the canonical finite mixed
Karlin–McGregor density, also when the lowest start reflects at l. -/
theorem map_killedLaw_lower_eq_finiteMixedDensity
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {hB₀a : StronglyAdapted ℱ₀ B₀}
    {hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
    {W : ScalarOneWallExhaustion (Ioo l u) true l}
    (F : ScalarStartLaw.OneWallLifetimeKernelFamily a d W hB₀ ℱ₀ hB₀a hind₀)
    {E : ScalarTwoRegularExtension a d l u}
    (S : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E)
    (hlu : l < u)
    (Rd : ScalarDiffusionRegularOn a d (Ioo l u)) (Dd : ScalarRegularEndpointLimits a d (Ioo l u) l)
    (L : ℝ≥0) (hd : LipschitzOnWith L d (Ioo l u))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ Ioo l u, ∀ q ∈ Ioo l u, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => YB i t ω-YB i s ω) inferInstance) (ℱ s) P)
    (hy : ∀ i, y i ∈ insert l (Ioo l u)) (hyRank : StrictMono y)
    {t : ℝ≥0} (ht : 0 < t) :
    let μ := (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber (Ioo l u) (n+1))
    let p := F.actualFiniteMixedDensity S rfl hlu hNull₀ Rd Dd L hd hρ hNoise t
    (0 ≤ᵐ[μ] determinantKernel p y) ∧
      Measure.map (fun z : Idx → ℝ => fun i => z (.inr i)) (C.killedLaw t) =
        μ.withDensity (fun z => ENNReal.ofReal (determinantKernel p y z)) := by
  have hl : l ∈ closure (Ioo l u) := by rw [closure_Ioo hlu.ne]; exact ⟨le_rfl,hlu.le⟩
  let V (i : Fin (n+1)) :=
    (ScalarStartLaw.exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
      (hB := hYB i) (hBa := hYBa i) (hind := hindY i) hNull Rd Dd L hd hρ hNoise
      hl (fun _ hz => hz.1)).some
  have h := F.oneWallUpperCollisionKilledLaw_eq_finiteMixedDensity S rfl hlu hNull₀ Rd Dd L hd hρ hNoise
    hNull hPaths hVector V (⟨y,hyRank,hy⟩ : interiorStrictChamber (insert l (Ioo l u)) (n+1)) ht
  rw [C.map_killedLaw_lower_eq_oneWallCollisionKilledLaw Rd Dd L hd hρ hNoise V hy]
  exact h

end StageSequence
end InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
