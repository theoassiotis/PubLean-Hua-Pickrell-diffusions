module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftSourceStage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDriftCongruence

/-! The lower projection of the actual joint killed law is the one-wall
Karlin–McGregor law of the autonomous reflecting dual row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage.StageSequence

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
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)

set_option quotPrecheck false
local notation "τ" => C.jointLifetime
local notation "Y" => LowerFamily.path C.lower
local notation "J" => (Fin (n+1) ⊕ Fin (n+1))

/-- The lower readout on an earlier event and at strict survival of
the common literal collision/absorption lifetime. -/
def lowerKilledEventLaw (A : Set Ω) (t : ℝ≥0) : Measure (Fin (n+1) → ℝ) :=
  Measure.map (Y t) (P.restrict (A ∩ {ω | (t : WithTop ℝ≥0) < τ ω}))

/-- Projecting the actual joint killed law onto Y retains exactly its
collision and individual absorbing right events. -/
theorem Glued.map_killedLaw_lower (G : Glued C) (t : ℝ≥0) :
    Measure.map (fun z : J → ℝ => fun i => z (.inr i)) (C.killedLaw t) =
      ScalarStartLaw.lifetimeCollisionKilledLaw P Y (fun i => (C.lower i).lifetime) t := by
  rw [G.killedLaw_eq_source_event (C := C) t,Measure.map_map
    (Measurable.of_eval fun i => measurable_pi_apply (.inr i))
    ((C.blockPath_adapted t).mono (ℱ.le t)).measurable]
  rfl

namespace Glued

variable (G : Glued C)

include G in
/-- Comparison with arbitrary same-basis families of the same scalar
one-wall law. Auxiliary exhaustions may differ coordinate by coordinate. -/
theorem lowerKilledEventLaw_eq_sameBasis
    {W : ScalarOneWallExhaustion I true wall}
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (L : ℝ≥0) (hd : LipschitzOnWith L d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (V : ∀ i, ScalarStartLaw.OneWallLifetimeKernelFamily a d W (hYB i) ℱ (hYBa i) (hindY i))
    (hy : ∀ i, y i ∈ insert wall I) (t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet A) :
    C.lowerKilledEventLaw A t =
      Measure.map (ScalarStartLaw.oneWallUpperVectorPath V (fun i => ⟨y i,hy i⟩) t)
        (P.restrict (A ∩ ScalarStartLaw.oneWallUpperSurvival V (fun i => ⟨y i,hy i⟩) t)) := by
  let U i := (V i).actual ⟨y i,hy i⟩
  let Y' (s : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (U i).path s ω
  let E := {ω | (t : WithTop ℝ≥0) < τ ω}
  let E' := (collisionEvent Y' t)ᶜ ∩ {ω | ∀ i, (t : WithTop ℝ≥0) < (U i).lifetime ω}
  have hU := ae_all_iff.mpr fun i => (C.lower i).path_push_lifetime_unique_of_bcPlus Rd Dd L hd hρ hNoise (U i)
  have hLive := C.lt_jointLifetime_iff_no_collision G.lifetime_eq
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

include G in
/-- The projected joint killed marginal is the same-basis autonomous one-wall law. -/
theorem map_killedLaw_lower_eq_oneWallCollisionKilledLaw
    {W : ScalarOneWallExhaustion I true wall}
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (L : ℝ≥0) (hd : LipschitzOnWith L d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (V : ∀ i, ScalarStartLaw.OneWallLifetimeKernelFamily a d W (hYB i) ℱ (hYBa i) (hindY i))
    (hy : ∀ i, y i ∈ insert wall I) (t : ℝ≥0) :
    Measure.map (fun z : J → ℝ => fun i => z (.inr i)) (C.killedLaw t) =
      ScalarStartLaw.oneWallUpperCollisionKilledLaw V (fun i => ⟨y i,hy i⟩) t := by
  have h := G.lowerKilledEventLaw_eq_sameBasis (C := C) Rd Dd L hd hρ hNoise V hy t univ MeasurableSet.univ
  simp only [lowerKilledEventLaw,univ_inter] at h
  rw [G.map_killedLaw_lower (C := C) t,ScalarStartLaw.lifetimeCollisionKilledLaw,
    ScalarStartLaw.oneWallUpperCollisionKilledLaw,ScalarStartLaw.lifetimeCollisionKilledLaw]
  have hSource : (collisionEvent Y t)ᶜ ∩ {ω | ∀ i, (t : WithTop ℝ≥0) < (C.lower i).lifetime ω} =ᵐ[P]
      {ω | (t : WithTop ℝ≥0) < τ ω} :=
    (C.lt_jointLifetime_iff_no_collision G.lifetime_eq).mono fun _ he => propext (he t).symm
  rw [Measure.restrict_congr_set hSource]
  exact h

include G in
/-- The source primal right side is inaccessible, so the canonical dual
upper N integral is infinite. The reflecting dual lower projection is
the checked determinant Karlin–McGregor transition. -/
theorem map_killedLaw_lower_eq_actualOneWallKernel
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {hB₀a : StronglyAdapted ℱ₀ B₀}
    {hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
    {E : ScalarInteriorExhaustion I c} {W : ScalarOneWallExhaustion I true wall}
    (F : ScalarStartLaw.OneWallLifetimeKernelFamily a d W hB₀ ℱ₀ hB₀a hind₀)
    (A : ScalarStartLaw.LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB₀ ℱ₀ hB₀a hind₀)
    (R : ScalarDiffusionRegularOn a b I)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hde : EqOn d (fun z => deriv a z-b z) I)
    (L : ℝ≥0) (hd : LipschitzOnWith L d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => YB i t ω-YB i s ω) inferInstance) (ℱ s) P)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (q₀ u v : I) (huv : u.val < v.val)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (hy : ∀ i, y i ∈ insert wall I) (hyRank : StrictMono y)
    {t : ℝ≥0} (ht : 0 < t) :
    Measure.map (fun z : J → ℝ => fun i => z (.inr i)) (C.killedLaw t) =
      Measure.map Subtype.val
        (F.actualOneWallUpperKernel A Rd Dd hNull₀ hc
          (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) L hd hρ hNoise u v t
          (⟨y,hyRank,hy⟩ : interiorStrictChamber (insert wall I) (n+1))) := by
  let V (i : Fin (n+1)) :=
    (ScalarStartLaw.exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
      (hB := hYB i) (hBa := hYBa i) (hind := hindY i) hNull Rd Dd L hd hρ hNoise
      C.charts.endpoint C.charts.side).some
  have hN : scalarFellerUpperN a d I c (1 / (a c*k)) q₀ = ⊤ := by
    rw [(Rd.fellerTests_eq_of_eqOn_drift hde hc q₀.property).2.2.2,
      R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property,hSigma]
  have hK := F.map_actualOneWallUpperKernel_eq_collisionKilledLaw A Rd Dd hNull₀ hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) L hd hρ hNoise
    u v q₀ huv (Or.inr hN) hNull hPaths hVector V ht
    (⟨y,hyRank,hy⟩ : interiorStrictChamber (insert wall I) (n+1))
  exact (G.map_killedLaw_lower_eq_oneWallCollisionKilledLaw (C := C)
    Rd Dd L hd hρ hNoise V hy t).trans hK.symm

include G in
open Classical in
/-- Conditional lower Karlin–McGregor law for the actual reflected
dual row on every event in the original joint filtration. -/
theorem lowerKilledEventLaw_eq_bind
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {hB₀a : StronglyAdapted ℱ₀ B₀}
    {hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
    {E : ScalarInteriorExhaustion I c} {W : ScalarOneWallExhaustion I true wall}
    (F : ScalarStartLaw.OneWallLifetimeKernelFamily a d W hB₀ ℱ₀ hB₀a hind₀)
    (A : ScalarStartLaw.LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB₀ ℱ₀ hB₀a hind₀)
    (R : ScalarDiffusionRegularOn a b I)
    (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
    (hde : EqOn d (fun z => deriv a z-b z) I)
    (L : ℝ≥0) (hd : LipschitzOnWith L d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => YB i t ω-YB i s ω) inferInstance) (ℱ s) P)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (q₀ u v : I) (huv : u.val < v.val)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (hy : ∀ i, y i ∈ insert wall I) (hyRank : StrictMono y)
    (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (A₀ : Set Ω) (hA : MeasurableSet[ℱ s] A₀) :
    let K := F.actualOneWallUpperAmbientKernel (m := n+1) A Rd Dd hNull₀ hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) L hd hρ hNoise u v t
    C.lowerKilledEventLaw A₀ (s+t) =
      (C.lowerKilledEventLaw A₀ s).bind
        ((interiorStrictChamber (insert wall I) (n+1)).piecewise K (fun _ => 0)) := by
  classical
  intro K
  let V (i : Fin (n+1)) :=
    (ScalarStartLaw.exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
      (hB := hYB i) (hBa := hYBa i) (hind := hindY i) hNull Rd Dd L hd hρ hNoise
      C.charts.endpoint C.charts.side).some
  have hN : scalarFellerUpperN a d I c (1 / (a c*k)) q₀ = ⊤ := by
    rw [(Rd.fellerTests_eq_of_eqOn_drift hde hc q₀.property).2.2.2,
      R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property,hSigma]
  have hA' := ℱ.le s A₀ hA
  rw [G.lowerKilledEventLaw_eq_sameBasis (C := C) Rd Dd L hd hρ hNoise V hy (s+t) A₀ hA',
    G.lowerKilledEventLaw_eq_sameBasis (C := C) Rd Dd L hd hρ hNoise V hy s A₀ hA']
  exact ScalarStartLaw.OneWallLifetimeKernelFamily.oneWallUpperCollisionKilledLaw_eq_bind V Rd Dd L hd hρ hNoise
    F A hNull₀ hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) q₀ u v huv (Or.inr hN)
    hNull hPaths hVector (⟨y,hyRank,hy⟩ : interiorStrictChamber (insert wall I) (n+1)) s ht A₀ hA

end Glued
end InterlacingDiffusions.Stochastic.EqualRegularLeftStage.StageSequence
