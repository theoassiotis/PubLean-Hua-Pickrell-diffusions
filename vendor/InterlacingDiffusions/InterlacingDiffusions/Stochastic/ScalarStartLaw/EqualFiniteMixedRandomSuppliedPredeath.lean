module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomSuppliedLowerClock

/-! Local original equations for a supplied finite mixed equal-size
pair. Its finite lower death is specified from the live side. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

/-- Genuine initial states, local regulator equations and literal lower
death for a supplied original finite mixed equal-size SDER. -/
structure SuppliedFiniteMixedPredeathSystem {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (XB YB : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (hXB : ∀ i, IsBrownianReal (XB i) P) (hYB : ∀ i, IsBrownianReal (YB i) P)
    (hXBa : ∀ i, StronglyAdapted ℱ (XB i)) (hYBa : ∀ i, StronglyAdapted ℱ (YB i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P)
    (hindY : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P)
    (a b d : ℝ → ℝ) (l u : ℝ) (x : Fin (n+1) → ℝ) (y : Ω → Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  lower_initial : lower 0 =ᵐ[P] y
  upper_adapted : StronglyAdapted ℱ upper
  lower_adapted : StronglyAdapted ℱ lower
  upper_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ∀ i, upper t ω i ∈ Icc l u
  lower_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    StrictMono (lower t ω) ∧ (∀ i, lower t ω i ∈ Ico l u) ∧ ContinuousAt (lower · ω) t
  interlaces : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    equalInterlaces (upper t ω) (lower t ω)
  lower_death : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, lifetime ω = (r : WithTop ℝ≥0) →
    0 < r ∧ Construction.IsFiniteMixedLowerDeathTrace u (lower · ω) r
  lower_prefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    ∃ V : ∀ i, OneWallPrefixEquation P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
      (fun s => Real.sqrt (2*a s)) d true (fun _ => ContinuousMap.const _ l) r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (V i).path t ω = lower t ω i
  upper_prefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    Nonempty (SuppliedTwoRegularRankedReflectedPrefix P XB hXB ℱ hXBa hindX
      (fun s => Real.sqrt (2*a s)) b (InterlacingWallIndices.equal (n+1)) l u upper lower r)

namespace SuppliedFiniteMixedPredeathSystem

variable {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
  {XB YB : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hXB : ∀ i, IsBrownianReal (XB i) P} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (S : SuppliedFiniteMixedPredeathSystem P ℱ XB YB hXB hYB hXBa hYBa hindX hindY a b d l u x y)

def observation (t : ℝ≥0) (ω : Ω) : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) :=
  (S.upper t ω,S.lower t ω)

def blockPath (t : ℝ≥0) (ω : Ω) : (Fin (n+1) ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (S.upper t ω) (S.lower t ω)

def killedEventLaw (U₀ : Set Ω) (t : ℝ≥0) : Measure ((Fin (n+1) ⊕ Fin (n+1)) → ℝ) :=
  (P.restrict (U₀ ∩ {ω | (t : WithTop ℝ≥0) < S.lifetime ω})).map (S.blockPath t)

variable {𝒢 : Filtration ℝ≥0 mΩ} {hLBa : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindL : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  (C : Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ) (YB := YB) (hYB := hYB)
    (hYBa := hLBa) (hindY := hindL) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    a b d l u x y)

theorem killedEventLaw_eq_constructed_of_agreement
    (hLife : S.lifetime =ᵐ[P] C.lifetime)
    (hPair : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      C.observation t ω = S.observation t ω)
    (U₀ : Set Ω) (hU₀ : MeasurableSet U₀) (t : ℝ≥0) :
    S.killedEventLaw U₀ t = (P.restrict (U₀ ∩ {ω | (t : WithTop ℝ≥0) < C.lifetime ω})).map
      (C.blockPath t) := by
  let E := U₀ ∩ {ω | (t : WithTop ℝ≥0) < C.lifetime ω}
  have hE : MeasurableSet E :=
    hU₀.inter (ℱ.le t _ (C.lifetime_isStoppingTime.measurableSet_gt t))
  have hSet : U₀ ∩ {ω | (t : WithTop ℝ≥0) < S.lifetime ω} =ᵐ[P] E := by
    filter_upwards [hLife] with ω he
    simp only [E,mem_inter_iff,mem_ofPred_eq,he]
  unfold killedEventLaw
  rw [Measure.restrict_congr_set hSet]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae hLife,ae_restrict_of_ae hPair,ae_restrict_mem hE]
    with ω hl hp h
  have ht : (t : WithTop ℝ≥0) < S.lifetime ω := h.2.trans_eq hl.symm
  exact congrArg (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) => Sum.elim p.1 p.2) (hp t ht).symm

end SuppliedFiniteMixedPredeathSystem
end InterlacingDiffusions.Stochastic.TwoRegularJointStage
