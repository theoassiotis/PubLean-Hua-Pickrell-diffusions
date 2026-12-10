module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomSuppliedLowerLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomSuppliedUpper

/-! Same-basis comparison before the original lower collision or right
absorption for the equal-size system with absorbing primal left endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ ℱY : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {hYL : ∀ i, StronglyAdapted ℱY (YB i)}
  {hindL : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱY s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ} {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}

/-- Original local equations on bounded stopping prefixes strictly before
lower collision or right absorption. A higher lower coordinate's wall push
vanishes while the lower row is strict. -/
structure SuppliedAbsorbingLeftEqualPredeathSystem
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (XB YB : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (hXB : ∀ i, IsBrownianReal (XB i) P) (hYB : ∀ i, IsBrownianReal (YB i) P)
    (hXBa : ∀ i, StronglyAdapted ℱ (XB i)) (hYBa : ∀ i, StronglyAdapted ℱ (YB i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P)
    (hindY : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P)
    (a b d : ℝ → ℝ) (I : Set ℝ) (wall : ℝ)
    (x : Fin (n+1) → ℝ) (y : Ω → Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  lower_initial : lower 0 =ᵐ[P] y
  lower_adapted : StronglyAdapted ℱ lower
  lower_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i, lower t ω i ∈ insert wall I) ∧ StrictMono (lower t ω) ∧ ContinuousAt (lower · ω) t
  ranked_incidence : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    equalInterlaces (upper t ω) (lower t ω)
  lower_death : ∀ᵐ ω ∂P, ∀ e : ℝ≥0, lifetime ω = (e : WithTop ℝ≥0) →
    0 < e ∧ RandomStageSequence.IsAbsorbingLeftLowerDeathTrace (I := I) lower e ω
  lower_prefix : ∀ (T : ℝ≥0) (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    ∃ U : ∀ i, OneWallPrefixEquation P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
      (fun z => Real.sqrt (2*a z)) d true (fun _ => ContinuousMap.const _ wall) r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = lower t ω i
  upper_prefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    Nonempty (SuppliedOneWallRankedReflectedPrefix P XB hXB ℱ hXBa hindX
      (fun z => Real.sqrt (2*a z)) b (InterlacingWallIndices.equal (n+1)) true wall upper lower r)

namespace SuppliedAbsorbingLeftEqualPredeathSystem

variable (A : SuppliedAbsorbingLeftEqualPredeathSystem P ℱ XB YB hXB hYB hXBa hYBa hindX hindY a b d I wall x y)
  (C : RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ) (hYBa := hYBa)
    (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)

def observation (t : ℝ≥0) (ω : Ω) : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) :=
  (A.upper t ω,A.lower t ω)

def blockPath (t : ℝ≥0) (ω : Ω) : (Fin (n+1) ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (A.upper t ω) (A.lower t ω)

/-- The original supplied stopped equations determine both rows and the
physical killing time on the same Brownian basis. -/
theorem eq_reference_before_lifetime (G : C.Glued)
    (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
    (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
    (Lx Ly : ℝ≥0) (hb : LipschitzOnWith Lx b I) (hd : LipschitzOnWith Ly d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    (A.lifetime =ᵐ[P] C.jointLifetime) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.jointLifetime ω →
        A.observation t ω = C.observation t ω) := by
  let Y := RandomLowerFamily.path C.lower
  let κ := fun j => (C.stages j).cutoff
  have hLower := C.supplied_predeathLower_lifetime_eq A.lower A.lifetime R' D' Ly hd hρ hNoise
    A.lifetime_isStoppingTime A.lower_adapted A.lower_initial A.lower_live A.lower_death hNull A.lower_prefix
  have hLife : A.lifetime =ᵐ[P] C.jointLifetime := by
    filter_upwards [hLower,G.lifetime_eq] with ω h hl
    exact h.1.trans hl.symm
  have hLowerPath : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.jointLifetime ω → A.lower t ω = Y t ω := by
    filter_upwards [hLower,hLife] with ω h hl t ht
    exact h.2 t (hl.symm ▸ ht)
  have hInc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.jointLifetime ω →
      equalInterlaces (A.upper t ω) (Y t ω) := by
    filter_upwards [A.ranked_incidence,hLife,hLowerPath] with ω h hl hY t ht
    rw [← hY t ht]
    exact h t (hl.symm ▸ ht)
  have hStages (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, A.upper t ω = C.upperPath t ω := by
    have ht : ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < A.lifetime ω := by
      filter_upwards [G.cutoff_strict_lt_lifetime (C := C),hLife] with ω h hl
      exact hl.symm ▸ h j
    obtain ⟨U⟩ := A.upper_prefix (κ j) (C.stages j).cutoff_isStoppingTime
      ⟨scalarInteriorHorizon j,(C.stages j).cutoff_le_horizon⟩ ht
    let V : SuppliedOneWallRankedReflectedPrefix P XB hXB ℱ hXBa hindX
        (fun z => Real.sqrt (2*a z)) b (InterlacingWallIndices.equal (n+1)) true wall A.upper Y (κ j) := {
      lower := U.lower
      upper := U.upper
      equation := U.equation
      path_eq := U.path_eq
      lower_support := fun i => by
        filter_upwards [U.lower_support i,hLowerPath,G.cutoff_strict_lt_lifetime (C := C)] with ω h hY hκ
        filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t hp ht
        have ht' : (t : WithTop ℝ≥0) ≤ (κ j ω : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr ht
        rw [← hY t (ht'.trans_lt (hκ j))]
        exact hp
      upper_support := fun i => by
        filter_upwards [U.upper_support i,hLowerPath,G.cutoff_strict_lt_lifetime (C := C)] with ω h hY hκ
        filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t hp ht
        have ht' : (t : WithTop ℝ≥0) ≤ (κ j ω : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr ht
        rw [← hY t (ht'.trans_lt (hκ j))]
        exact hp }
    filter_upwards [G.supplied_upper_compare_stage (C := C) A.upper R D Lx hb hρ hNoise
        A.upper_initial hInc j V] with ω h t ht
    exact funext fun i => (h t ht i).1
  refine ⟨hLife,?_⟩
  filter_upwards [hLowerPath,ae_all_iff.mpr hStages] with ω hY hX t ht
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp ht
  exact Prod.ext (hX j t hj.le) (hY t ht)

end SuppliedAbsorbingLeftEqualPredeathSystem
end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
