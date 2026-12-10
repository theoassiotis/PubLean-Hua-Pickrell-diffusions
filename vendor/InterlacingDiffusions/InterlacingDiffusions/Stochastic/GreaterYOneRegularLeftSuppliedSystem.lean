module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftStageSource
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightSuppliedSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathPairAgreement

/-! Supplied original equations for the opposite unequal absorbing-left
branch. The autonomous lower row reflects at the physical left wall. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftStage

open GreaterYOneRegularRightStage

/-- The supplied finite lower death is witnessed by escape at the
opposite endpoint or by a vanishing gap of adjacent lower coordinates.
The physical left wall is part of the reflecting state. -/
def IsLeftReflectedLowerDeathTrace {n : ℕ} (I : Set ℝ)
    (Y : ℝ≥0 → Fin (n+1) → ℝ) (r : ℝ≥0) : Prop :=
  (∃ (i : Fin (n+1)) (e : EReal), (∀ z ∈ I, (z : EReal) < e) ∧
    Tendsto (fun t => (Y t i : EReal)) (𝓝[<] r) (𝓝 e)) ∨
  ∃ i : Fin n, Tendsto (fun t => Y t i.succ - Y t i.castSucc) (𝓝[<] r) (𝓝 0)

/-- The original paired SDER, specified on bounded live prefixes on the
supplied basis. The upper reflections are at the two adjacent lower paths. -/
structure SuppliedLeftReflectedGreaterY {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b d : ℝ → ℝ) (I : Set ℝ) (wall : ℝ) (x : Fin n → ℝ) (y : Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → Fin n → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  lower_initial : lower 0 =ᵐ[P] fun _ => y
  lower_adapted : StronglyAdapted ℱ lower
  lower_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i, lower t ω i ∈ insert wall I) ∧ StrictMono (lower t ω) ∧ ContinuousAt (fun s => lower s ω) t
  interlaces : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    greaterYInterlaces (upper t ω) (lower t ω)
  lower_death : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, lifetime ω = (t : WithTop ℝ≥0) →
    0 < t ∧ IsLeftReflectedLowerDeathTrace I (fun s => lower s ω) t
  lower_prefix : ∀ (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    ∃ U : ∀ i, OneWallPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
      (fun z => Real.sqrt (2*a z)) d true (scalarConstantWall wall) r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = lower t ω i
  upper_prefix : ∀ (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    Nonempty (SuppliedRankedReflectedPrefix P (fun i => B (.inl i)) (fun i => hB (.inl i))
      ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun z => Real.sqrt (2*a z)) b
      (InterlacingWallIndices.greaterY n) upper lower r)

theorem leftDeathTrace_reflectSpace {n : ℕ} {I : Set ℝ}
    {Y : ℝ≥0 → Fin (n+1) → ℝ} {r : ℝ≥0} (h : IsLeftReflectedLowerDeathTrace I Y r) :
    IsRightReflectedLowerDeathTrace ((fun z : ℝ => -z) ⁻¹' I)
      (fun t => reverseNegateCoordinates Fin.revPerm (Y t)) r := by
  rcases h with ⟨i,e,he,hlim⟩ | ⟨i,hgap⟩
  · refine Or.inl ⟨i.rev,-e,?_,?_⟩
    · intro z hz
      have hlt : (-z : ℝ) ∈ I := hz
      simpa only [EReal.coe_neg,neg_neg] using EReal.neg_lt_neg_iff.mpr (he (-z) hlt)
    · have hNeg := (continuous_neg.continuousAt (x := e)).tendsto.comp hlim
      change Tendsto (fun t => -(Y t i : EReal)) (𝓝[<] r) (𝓝 (-e)) at hNeg
      simpa only [reverseNegateCoordinates,Fin.revPerm_apply,Fin.rev_rev,EReal.coe_neg] using hNeg
  · refine Or.inr ⟨i.rev,?_⟩
    simpa only [reverseNegateCoordinates,Fin.revPerm_apply,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev,
      neg_sub_neg] using hgap

namespace SuppliedLeftReflectedGreaterY

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q] {n : ℕ}
  {A : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ξ → ℝ} {hA : ∀ i, IsBrownianReal (A i) Q}
  {ℱ : Filtration ℝ≥0 mΞ} {hAa : ∀ i, StronglyAdapted ℱ (A i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱ s) Q}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (S : SuppliedLeftReflectedGreaterY Q A hA ℱ hAa hind a b d I wall x y)

local notation "Aᵣ" => reflectedDrivers A
local notation "hAᵣ" => reflectedDrivers_brownian A hA
local notation "hAaᵣ" => reflectedDrivers_adapted A ℱ hAa
local notation "hindᵣ" => reflectedDrivers_indep A ℱ hind

theorem scalarConstantWall_negated (w : ℝ) :
    (fun ω : Ξ => -scalarConstantWall w ω) = scalarConstantWall (-w) := by
  funext ω
  ext t
  rfl

/-- The original supplied left SDER is carried into the right SDER on the
same sample space and filtration. The prefix equations use the checked
sign change of the actual Itô integrals and preserve both supports. -/
def reflectSpace :
    SuppliedRightReflectedGreaterY Q Aᵣ hAᵣ ℱ hAaᵣ hindᵣ
      (fun z => a (-z)) (fun z => -b (-z)) (fun z => -d (-z))
      ((fun z : ℝ => -z) ⁻¹' I) (-wall)
      (reverseNegateCoordinates Fin.revPerm x) (reverseNegateCoordinates Fin.revPerm y) where
  upper t ω := reverseNegateCoordinates Fin.revPerm (S.upper t ω)
  lower t ω := reverseNegateCoordinates Fin.revPerm (S.lower t ω)
  lifetime := S.lifetime
  lifetime_isStoppingTime := S.lifetime_isStoppingTime
  upper_initial := S.upper_initial.mono fun _ h i => congrArg Neg.neg (h i.rev)
  lower_initial := S.lower_initial.mono fun _ h => congrArg (reverseNegateCoordinates Fin.revPerm) h
  lower_adapted t := by
    let : MeasurableSpace Ξ := ℱ t
    exact (Measurable.of_eval fun (i : Fin (n+1)) =>
      ((measurable_pi_apply i.rev).comp (S.lower_adapted t).measurable).neg).stronglyMeasurable
  lower_live := by
    filter_upwards [S.lower_live] with ω h t ht
    obtain ⟨hPhys,hOrd,hc⟩ := h t ht
    refine ⟨?_, (strictMono_reverseNegate_iff _).mpr hOrd,continuousAt_pi.mpr fun i => ?_⟩
    · intro i
      change -(S.lower t ω i.rev) ∈ insert (-wall) ((fun z : ℝ => -z) ⁻¹' I)
      simpa only [mem_insert_iff,mem_preimage,neg_neg,neg_inj] using hPhys i.rev
    · exact ((continuous_apply i.rev).continuousAt.comp hc).neg
  interlaces := S.interlaces.mono fun ω h t ht =>
    (greaterYInterlaces_reverseNegate_iff (S.upper t ω) (S.lower t ω)).mpr (h t ht)
  lower_death := S.lower_death.mono fun _ h t ht => ⟨(h t ht).1,leftDeathTrace_reflectSpace (h t ht).2⟩
  lower_prefix := by
    intro r hrt hBound hLive
    obtain ⟨U,hU⟩ := S.lower_prefix r hrt hBound hLive
    let Uᵣ (i : Fin (n+1)) :
      OneWallPrefixEquation Q (Aᵣ (.inr i)) (hAᵣ (.inr i)) ℱ (hAaᵣ (.inr i)) (hindᵣ (.inr i))
        (fun z => Real.sqrt (2*a (-z))) (fun z => -d (-z)) false (scalarConstantWall (-wall)) r :=
      scalarConstantWall_negated wall ▸ (U i.rev).reflectSpace
    refine ⟨Uᵣ,?_⟩
    filter_upwards [hU] with ω h t ht i
    have he : (Uᵣ i).path t ω = -(U i.rev).path t ω := by
      unfold Uᵣ
      generalize heq : scalarConstantWall_negated (Ξ := Ξ) wall = hwall
      cases hwall
      rfl
    exact he.trans (congrArg Neg.neg (h t ht i.rev))
  upper_prefix := by
    intro r hrt hBound hLive
    obtain ⟨U⟩ := S.upper_prefix r hrt hBound hLive
    refine ⟨{
      lower := fun i ω => -U.upper i.rev ω
      upper := fun i ω => -U.lower i.rev ω
      equation := fun i => (U.equation i.rev).reflectSpace
      path_eq := U.path_eq.mono fun _ h t ht i => congrArg Neg.neg (h t ht i.rev)
      lower_rank := ?_
      upper_rank := ?_ }⟩
    · intro i
      refine (U.upper_rank i.rev).mono fun _ h => h.mono fun t ht => ?_
      obtain ⟨k,hk,hX⟩ := ht
      have he : k = i.rev.succ := Option.some.inj hk.symm
      subst k
      refine ⟨i.castSucc,rfl,?_⟩
      simpa only [reverseNegateCoordinates,Fin.revPerm_apply,Fin.rev_castSucc] using congrArg Neg.neg hX
    · intro i
      refine (U.lower_rank i.rev).mono fun _ h => h.mono fun t ht => ?_
      obtain ⟨k,hk,hX⟩ := ht
      have he : k = i.rev.castSucc := Option.some.inj hk.symm
      subst k
      refine ⟨i.succ,rfl,?_⟩
      simpa only [reverseNegateCoordinates,Fin.revPerm_apply,Fin.rev_succ] using congrArg Neg.neg hX

/-- The supplied original pair in the literal source block order. -/
def state (t : ℝ≥0) (ω : Ξ) : (Fin n ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (S.upper t ω) (S.lower t ω)

/-- Direct killed observation on an earlier event with strict
survival at the supplied lifetime. -/
def killedLawOn (U : Set Ξ) (t : ℝ≥0) : Measure ((Fin n ⊕ Fin (n+1)) → ℝ) :=
  ((Q.restrict U).restrict {ω | (t : WithTop ℝ≥0) < S.lifetime ω}).map (S.state t)

theorem reflectSpace_state (t : ℝ≥0) (ω : Ξ) :
    Sum.elim (S.reflectSpace.upper t ω) (S.reflectSpace.lower t ω) =
      ScalarStartLaw.greaterYReverseMeasurableEquiv n (S.state t ω) := by
  funext i
  cases i <;> rfl

end SuppliedLeftReflectedGreaterY
end InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftStage
