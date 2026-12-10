module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageSource
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftOneWallReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftKernelConjugation

/-! The absorbing-left source process on its original drivers. Reflection
reuses the right construction with the two neighbouring walls exchanged. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftStage

open GreaterYOneRegularRightStage ScalarStartLaw

variable {n : ℕ} {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  (A : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ξ → ℝ)
  (hA : ∀ i, IsBrownianReal (A i) Q) (ℱ : Filtration ℝ≥0 mΞ)
  (hAa : ∀ i, StronglyAdapted ℱ (A i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱ s) Q)

local notation "Idx" => Fin n ⊕ Fin (n+1)

/-- Negated Brownian drivers, reversed inside the two original rows. -/
def reflectedDrivers (i : Idx) : ℝ≥0 → Ξ → ℝ := -A (greaterYReverseEquiv n i)

omit [IsProbabilityMeasure Q] in
include hA in
theorem reflectedDrivers_brownian (i : Idx) : IsBrownianReal (reflectedDrivers A i) Q :=
  (hA (greaterYReverseEquiv n i)).neg

include hAa in
theorem reflectedDrivers_adapted (i : Idx) : StronglyAdapted ℱ (reflectedDrivers A i) :=
  fun t => (hAa (greaterYReverseEquiv n i) t).neg

omit [IsProbabilityMeasure Q] in
include hind in
theorem reflectedDrivers_indep (i : Idx) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => reflectedDrivers A i t ω - reflectedDrivers A i s ω)
      inferInstance) (ℱ s) Q :=
  indep_brownianIncrement_neg ℱ (hind (greaterYReverseEquiv n i)) s t hst

variable
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => A i t ω-A i s ω) (fun ω => A j t ω-A j s ω) Q)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (A i t ω-A i s ω,A j t ω-A j s ω)) inferInstance) (ℱ s) Q)
  (hInd : ∀ i j, IndepFun (fun ω r => A (.inl i) r ω) (fun ω r => A (.inr j) r ω) Q)

omit [IsProbabilityMeasure Q] in
include hCross in
theorem reflectedDrivers_cross (i j : Idx) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) :
    IndepFun (fun ω => reflectedDrivers A i t ω-reflectedDrivers A i s ω)
      (fun ω => reflectedDrivers A j t ω-reflectedDrivers A j s ω) Q := by
  have h := hCross (greaterYReverseEquiv n i) (greaterYReverseEquiv n j)
    ((greaterYReverseEquiv n).injective.ne hij) s t hst
  have hNeg := h.comp (measurable_neg : Measurable (fun x : ℝ => -x)) measurable_neg
  change IndepFun (fun ω => -(A (greaterYReverseEquiv n i) t ω-A (greaterYReverseEquiv n i) s ω))
    (fun ω => -(A (greaterYReverseEquiv n j) t ω-A (greaterYReverseEquiv n j) s ω)) Q at hNeg
  simpa only [reflectedDrivers,Pi.neg_apply,neg_sub_neg,neg_sub] using hNeg

omit [IsProbabilityMeasure Q] in
include hJoint in
theorem reflectedDrivers_joint (i j : Idx) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => (reflectedDrivers A i t ω-reflectedDrivers A i s ω,
      reflectedDrivers A j t ω-reflectedDrivers A j s ω)) inferInstance) (ℱ s) Q := by
  let f (w : ℝ × ℝ) := (-w.1,-w.2)
  have hf : Measurable f := measurable_fst.neg.prodMk measurable_snd.neg
  have he : (fun ω => (reflectedDrivers A i t ω-reflectedDrivers A i s ω,
        reflectedDrivers A j t ω-reflectedDrivers A j s ω)) =
      f ∘ (fun ω => (A (greaterYReverseEquiv n i) t ω - A (greaterYReverseEquiv n i) s ω,
        A (greaterYReverseEquiv n j) t ω - A (greaterYReverseEquiv n j) s ω)) := by
    funext ω
    simp only [f,reflectedDrivers,Pi.neg_apply,Function.comp_apply,neg_sub_neg,neg_sub]
  rw [he,← MeasurableSpace.comap_comp]
  exact indep_of_indep_of_le_left (hJoint _ _ ((greaterYReverseEquiv n).injective.ne hij) s t hst)
    (MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hf))

omit [IsProbabilityMeasure Q] in
include hInd in
theorem reflectedDrivers_indep_rows (i : Fin n) (j : Fin (n+1)) :
    IndepFun (fun ω r => reflectedDrivers A (.inl i) r ω)
      (fun ω r => reflectedDrivers A (.inr j) r ω) Q := by
  have hf : Measurable (fun f : ℝ≥0 → ℝ => -f) := Measurable.of_eval (fun r => (measurable_pi_apply r).neg)
  exact (hInd i.rev j.rev).comp hf hf

section Reindex

variable {B B' : ℝ≥0 → Ξ → ℝ} {hB : IsBrownianReal B Q} {hB' : IsBrownianReal B' Q}
  {hBa : StronglyAdapted ℱ B} {hBa' : StronglyAdapted ℱ B'}
  {hI : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) Q}
  {hI' : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B' t ω-B' s ω) inferInstance) (ℱ s) Q}
  {σ σ' b b' : ℝ → ℝ} (hBeq : B = B') (hσ : σ = σ') (hb : b = b')
  {l u : Ξ → C(ℝ≥0,ℝ)} {T : Ξ → ℝ≥0}
  {I₀ : Set ℝ} {wall₀ : ℝ} {W₀ : ScalarOneWallExhaustion I₀ true wall₀} {ξ ξ' : Ξ → ℝ}
  (hξ : ξ = ξ')

def reindexUpperEquation
    (S : ReflectedPrefixEquation Q B hB ℱ hBa hI σ b l u T) :
    ReflectedPrefixEquation Q B' hB' ℱ hBa' hI' σ' b' l u T := by
  subst B' σ' b'
  exact S

private theorem reindexUpperEquation_fields
    (S : ReflectedPrefixEquation Q B hB ℱ hBa hI σ b l u T) :
    (reindexUpperEquation ℱ hBeq hσ hb S : ReflectedPrefixEquation Q B' hB' ℱ hBa' hI' σ' b' l u T).path = S.path ∧
    (reindexUpperEquation ℱ hBeq hσ hb S : ReflectedPrefixEquation Q B' hB' ℱ hBa' hI' σ' b' l u T).lowerPush = S.lowerPush ∧
    (reindexUpperEquation ℱ hBeq hσ hb S : ReflectedPrefixEquation Q B' hB' ℱ hBa' hI' σ' b' l u T).upperPush = S.upperPush := by
  subst B' σ' b'
  exact ⟨rfl,rfl,rfl⟩

def reindexLowerFamily
    (S : ScalarOneWallFamily Q B hB ℱ hBa hI σ b W₀ ξ) :
    ScalarOneWallFamily Q B' hB' ℱ hBa' hI' σ' b' W₀ ξ' := by
  subst B' σ' b' ξ'
  exact S

private theorem reindexLowerFamily_fields
    (S : ScalarOneWallFamily Q B hB ℱ hBa hI σ b W₀ ξ) :
    (reindexLowerFamily ℱ hBeq hσ hb hξ S : ScalarOneWallFamily Q B' hB' ℱ hBa' hI' σ' b' W₀ ξ').path = S.path ∧
    (reindexLowerFamily ℱ hBeq hσ hb hξ S : ScalarOneWallFamily Q B' hB' ℱ hBa' hI' σ' b' W₀ ξ').push = S.push ∧
    (reindexLowerFamily ℱ hBeq hσ hb hξ S : ScalarOneWallFamily Q B' hB' ℱ hBa' hI' σ' b' W₀ ξ').lifetime = S.lifetime := by
  subst B' σ' b' ξ'
  exact ⟨rfl,rfl,rfl⟩

end Reindex

variable {a b d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}

/-- A source construction in the opposite orientation with the original
left coefficients and drivers retained as indices of the result. -/
abbrev Construction :=
  SourceConstruction (reflectedDrivers A) (reflectedDrivers_brownian A hA) ℱ
    (reflectedDrivers_adapted A ℱ hAa) (reflectedDrivers_indep A ℱ hind)
    (fun z => a (-z)) (fun z => -b (-z)) (fun z => -d (-z))
    ((fun z : ℝ => -z) ⁻¹' I) (-wall)
    (reverseNegateCoordinates Fin.revPerm x) (reverseNegateCoordinates Fin.revPerm y)

variable {A hA ℱ hAa hind}
  (C : Construction A hA ℱ hAa hind (a := a) (b := b) (d := d) (I := I) (wall := wall) (x := x) (y := y))

namespace Construction

/-- Original upper path. It is paired with the original sign of its
Brownian driver and the swapped moving regulators below. -/
def upperPath (t : ℝ≥0) (ω : Ξ) (i : Fin n) : ℝ :=
  -path C.lowerRow C.exhaustion C.upper.delta _ C.upper.prefixes t ω i.rev

def lowerPath (t : ℝ≥0) (ω : Ξ) (i : Fin (n+1)) : ℝ := -C.lowerRow.path t ω i.rev

def lowerPush (t : ℝ≥0) (ω : Ξ) (i : Fin n) : ℝ :=
  GreaterYOneRegularRightStage.upperPush C.lowerRow C.exhaustion C.upper.delta _ C.upper.prefixes t ω i.rev

def upperPush (t : ℝ≥0) (ω : Ξ) (i : Fin n) : ℝ :=
  GreaterYOneRegularRightStage.lowerPush C.lowerRow C.exhaustion C.upper.delta _ C.upper.prefixes t ω i.rev

def state (t : ℝ≥0) (ω : Ξ) : Idx → ℝ := Sum.elim (C.upperPath t ω) (C.lowerPath t ω)

theorem state_eq_reflection (t : ℝ≥0) :
    C.state t = greaterYReverseMeasurableEquiv n ∘ C.upper.state t := by
  funext ω i
  cases i <;> rfl

/-- The killing time is the exact first collision of the autonomous lower
coordinates after restoration of the original orientation. -/
def collisionTime : Ξ → WithTop ℝ≥0 := reflectedFirstCollisionTime C.lowerPath

theorem collisionTime_eq (ω : Ξ) : C.collisionTime ω = C.lowerRow.collisionTime ω :=
  reflectedFirstCollisionTime_reverseNegate C.lowerRow.path ω (C.lowerRow.continuous ω)

/-- Compact-stage equation on the original driver. Its two lower-row walls
are the sign-reversed right stage walls in their exchanged order. -/
def upperPrefixEquation (j : ℕ) (i : Fin n) :
    ReflectedPrefixEquation Q (A (.inl i)) (hA (.inl i)) ℱ (hAa (.inl i)) (hind (.inl i))
      (fun z => Real.sqrt (2*a z)) b
      (fun ω => -GreaterYOneRegularRightStage.upper C.lowerRow (C.upper.delta j) (C.exhaustion.cutoff j) (scalarInteriorHorizon j) i.rev ω)
      (fun ω => -GreaterYOneRegularRightStage.lower C.lowerRow (C.upper.delta j) (C.exhaustion.cutoff j) (scalarInteriorHorizon j) i.rev ω)
      (fun _ => scalarInteriorHorizon j) := by
  exact reindexUpperEquation ℱ
    (by simp only [reflectedDrivers,greaterYReverseEquiv_inl,Fin.rev_rev,neg_neg])
    (funext fun z => by rw [neg_neg]) (funext fun z => by rw [neg_neg,neg_neg])
    ((C.upper.prefixes j).equation i.rev).reflectSpace

/-- Compact exhausted autonomous lower process, with reflection at the
original left endpoint and its original Brownian driver. -/
def lowerFamily (i : Fin (n+1)) :
    ScalarOneWallFamily Q (A (.inr i)) (hA (.inr i)) ℱ (hAa (.inr i)) (hind (.inr i))
      (fun z => Real.sqrt (2*a z)) d C.exhaustion.reflectSpace (fun _ => y i) := by
  exact reindexLowerFamily ℱ
    (by simp only [reflectedDrivers,greaterYReverseEquiv_inr,Fin.rev_rev,neg_neg])
    (funext fun z => by rw [neg_neg]) (funext fun z => by rw [neg_neg,neg_neg])
    (by simp only [reverseNegateCoordinates,Fin.revPerm_apply,Fin.rev_rev,neg_neg])
    (SourceConstruction.lowerFamily C i.rev).reflectSpace

/-- The reflected compact upper equations realise the actual path and
both full moving pushes on each stage before its own clock. -/
theorem upperPrefixEquation_eq_patched :
    ∀ᵐ ω ∂Q, ∀ j t,
      t ≤ clock C.lowerRow (C.upper.delta j) (C.exhaustion.cutoff j) (scalarInteriorHorizon j) ω →
      ∀ i, (C.upperPrefixEquation j i).path t ω = C.upperPath t ω i ∧
        (C.upperPrefixEquation j i).lowerPush ω t = C.lowerPush t ω i ∧
        (C.upperPrefixEquation j i).upperPush ω t = C.upperPush t ω i := by
  filter_upwards [C.upper.patch] with ω hPatch j t ht i
  have h := hPatch j t ht i.rev
  unfold upperPrefixEquation
  rw [(reindexUpperEquation_fields ℱ _ _ _ ((C.upper.prefixes j).equation i.rev).reflectSpace).1,
    (reindexUpperEquation_fields ℱ _ _ _ ((C.upper.prefixes j).equation i.rev).reflectSpace).2.1,
    (reindexUpperEquation_fields ℱ _ _ _ ((C.upper.prefixes j).equation i.rev).reflectSpace).2.2]
  exact ⟨congrArg Neg.neg h.1,h.2.2,h.2.1⟩

/-- The autonomous left-wall scalar solutions have infinite lifetime on
the original basis and agree with the observed lower coordinates. -/
theorem lowerFamily_eq_path (i : Fin (n+1)) :
    ∀ᵐ ω ∂Q, (C.lowerFamily i).lifetime ω = ⊤ ∧
      ∀ t, (C.lowerFamily i).path t ω = C.lowerPath t ω i := by
  let S := SourceConstruction.lowerFamily C i.rev
  filter_upwards [S.reflectSpace_path_push_before_lifetime, C.lower_lifetime i.rev, C.lower_eq]
    with ω hEq hLife hRow
  unfold lowerFamily
  rw [(reindexLowerFamily_fields ℱ _ _ _ _ S.reflectSpace).2.2,
    ScalarOneWallFamily.reflectSpace_lifetime, (reindexLowerFamily_fields ℱ _ _ _ _ S.reflectSpace).1]
  refine ⟨hLife,fun t => ?_⟩
  have ht : (t : WithTop ℝ≥0) < S.lifetime ω := by
    change S.lifetime ω = ⊤ at hLife
    rw [hLife]
    exact WithTop.coe_lt_top _
  exact (hEq t ht).1.trans (congrArg Neg.neg (hRow t i.rev).symm)

/-- Before any strictly surviving horizon, a single genuine prefix
realises both physical neighbouring lower walls through that horizon. -/
theorem eventually_physical_upperPrefix :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.collisionTime ω →
      ∀ᶠ j : ℕ in atTop, ∀ r ≤ t, ∀ i : Fin n,
        (-GreaterYOneRegularRightStage.upper C.lowerRow (C.upper.delta j) (C.exhaustion.cutoff j)
          (scalarInteriorHorizon j) i.rev ω) r = C.lowerPath r ω i.castSucc ∧
        (-GreaterYOneRegularRightStage.lower C.lowerRow (C.upper.delta j) (C.exhaustion.cutoff j)
          (scalarInteriorHorizon j) i.rev ω) r = C.lowerPath r ω i.succ ∧
        (C.upperPrefixEquation j i).path r ω = C.upperPath r ω i ∧
        (C.upperPrefixEquation j i).lowerPush ω r = C.lowerPush r ω i ∧
        (C.upperPrefixEquation j i).upperPush ω r = C.upperPush r ω i := by
  filter_upwards [C.upper.eventually_observe_live,C.upperPrefixEquation_eq_patched]
    with ω hLive hPatch t ht
  rw [C.collisionTime_eq] at ht
  filter_upwards [hLive t ht] with j hj r hr i
  have hClock := hr.trans hj.1.le
  have hWalls := walls_eq_path C.lowerRow (C.upper.delta j) (C.exhaustion.cutoff j)
    (scalarInteriorHorizon j) ω r hClock
  refine ⟨?_,?_,hPatch j r hClock i⟩
  · change -walls C.lowerRow (C.upper.delta j) (C.exhaustion.cutoff j) (scalarInteriorHorizon j) r ω i.rev.succ =
      -C.lowerRow.path r ω i.castSucc.rev
    rw [hWalls,Fin.rev_castSucc]
  · change -walls C.lowerRow (C.upper.delta j) (C.exhaustion.cutoff j) (scalarInteriorHorizon j) r ω i.rev.castSucc =
      -C.lowerRow.path r ω i.succ.rev
    rw [hWalls,Fin.rev_succ]

/-- The fixed earlier-event killed law uses the original source state and
exact lower collision time. -/
def killedLawOn (S : Set Ξ) (t : ℝ≥0) : Measure (Idx → ℝ) :=
  ((Q.restrict S).restrict {ω | (t : WithTop ℝ≥0) < C.collisionTime ω}).map (C.state t)

theorem killedLawOn_eq_map (S : Set Ξ) (t : ℝ≥0) :
    C.killedLawOn S t = (C.upper.killedLawOn S t).map (greaterYReverseMeasurableEquiv n) := by
  unfold killedLawOn StageConstruction.killedLawOn
  simp only [C.collisionTime_eq,C.state_eq_reflection]
  exact (Measure.map_map (greaterYReverseMeasurableEquiv n).measurable
    ((C.upper.state_adapted t).mono (ℱ.le t)).measurable).symm

end Construction
end InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftStage
