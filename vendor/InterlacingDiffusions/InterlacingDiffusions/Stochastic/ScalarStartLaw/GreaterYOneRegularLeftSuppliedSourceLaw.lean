module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftSuppliedSystem
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightSuppliedUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftSourceLaw

/-! The supplied left reflected pair has the same literal fixed-start
and earlier-event killed transition as the constructed original-driver pair. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open GreaterYOneRegularLeftStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {E : ScalarInteriorExhaustion I c} {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)


variable {n : ℕ}
local notation "Idx" => Fin n ⊕ Fin (n+1)
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "e" => greaterYReverseMeasurableEquiv n
local notation "K" => actualGreaterYOneRegularLeftAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hb hρ hNoise u v
variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  (A : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ξ → ℝ)
  (hA : ∀ i, IsBrownianReal (A i) Q) (ℱA : Filtration ℝ≥0 mΞ)
  (hAa : ∀ i, StronglyAdapted ℱA (A i))
  (hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q)
  (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[ℱA 0] N)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => A i t ω-A i s ω) (fun ω => A j t ω-A j s ω) Q)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (A i t ω-A i s ω,A j t ω-A j s ω)) inferInstance) (ℱA s) Q)
  (hInd : ∀ i j, IndepFun (fun ω r => A (.inl i) r ω) (fun ω r => A (.inr j) r ω) Q)

variable {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (V : SuppliedLeftReflectedGreaterY Q A hA ℱA hAa hindA a b d I wall x y)
  (hWall : wall ∈ closure I) (Lb : ℝ≥0) (hbb : LipschitzOnWith Lb b I)

include D hbb in
/-- Same-basis pathwise equality up to the exact first physical lower
collision follows from the checked orientation-reflected comparison. -/
theorem suppliedLeftReflectedGreaterY_agrees_with_construction
    (C : Construction A hA ℱA hAa hindA
      (a := a) (b := b) (d := d) (I := I) (wall := wall) (x := x) (y := y))
    (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
    (D' : ScalarRegularEndpointLimits a d I wall) (L : ℝ≥0) (hb : LipschitzOnWith L d I)
    (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[ℱA 0] N) :
    V.lifetime =ᵐ[Q] C.collisionTime ∧
      ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.collisionTime ω → V.state t ω = C.state t ω := by
  obtain ⟨hLife,hPair⟩ := GreaterYOneRegularRightStage.suppliedRightReflectedGreaterY_agrees_with_construction
    C V.reflectSpace R.reflectSpace (ScalarRegularEndpointLimits.reflectSpace R D)
    Lb (lipschitzOnWith_reflectSpace hbb) R'.reflectSpace (ScalarRegularEndpointLimits.reflectSpace R' D')
    L (lipschitzOnWith_reflectSpace hb) hNullA
  refine ⟨hLife.mono fun ω h => h.trans (C.collisionTime_eq ω).symm,?_⟩
  filter_upwards [hPair] with ω h t ht
  rw [C.collisionTime_eq] at ht
  have hP := congrArg (fun p : (Fin n → ℝ) × (Fin (n+1) → ℝ) => Sum.elim p.1 p.2) (h t ht)
  change Sum.elim (V.reflectSpace.upper t ω) (V.reflectSpace.lower t ω) = C.upper.state t ω at hP
  rw [V.reflectSpace_state] at hP
  have hS := congrFun (C.state_eq_reflection t) ω
  change C.state t ω = e (C.upper.state t ω) at hS
  apply (greaterYReverseMeasurableEquiv n).injective
  rw [hS,greaterYReverseMeasurableEquiv_apply_apply]
  exact hP

private theorem suppliedLeft_killedLawOn_eq_constructed
    (C : Construction A hA ℱA hAa hindA
      (a := a) (b := b) (d := d) (I := I) (wall := wall) (x := x) (y := y))
    (hLife : V.lifetime =ᵐ[Q] C.collisionTime)
    (hPath : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.collisionTime ω → V.state t ω = C.state t ω)
    (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[ℱA 0] N)
    (S : Set Ξ) (t : ℝ≥0) :
    V.killedLawOn S t = C.killedLawOn S t := by
  let Alive := {ω | (t : WithTop ℝ≥0) < C.collisionTime ω}
  have hset : {ω | (t : WithTop ℝ≥0) < V.lifetime ω} =ᵐ[Q.restrict S] Alive :=
    (ae_restrict_of_ae hLife).mono fun ω h => by
      change ((t : WithTop ℝ≥0) < V.lifetime ω) = ((t : WithTop ℝ≥0) < C.collisionTime ω)
      rw [h]
  have hAlive : MeasurableSet Alive := by
    simpa only [Alive,C.collisionTime_eq] using
      ℱA.le t _ (GreaterYOneRegularRightStage.StageConstruction.measurableSet_survives
        (G := C.lowerRow) hNullA t)
  unfold SuppliedLeftReflectedGreaterY.killedLawOn Construction.killedLawOn
  rw [Measure.restrict_congr_set hset]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae (ae_restrict_of_ae hPath),ae_restrict_mem hAlive] with ω hP hω
  exact hP t hω

include D hd q₀ huv hN hNullA hWall hbb hCross hJoint hInd in
/-- The supplied left SDER has the literal block at every nonnegative
elapsed time and the same conditional Borel kernel on every earlier event. -/
theorem absorbingLeft_supplied_source_killedLaws (hw : Sum.elim x y ∈ Live) :
    (∀ t : ℝ≥0, V.killedLawOn univ t = K t (Sum.elim x y)) ∧
      ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ S : Set Ξ, MeasurableSet[ℱA s] S →
        V.killedLawOn S t = (V.killedLawOn S s).bind (K (t-s)) := by
  obtain ⟨C,hFixed,hStep⟩ := exists_absorbingLeft_source_killedLaws X Y G R R' D D' hd
    hNull hc hk L hb hρ hNoise q₀ u v huv hN A hA ℱA hAa hindA hNullA
    hCross hJoint hInd hWall Lb hbb hw
  let Cleft : Construction A hA ℱA hAa hindA
      (a := a) (b := b) (d := d) (I := I) (wall := wall) (x := x) (y := y) := C
  obtain ⟨hLife,hPath⟩ := suppliedLeftReflectedGreaterY_agrees_with_construction
    (D := D) (A := A) (hA := hA) (ℱA := ℱA) (hAa := hAa) (hindA := hindA)
    (V := V) (Lb := Lb) (hbb := hbb) Cleft R R' D' L hb hNullA
  have hEq := suppliedLeft_killedLawOn_eq_constructed
    (A := A) (hA := hA) (ℱA := ℱA) (hAa := hAa) (hindA := hindA) V Cleft hLife hPath hNullA
  refine ⟨fun t => (hEq univ t).trans (hFixed t),?_⟩
  intro s t hst S hS
  rcases hst.eq_or_lt with rfl | hst
  · rw [tsub_self,actualGreaterYOneRegularLeftAmbientBlockKernel_zero,Measure.id_comp]
  · rw [hEq S t,hEq S s]
    exact hStep hst S hS

include D hd q₀ huv hN hNullA hWall hbb hCross hJoint hInd in
theorem absorbingLeft_supplied_source_killedLaw_eq_kernel (hw : Sum.elim x y ∈ Live) (t : ℝ≥0) :
    V.killedLawOn univ t = K t (Sum.elim x y) :=
  (absorbingLeft_supplied_source_killedLaws X Y G R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN
    A hA ℱA hAa hindA hNullA hCross hJoint hInd V hWall Lb hbb hw).1 t

include D hd q₀ huv hN hNullA hWall hbb hCross hJoint hInd in
theorem absorbingLeft_supplied_source_killedLawOn_eq_bind (hw : Sum.elim x y ∈ Live)
    {s t : ℝ≥0} (hst : s ≤ t) (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    V.killedLawOn S t = (V.killedLawOn S s).bind (K (t-s)) :=
  (absorbingLeft_supplied_source_killedLaws X Y G R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN
    A hA ℱA hAa hindA hNullA hCross hJoint hInd V hWall Lb hbb hw).2 hst S hS

end InterlacingDiffusions.Stochastic.ScalarStartLaw
