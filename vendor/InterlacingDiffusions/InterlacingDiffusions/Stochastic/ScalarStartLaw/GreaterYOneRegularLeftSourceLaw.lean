module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftStageSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftAmbientBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightSourceLaw

/-! Fixed-start and earlier-event source identification for the literal
absorbing-left greater-Y determinant on the supplied Brownian basis. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 440000

open Set Function MeasureTheory ProbabilityTheory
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
  {Eᵣ : ScalarInteriorExhaustion ((fun z : ℝ => -z) ⁻¹' I) (-c)}
  {Wᵣ : ScalarOneWallExhaustion ((fun z : ℝ => -z) ⁻¹' I) false (-wall)}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (Xᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => -b (-z)) Eᵣ
    hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Yᵣ : OneWallLifetimeKernelFamily (fun z => a (-z)) (fun z => -d (-z)) Wᵣ
    hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Gᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => deriv (fun y => a (-y)) z-(-d (-z)))
    Eᵣ hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (uᵣ vᵣ : ↑((fun z : ℝ => -z) ⁻¹' I : Set ℝ)) (huvᵣ : uᵣ.val < vᵣ.val)
  (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)
local notation "hcᵣ" => (reflectedScalarStart (⟨c,hc⟩ : I)).property
local notation "hbᵣ" => lipschitzOnWith_reflectSpace hb
local notation "hNoiseᵣ" => scalarNoiseBound_reflectSpace hNoise
local notation "Dᵣ'" => ScalarRegularEndpointLimits.reflectSpace R' D'

variable {n : ℕ}
local notation "Idx" => Fin n ⊕ Fin (n+1)
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "Liveᵣ" => greaterYOneRegularRightLiveState n Iᵣ (-wall)
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "Oᵣ" => rankedInteriorTerminal (greaterYFlowRankEquiv n) Iᵣ
local notation "e" => greaterYReverseMeasurableEquiv n
local notation "Dᵣ" => ScalarRegularEndpointLimits.reflectSpace R D
local notation "qᵣ" => reflectedScalarStart q₀
local notation "K" => actualGreaterYOneRegularLeftAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hb hρ hNoise u v
local notation "Kᵣ" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n)
  Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ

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

local notation "Aᵣ" => reflectedDrivers A
local notation "hAᵣ" => reflectedDrivers_brownian A hA
local notation "hAaᵣ" => reflectedDrivers_adapted A ℱA hAa
local notation "hindAᵣ" => reflectedDrivers_indep A ℱA hindA

private theorem reflected_opposite_N' (hN : scalarFellerUpperN a b I c k q₀.val = ⊤) :
    scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (reflectedScalarStart q₀).val = ⊤ := by
  change scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (-q₀.val) = ⊤
  rwa [scalarFellerLowerN_reflectSpace]

include W in
private theorem reflected_left_side (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) : ∀ z ∈ Iᵣ, z < -wall := by
  intro z hz
  exact neg_neg z ▸ neg_lt_neg (W.strict_side_of_mem R.ordConnected D.endpoint_outside hz)

private theorem reflected_wall_mem_closure (hWall : wall ∈ closure I) : -wall ∈ closure Iᵣ := by
  have hm : MapsTo (fun z : ℝ => -z) I Iᵣ := fun z hz => by simpa only [mem_preimage,neg_neg] using hz
  exact hm.closure continuous_neg hWall

variable {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (C : Construction A hA ℱA hAa hindA (a := a) (b := b) (d := d) (I := I) (wall := wall) (x := x) (y := y))

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN hNullA hCross hJoint hInd in
/-- On every earlier-filtration event the actual left reflected source
process has the Borel block conditional transition at elapsed time. -/
theorem absorbingLeft_source_killedLawOn_eq_bind {s t : ℝ≥0} (hst : s < t)
    (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    C.killedLawOn S t = (C.killedLawOn S s).bind (K (t-s)) := by
  have hR := absorbingRight_source_killedLawOn_eq_bind
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ (reflected_opposite_N' q₀ hN)
    Aᵣ hAᵣ ℱA hAaᵣ hindAᵣ hNullA (reflected_left_side (W := W) R D)
    (reflectedDrivers_cross A hCross) (reflectedDrivers_joint A ℱA hJoint)
    (reflectedDrivers_indep_rows A hInd) C hst S hS
  have hK := actualGreaterYOneRegularLeftAmbientBlockKernel_eq_transport (n := n)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN (t-s)
  calc
    _ = (C.upper.killedLawOn S t).map e := C.killedLawOn_eq_map S t
    _ = ((C.upper.killedLawOn S s).bind (Kᵣ (t-s))).map e :=
      congrArg (fun μ : Measure (Idx → ℝ) => μ.map e) hR
    _ = ((C.upper.killedLawOn S s).map e).bind (transportKernel e (Kᵣ (t-s))) := by
      simpa only [greaterYReverseMeasurableEquiv_symm] using
        map_bind_transportKernel (greaterYReverseMeasurableEquiv n) (Kᵣ (t-s)) (C.upper.killedLawOn S s)
    _ = _ := by rw [← hK, ← C.killedLawOn_eq_map S s]

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN hNullA hCross hJoint hInd in
/-- The left construction has the literal determinant as its killed law
from every fixed legal start, with a Dirac law at zero. -/
theorem absorbingLeft_source_killedLaw_eq_ambientBlockKernel (t : ℝ≥0) :
    C.killedLawOn univ t = K t (Sum.elim x y) := by
  have hR := absorbingRight_source_killedLaw_eq_ambientBlockKernel
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ (reflected_opposite_N' q₀ hN)
    Aᵣ hAᵣ ℱA hAaᵣ hindAᵣ hNullA (reflected_left_side (W := W) R D)
    (reflectedDrivers_cross A hCross) (reflectedDrivers_joint A ℱA hJoint)
    (reflectedDrivers_indep_rows A hInd) C t
  have hK := actualGreaterYOneRegularLeftAmbientBlockKernel_eq_transport (n := n)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t
  have hStart : Sum.elim (reverseNegateCoordinates Fin.revPerm x) (reverseNegateCoordinates Fin.revPerm y) =
      e (Sum.elim x y) := by
    funext i
    cases i <;> rfl
  rw [hStart] at hR
  calc
    _ = (C.upper.killedLawOn univ t).map e := C.killedLawOn_eq_map univ t
    _ = (Kᵣ t (e (Sum.elim x y))).map e := congrArg (fun μ : Measure (Idx → ℝ) => μ.map e) hR
    _ = transportKernel e (Kᵣ t) (Sum.elim x y) := by
      rw [transportKernel_apply,greaterYReverseMeasurableEquiv_symm]
    _ = _ := congrArg (fun κ : Kernel (Idx → ℝ) (Idx → ℝ) => κ (Sum.elim x y)) hK.symm

omit C Xᵣ Yᵣ Gᵣ uᵣ vᵣ in
include D hd q₀ huv hN hNullA hCross hJoint hInd in
/-- Every legal fixed left start admits the original-driver construction
and the fixed and earlier-event literal Borel kernel laws. The auxiliary
right scalar families are produced from the same original assumptions. -/
theorem exists_absorbingLeft_source_killedLaws (hWall : wall ∈ closure I)
    (Lb : ℝ≥0) (hbb : LipschitzOnWith Lb b I) {w : Idx → ℝ} (hw : w ∈ Live) :
    ∃ F : Construction A hA ℱA hAa hindA (a := a) (b := b) (d := d) (I := I) (wall := wall)
        (x := fun i => w (.inl i)) (y := fun j => w (.inr j)),
      (∀ t : ℝ≥0, F.killedLawOn univ t = K t w) ∧
      ∀ ⦃s t : ℝ≥0⦄, s < t → ∀ S : Set Ξ, MeasurableSet[ℱA s] S →
        F.killedLawOn S t = (F.killedLawOn S s).bind (K (t-s)) := by
  let nB := hB.neg
  let nBa := fun t => (hBa t).neg
  let nInd := indep_brownianIncrement_neg ℱ hind
  have hCompleteness : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N :=
    fun N _ => hNull N
  obtain ⟨Xref⟩ := exists_lifetimeScalarKernelFamily_of_regular nB ℱ nBa nInd hCompleteness
    R.reflectSpace hcᵣ E.reflectSpace
  obtain ⟨Gref⟩ := exists_lifetimeScalarKernelFamily_of_regular nB ℱ nBa nInd hCompleteness
    R'.reflectSpace.dual hcᵣ E.reflectSpace
  obtain ⟨Yref⟩ := exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W.reflectSpace)
    (hB := nB) (hBa := nBa) (hind := nInd) hNull R'.reflectSpace Dᵣ' L hbᵣ hρ hNoiseᵣ
    (reflected_wall_mem_closure hWall) (reflected_left_side (W := W) R D)
  let uref := reflectedScalarStart v
  let vref := reflectedScalarStart u
  have hAOrd : uref.val < vref.val := neg_lt_neg huv
  let x (i : Fin n) := w (.inl i)
  let y (j : Fin (n+1)) := w (.inr j)
  let wref := Sum.elim (reverseNegateCoordinates Fin.revPerm x) (reverseNegateCoordinates Fin.revPerm y)
  have hwref_eq : wref = e w := by
    funext i
    cases i <;> rfl
  have hwref : wref ∈ Liveᵣ := by
    rw [hwref_eq]
    exact (greaterYReverseMeasurableEquiv_mem_live_iff w).mpr hw
  obtain ⟨F,_,_⟩ := exists_absorbingRight_source_killedLaws
    Xref Yref Gref R.reflectSpace R'.reflectSpace Dᵣ Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uref vref hAOrd (reflected_opposite_N' q₀ hN)
    Aᵣ hAᵣ ℱA hAaᵣ hindAᵣ hNullA (reflected_left_side (W := W) R D)
    (reflectedDrivers_cross A hCross) (reflectedDrivers_joint A ℱA hJoint)
    (reflectedDrivers_indep_rows A hInd) (reflected_wall_mem_closure hWall) Lb
    (lipschitzOnWith_reflectSpace hbb) hwref
  let Cleft : Construction A hA ℱA hAa hindA (a := a) (b := b) (d := d) (I := I) (wall := wall)
      (x := x) (y := y) := F
  refine ⟨Cleft,?_,?_⟩
  · intro t
    have h := absorbingLeft_source_killedLaw_eq_ambientBlockKernel
      X Y G Xref Yref Gref R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv
      uref vref hAOrd hN A hA ℱA hAa hindA hNullA hCross hJoint hInd (x := x) (y := y) Cleft t
    have hw' : Sum.elim (fun i : Fin n => w (.inl i)) (fun j : Fin (n+1) => w (.inr j)) = w := by
      funext i
      cases i <;> rfl
    rwa [hw'] at h
  · intro s t hst S hS
    exact absorbingLeft_source_killedLawOn_eq_bind X Y G Xref Yref Gref R R' D D' hd hNull hc hk L hb hρ hNoise
      q₀ u v huv uref vref hAOrd hN A hA ℱA hAa hindA hNullA hCross hJoint hInd (x := x) (y := y) Cleft hst S hS

end InterlacingDiffusions.Stochastic.ScalarStartLaw
