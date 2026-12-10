module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomConditionalReadout
public import InterlacingDiffusions.Stochastic.RandomInitialFixedTimeDoobHorizons

/-! The actual absorbing-left SDER on the independent completed
strict-fibre product, ready for the lower-input finite-horizon changes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P₀}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  {n : ℕ}
  (B₀ : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB₀ : ∀ i, IsBrownianReal (B₀ i) P) (hB₀m : ∀ i t, Measurable (B₀ i t))
  (hB₀i : iIndepFun (fun i ω t => B₀ i t ω) P)
  (x : interiorStrictChamber I (n+1)) (μ : Measure (StrictEqualInitialFibre x)) [IsProbabilityMeasure μ]

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => (μ.prod P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B₀ hB₀m)
local notation "ℱl" => initialProductCompleteFiltration μ P
  (driverVectorNaturalFiltration (B₀ ∘ Sum.inr) (fun i => hB₀m (.inr i)))
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "Icar" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} I I
local notation "Ki" => actualAbsorbingLeftEqualInteriorKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "w" => InterlacingWallIndices.equal (n+1)

include D hd q₀ huv hB₀ hB₀i in
/-- Construct the absorbing-left equal-size random SDER on the same
completed independent product used by the lower Doob changes. The physical
path and its deterministic-time strict interior observations are both read
from the actual glued coordinates. -/
theorem exists_absorbingLeftEqualProductFixedTimeKernelBasis
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) :
    let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    ∃ C : ReflectedFixedTimeKernelBasis Pj ℱj ℱl
      (fun i t (ω : Ξ) => B₀ (.inl i) t ω.2) a b
      (oneWallLowerContactGap w true wall) (oneWallUpperContactGap w true wall)
      x.val (fun ω => ω.1.lowerState) Ki,
      (∀ᵐ ω ∂Pj, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω →
        C.observation t ω ∈ interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2}
          (insert wall I) (insert wall I)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < C.lifetime ω →
        (C.observation t ω).1 ∈ interiorStrictChamber I (n+1)) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let C (i : ι) (t : ℝ≥0) (ω : Ξ) := B₀ i t ω.2
  let BL := B₀ ∘ Sum.inr
  let hBLm : ∀ i t, Measurable (BL i t) := fun i => hB₀m (.inr i)
  have hLe : ℱl ≤ ℱj := initialProductComplete_driverFiltration_precomp_le μ P B₀ hB₀m Sum.inr
  obtain ⟨hC,hCa,hInd,hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ P B₀
    hB₀ hB₀m hB₀i
  obtain ⟨_,hLCa,hLInd,_,_⟩ := initialProductComplete_driverVector_contract μ P BL
    (fun i => hB₀ (.inr i)) hBLm (hB₀i.precomp Sum.inr_injective)
  have hNullJ (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hNullL (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱl 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  let XB (i : Fin (n+1)) := C (.inl i)
  let YB (i : Fin (n+1)) := C (.inr i)
  have hPaths : iIndepFun (fun i ω t => C i t ω) Pj :=
    initialProductComplete_iIndepFun_paths μ P B₀ hB₀m hB₀i
  have hPathsY : iIndepFun (fun i ω t => YB i t ω) Pj := hPaths.precomp Sum.inr_injective
  have hPathInd (i j : Fin (n+1)) : IndepFun (fun ω t => XB i t ω) (fun ω t => YB j t ω) Pj :=
    hPaths.indepFun Sum.inl_ne_inr
  have hEq (i : ι) : Sum.elim XB YB i = C i := by cases i <;> rfl
  have hCross' (i j : ι) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) :
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) Pj := by
    simpa only [hEq] using hCross i j hij s t hst
  have hJoint' (i j : ι) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱj s) Pj := by
    simpa only [hEq] using hJoint i j hij s t hst
  have hWall : wall ∈ closure I := OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W)
  have hSide (z : ℝ) (hz : z ∈ I) : wall < z := W.strict_side_of_mem R.ordConnected D.endpoint_outside hz
  obtain ⟨A,hA⟩ := exists_absorbingLeft_randomGluedStage_of_dual (P := Pj)
    (YB := YB) (hYB := fun i => hC (.inr i)) (hYBa := fun i => hCa (.inr i))
    (hindY := fun i => hInd (.inr i)) (hYL := hLCa) (hindL := hLInd)
    (XB := XB) (hXB := fun i => hC (.inl i)) (hXBa := fun i => hCa (.inl i))
    (hindX := fun i => hInd (.inl i)) (x := x.val) (y := fun ω => ω.1.lowerState)
    R R' D D' hc hk q₀.property hSigma hWall hSide Lb L hb hbd hρ hNoise hLe hNullJ hNullL
    (fun i => mem_insert_of_mem wall (x.property.2 i))
    (fun ω i => mem_insert_of_mem wall (ω.1.lower_mem_interval i))
    (StrictEqualInitialFibre.lowerState_measurable.comp
      (initialProductCompleteFiltration_initial_measurable μ P _)).stronglyMeasurable
    (fun ω => ω.1.strictMono) (fun ω => ω.1.interlaces)
  obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) R' hc E
  let r := equalFlowRankEquiv (n+1)
  have hStrict (t : ℝ≥0) (ht : 0 < t) :
      ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < A.jointLifetime ω → A.blockPath t ω ∈ rankedInteriorTerminal r I :=
    hA.fixedTime_rankedInterior (C := A) R D R' D' hPathInd ht
  have hPhys (ω : Ξ) := A.observation_initial ω
  have hLive (t : ℝ≥0) : ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < A.jointLifetime ω → A.observation t ω ∈ Icar := by
    rcases eq_zero_or_pos t with rfl | ht
    · refine Eventually.of_forall (fun ω _ => ?_)
      rw [hPhys]
      exact ⟨ω.1.interlaces,ω.1.strictMono,x.property.2,ω.1.lower_mem_interval⟩
    · filter_upwards [hA.live_mem (C := A),hStrict t ht] with ω hWeak hRank hL
      have hI (i : ι) : A.blockPath t ω i ∈ I := rankedInteriorTerminal_mem_coordinates r (hRank hL) i
      exact ⟨(hWeak t hL).1,(hWeak t hL).2.1,fun i => hI (.inl i),fun i => hI (.inr i)⟩
  have hKill (z₀ : Icar) (s t : ℝ≥0) (hst : s < t) (S : Set Ξ) (hS : MeasurableSet[ℱj s] S) :=
    absorbingLeft_equal_random_killedCarrier_eq_bind X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv A hSigma z₀ s t S hLive
      (absorbingLeft_equal_random_killedEventLaw_eq_bind X Y G R R' D D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv A hA U hSigma Lb hb (fun N _ => hNullJ N)
        hPathsY hCross' hJoint' hPathInd hStrict s t hst S hS)
  let basis : ReflectedFixedTimeKernelBasis Pj ℱj ℱl XB a b
      (oneWallLowerContactGap w true wall) (oneWallUpperContactGap w true wall)
      x.val (fun ω => ω.1.lowerState) Ki := {
    observation := A.observation
    lowerPush := A.upperLowerPush
    upperPush := A.upperUpperPush
    lifetime := A.jointLifetime
    lowerLifetime := A.lowerLifetime
    initial := A.observation_initial
    adapted := A.observation_adapted
    lower_adapted := A.observation_lower_adapted
    lowerPush_adapted := A.upper_pushes_adapted.1
    upperPush_adapted := A.upper_pushes_adapted.2
    lifetime_isStoppingTime := A.jointLifetime_isStoppingTime
    lowerLifetime_isStoppingTime := A.lowerLifetime_isStoppingTime
    lifetime_eq_lower := hA.lifetime_eq_lowerLifetime (C := A)
    lifetime_pos := Eventually.of_forall A.jointLifetime_pos
    continuous_live := hA.observation_continuousAt (C := A)
    regulator_continuous_live := hA.regulators_continuousOn (C := A)
    fixedTime_live := hLive
    killed := hKill
    reflected := by
      intro Q _ hBQ hBaQ hindQ hac T hSurvive
      exact ⟨hA.reflectedContactHorizon (C := A) Q hBQ hindQ hac T hSurvive,rfl,rfl⟩ }
  refine ⟨basis,?_,?_⟩
  · filter_upwards [hA.live_mem (C := A)] with ω h t ht
    exact ⟨(h t ht).1,(h t ht).2.1,fun i => (h t ht).2.2 (.inl i),fun i => (h t ht).2.2 (.inr i)⟩
  intro t
  rcases eq_zero_or_pos t with rfl | ht
  · exact Eventually.of_forall fun ω _ => by rw [show basis.observation 0 ω = (x.val,ω.1.lowerState) from hPhys ω]; exact x.property
  filter_upwards [hA.live_mem (C := A),hStrict t ht] with ω hWeak hRank hL
  have hR := hRank hL
  have hXY := (hWeak t hL).1
  change equalInterlaces (A.observation t ω).1 (A.observation t ω).2 at hXY
  refine ⟨?_,fun i => rankedInteriorTerminal_mem_coordinates r hR (.inl i)⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  apply lt_of_le_of_ne ((hXY.2 i.castSucc i.succ rfl).trans (hXY.1 i.succ))
  intro he
  change A.blockPath t ω (.inl i.castSucc) = A.blockPath t ω (.inl i.succ) at he
  have hEq : (A.blockPath t ω ∘ r) (r.symm (.inl i.castSucc)) =
      (A.blockPath t ω ∘ r) (r.symm (.inl i.succ)) := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he
  exact (ne_of_lt i.castSucc_lt_succ) (Sum.inl.inj (r.symm.injective (hR.1.injective hEq)))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
