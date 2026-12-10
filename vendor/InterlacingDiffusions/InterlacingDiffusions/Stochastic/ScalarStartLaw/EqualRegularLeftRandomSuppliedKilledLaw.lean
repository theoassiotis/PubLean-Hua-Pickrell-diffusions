module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomSuppliedKilledComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomConditionalReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedKilledLawTransfer

/-! Conditional source transitions of any supplied absorbing-left equal-size
system, using its actual original killed observations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2300000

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
  (hNoise : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
    (Real.sqrt (a p)-Real.sqrt (a q))^2 ≤ ρ |p-q|)
  (q₀ u v : I) (huv : u.val < v.val)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {n : ℕ} {ℱ' : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ' s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ' s) P}
  (x : interiorStrictChamber I (n+1)) (fibre : Ω → StrictEqualInitialFibre x)

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "K" => absorbingLeftEqualAmbientSemigroupKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Ki" => actualAbsorbingLeftEqualInteriorKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Icar" => interlacingLiveSet
  {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2} I I

variable (S : SuppliedAbsorbingLeftEqualPredeathSystem P ℱ' XB YB hXB hYB hXBa hYBa hindX hindY
    a b d I wall x.val (fun ω => (fibre ω).lowerState))
  (hFibre : Measurable[ℱ' 0] fibre)
  (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hNull' : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ' 0] N)
  (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
  (hCross : ∀ i j : Fin (n+1) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
      (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
  (hJoint : ∀ i j : Fin (n+1) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
        (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
  (hInd : ∀ i j, IndepFun (fun ω t => XB i t ω) (fun ω t => YB j t ω) P)

include D hd q₀ huv hFibre hSigma Lb hb hNull' hPaths hCross hJoint hInd in
/-- Conditional killed transitions, both in the ambient block coordinates
and on the interior observation carrier, for the original supplied paths. -/
theorem suppliedAbsorbingLeftEqual_killed_eq_bind
    (s t : ℝ≥0) (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) :
    ((P.restrict (A₀ ∩ {ω : Ω | (t : WithTop ℝ≥0) < S.lifetime ω})).map (S.blockPath t) =
      ((P.restrict (A₀ ∩ {ω : Ω | (s : WithTop ℝ≥0) < S.lifetime ω})).map (S.blockPath s)).bind (K (t-s))) ∧
      (∀ z₀ : Icar, nnrealKilledCarrierMeasure (P.restrict A₀) z₀ S.observation S.lifetime t =
        (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ S.observation S.lifetime s).bind (Ki (t-s))) := by
  have hWall : wall ∈ closure I := OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W)
  have hSide (z : ℝ) (hz : z ∈ I) : wall < z := W.strict_side_of_mem R.ordConnected D.endpoint_outside hz
  obtain ⟨C,Cglue⟩ := exists_absorbingLeft_randomGluedStage_of_dual
    (P := P) (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
    (hYL := hYBa) (hindL := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa)
    (hindX := hindX) (x := x.val) (y := fun ω => (fibre ω).lowerState)
    R R' D D' hc hk q₀.property hSigma hWall hSide Lb L hb hbd hρ hNoise le_rfl hNull' hNull'
    (fun i => mem_insert_of_mem wall (x.property.2 i))
    (fun ω i => mem_insert_of_mem wall ((fibre ω).lower_mem_interval i))
    (StrictEqualInitialFibre.lowerState_measurable.comp hFibre).stronglyMeasurable
    (fun ω => (fibre ω).strictMono) (fun ω => (fibre ω).interlaces)
  obtain ⟨hLife,hPath⟩ := S.eq_reference_before_lifetime C Cglue R R' D D' Lb L hb hbd hρ hNoise
    (fun N _ => hNull' N)
  obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ => hNull N) R' hc E
  let r := equalFlowRankEquiv (n+1)
  have hStrict (p : ℝ≥0) (hp : 0 < p) :
      ∀ᵐ ω ∂P, (p : WithTop ℝ≥0) < C.jointLifetime ω → C.blockPath p ω ∈ rankedInteriorTerminal r I :=
    Cglue.fixedTime_rankedInterior (C := C) R D R' D' hInd hp
  have hAmbient := absorbingLeft_equal_random_killedEventLaw_eq_bind X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv C Cglue U hSigma Lb hb (fun N _ => hNull' N)
    hPaths hCross hJoint hInd hStrict s t hst A₀ hA₀
  let Alive (p : ℝ≥0) := {ω : Ω | (p : WithTop ℝ≥0) < C.jointLifetime ω}
  have hAlive (p : ℝ≥0) : MeasurableSet (Alive p) :=
    ℱ'.le p _ (C.jointLifetime_isStoppingTime.measurableSet_gt p)
  have hMaps (p : ℝ≥0) :
      (P.restrict (A₀ ∩ {ω | (p : WithTop ℝ≥0) < S.lifetime ω})).map (S.blockPath p) =
        (P.restrict (A₀ ∩ Alive p)).map (C.blockPath p) := by
    have hSet : A₀ ∩ {ω | (p : WithTop ℝ≥0) < S.lifetime ω} =ᵐ[P] A₀ ∩ Alive p := by
      filter_upwards [hLife] with ω hl
      simp only [mem_inter_iff, mem_ofPred_eq, Alive, hl]
    rw [Measure.restrict_congr_set hSet]
    apply Measure.map_congr
    filter_upwards [ae_restrict_of_ae hPath,
      ae_restrict_mem ((ℱ'.le s _ hA₀).inter (hAlive p))] with ω hp hMem
    exact (congrArg (fun z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) => Sum.elim z.1 z.2)
      (hp p hMem.2)).trans (C.blockPath_eq_observation p ω).symm
  constructor
  · rw [hMaps s,hMaps t]
    exact hAmbient
  intro z₀
  have hLive (p : ℝ≥0) : ∀ᵐ ω ∂P, (p : WithTop ℝ≥0) < C.jointLifetime ω → C.observation p ω ∈ Icar := by
    rcases eq_zero_or_pos p with rfl | hp
    · refine Eventually.of_forall (fun ω _ => ?_)
      rw [C.observation_initial]
      exact ⟨(fibre ω).interlaces,(fibre ω).strictMono,x.property.2,(fibre ω).lower_mem_interval⟩
    · filter_upwards [Cglue.live_mem (C := C),hStrict p hp] with ω hWeak hRank hL
      have hI (i : ι) : C.blockPath p ω i ∈ I := rankedInteriorTerminal_mem_coordinates r (hRank hL) i
      exact ⟨(hWeak p hL).1,(hWeak p hL).2.1,fun i => hI (.inl i),fun i => hI (.inr i)⟩
  rw [nnrealKilledCarrierMeasure_congr_live z₀ hLife hPath A₀ t (by simpa only [Real.toNNReal_coe] using hAlive t),
    nnrealKilledCarrierMeasure_congr_live z₀ hLife hPath A₀ s (by simpa only [Real.toNNReal_coe] using hAlive s)]
  exact absorbingLeft_equal_random_killedCarrier_eq_bind X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
    q₀ u v huv C hSigma z₀ s t A₀ hLive hAmbient

end InterlacingDiffusions.Stochastic.ScalarStartLaw
