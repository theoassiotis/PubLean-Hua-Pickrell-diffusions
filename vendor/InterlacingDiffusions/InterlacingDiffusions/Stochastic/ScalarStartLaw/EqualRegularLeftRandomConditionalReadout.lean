module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftKilledRandomProductBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftConditionalFromIncrements
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftInteriorSemigroup
public import InterlacingDiffusions.Kernel.FixedTimeKilledCarrierTransition

/-! Random-start conditional kernel on the actual absorbing-left stage. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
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

local notation "Q₀" => absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ' ℱY : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ' s) P}
  {hYL : ∀ i, StronglyAdapted ℱY (YB i)}
  {hindL : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱY s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ' s) P}
  {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ') (hYBa := hYBa)
    (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)


local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "τ" => C.jointLifetime

local notation "ranks" => equalFlowRankEquiv (n+1)
local notation "O" => rankedInteriorTerminal ranks I
local notation "Live" => absorbingLeftEqualLiveCarrier (n+1) I wall
local notation "K" => absorbingLeftEqualAmbientSemigroupKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Ki" => actualAbsorbingLeftEqualInteriorKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Icar" => interlacingLiveSet
  {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2} I I

theorem absorbingLeft_randomStage_mem_before_lifetime
    (Glued : RandomStageSequence.Glued C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → C.blockPath t ω ∈ Live := by
  filter_upwards [Glued.block_paths] with ω hPatch t ht
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp ht
  rw [← hPatch j t hj.le]
  refine ⟨(S j).interlaces ω hj.le,(S j).lower_strict ω hj.le,fun i => ?_⟩
  have hs := ((S j).trace_mem t ω t (le_min le_rfl hj.le)).2
  have hI := mem_univ_pi.mp hs i
  change ((S j).blockEquation t i).path t ω ∈ Icc wall (C.charts.inner.cutoff j) at hI
  rw [(S j).blockEquation_path] at hI
  exact C.charts.inner.chart_subset_state j hI

include D hd q₀ huv in
/-- Conditional on any earlier event of the original joint filtration,
the random-start absorbing-left stage has the literal source kernel. -/
theorem absorbingLeft_equal_random_killedEventLaw_eq_bind [P.IsComplete]
    (Glued : RandomStageSequence.Glued C)
    (U : LifetimeScalarKernelFamily a d E hB ℱ hBa hind)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hcross : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (hStrict : ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → C.blockPath t ω ∈ O)
    (s t : ℝ≥0) (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) :
    let At (p : ℝ≥0) := {ω : Ω | (p : WithTop ℝ≥0) < τ ω}
    (P.restrict (A₀ ∩ At t)).map (C.blockPath t) =
      ((P.restrict (A₀ ∩ At s)).map (C.blockPath s)).bind (K (t-s)) := by
  have hAdd := absorbingLeftEqualAmbientSemigroupKernel_add
    (hYB := hYB) (hYBa := hYBa) (hindY := hindY) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb hNull' hPaths hcross hjoint hInd
  have hRows (r : ℝ≥0) (hr : 0 < r) (w : ι → ℝ) :=
    absorbingLeftEqualAmbientBlockKernel_subprobability X Y G R R' D D' hd hNull hc hk L hbd
      hρ hNoise q₀ u v huv (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
      (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      hSigma Lb hb hNull' hPaths hcross hjoint hInd hr w
  apply absorbingLeft_equal_killedEventLaw_eq_bind_of_product_increments X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv U hSigma hAdd
    (fun r hr w => (hRows r hr w).1) (fun r hr w hw => (hRows r hr w).2 hw)
    C.blockPath τ C.blockPath_adapted C.jointLifetime_isStoppingTime
    (fun r => (absorbingLeft_randomStage_mem_before_lifetime C Glued).mono fun _ h => h r)
    hStrict s t hst A₀ hA₀
  intro l r hlr hJ f f' hf hfD hfC hl hr θ hθ
  exact (absorbingLeft_equal_random_killed_productBlock_setIntegral_increment_zero
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv C Glued U hSigma hcross hjoint
    hlr hJ f f' hf hfD hfC hl hr θ s t hst.le hθ A₀ hA₀).2

include D hd q₀ huv in
/-- Read the same earlier-event transition on the interior observation
carrier while leaving the original continuous physical path in place. -/
theorem absorbingLeft_equal_random_killedCarrier_eq_bind
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (z₀ : Icar) (s t : ℝ≥0) (A₀ : Set Ω)
    (hLive : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, (r : WithTop ℝ≥0) < τ ω → C.observation r ω ∈ Icar)
    (hAmbient : let At (p : ℝ≥0) := {ω : Ω | (p : WithTop ℝ≥0) < τ ω}
      (P.restrict (A₀ ∩ At t)).map (C.blockPath t) =
        ((P.restrict (A₀ ∩ At s)).map (C.blockPath s)).bind (K (t-s))) :
    nnrealKilledCarrierMeasure (P.restrict A₀) z₀ C.observation τ t =
      (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ C.observation τ s).bind (Ki (t-s)) := by
  have hS : MeasurableSet (Icar : Set ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ))) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι => ℝ)).symm
  have hEmb : MeasurableEmbedding (fun z : Icar => e z.val) :=
    e.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe hS)
  have hAt (r : ℝ≥0) : MeasurableSet {ω | (r : WithTop ℝ≥0) < τ ω} :=
    ℱ'.le r _ (C.jointLifetime_isStoppingTime.measurableSet_gt r)
  apply nnrealKilledCarrierMeasure_bind_of_ambient (P.restrict A₀) hS z₀ C.observation τ e
    e.measurable hEmb s t (Ki (t-s)) (K (t-s))
    (fun r => ((C.observation_adapted r).mono (ℱ'.le r)).measurable) hAt
    (fun r => ae_restrict_of_ae (hLive r))
    (map_sum_actualAbsorbingLeftEqualInteriorKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hSigma (t-s))
  have he (r : ℝ≥0) : (e ∘ C.observation r) = C.blockPath r :=
    funext fun ω => (C.blockPath_eq_observation r ω).symm
  rw [he t,he s,Measure.restrict_restrict (hAt t),Measure.restrict_restrict (hAt s),
    inter_comm _ A₀, inter_comm _ A₀]
  exact hAmbient

end InterlacingDiffusions.Stochastic.ScalarStartLaw
