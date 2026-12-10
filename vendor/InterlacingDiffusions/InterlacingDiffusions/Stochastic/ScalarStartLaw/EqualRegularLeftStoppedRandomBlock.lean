module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomStageReadout
public import InterlacingDiffusions.Kernel.FlowBlockPositivity

/-! The actual determinant martingale on the compact equal-size stage
with the primal left absorbing wall. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage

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
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "Q₀" => absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ' : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ' s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ' s) P}
  {yCut xCut outer : ℝ} {T : ℝ≥0} {x : Fin (n+1) → ℝ}
  {y : Ω → Fin (n+1) → ℝ} {gaps : RandomStageGaps ℱ' y} {j : ℕ}
  (S : RandomCompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ') (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) (fun x => Real.sqrt (2*a x)) b d wall yCut xCut outer T x y gaps j)


include D hd q₀ huv hEnd in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Starting from the random-start equal-size compact stage, the signed block
has zero increment on each earlier filtration event. Both levels use
their source coefficients and the cutoff is the stage's actual clock. -/
theorem absorbingLeft_equal_randomCompactStage_product_block_setIntegral_increment_zero
    (hcross : ∀ i j : Fin (n+1) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : Fin (n+1) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure ((Fin (n+1) ⊕ Fin (n+1)) → ℝ))
    (hμ : μ ≤ volume.restrict (blockTerminalBox (n+1) (n+1) KX KY))
    (f : ((Fin (n+1) ⊕ Fin (n+1)) → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) {chart : ℕ} (hChart : xCut ≤ W.cutoff chart)
    (s t : ℝ≥0) (hst : s ≤ t) (hθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) :
    let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
      flowRankShift equalFlowRank (.inl i) (.inr j)
    let Q (r : ℝ) := Q₀ μ rank f (θ-r)
    let ρ (r : ℝ≥0) (ω : Ω) := min r (S.cutoff ω)
    let Δ (ω : Ω) := Q (ρ t ω) (S.blockPath (ρ t ω) ω) -
      Q (ρ s ω) (S.blockPath (ρ s ω) ω)
    Integrable Δ P ∧ (∫ ω in A₀, Δ ω ∂P) = 0 := by
  let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
    flowRankShift equalFlowRank (.inl i) (.inr j)
  have hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime S.sensor T ω) ≤ min t (S.cutoff ω) :=
    Eventually.of_forall fun ω => by rw [← S.cutoff_eq_closedExit]
  have hm := absorbingLeft_reflectedPrefix_product_block_closed_exit_setIntegral_increment_zero
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
    (stageBrownian (XB := XB) (YB := YB))
    (stageBrownian_isBrownian (hXB := hXB) (hYB := hYB)) ℱ'
    (stageBrownian_adapted (hXBa := hXBa) (hYBa := hYBa))
    (stageBrownian_increment (hindX := hindX) (hindY := hindY)) hcross hjoint (S.blockEquation t)
    hKX hKXI hKY hKYI μ hμ rank f hf θ chart (CompactStage.traceBox (n := n) wall xCut t)
    (CompactStage.traceBox_compact (n := n) (wall := wall) (xCut := xCut) t)
    (CompactStage.traceBox_geometry wall xCut _ t θ hθ hChart)
    (Eventually.of_forall (S.trace_mem t))
    (Eventually.of_forall (S.upper_contact_actual_rank t))
    (Eventually.of_forall (S.lower_contact_physical t))
    S.sensor S.sensor_adapted (Eventually.of_forall S.sensor_continuous) T s t hst hcut A₀ hA₀
  simpa only [← S.cutoff_eq_closedExit,S.blockEquation_path] using hm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
