module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedCompactStage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedStoppedBlock
public import InterlacingDiffusions.Kernel.FlowBlockPositivity

/-! Signed determinant increments along the actual finite mixed
coordinate stage, with the literal equal-size rank. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P₀) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind A)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "mid" => (l+u)/2
local notation "mhat" => scalarScaleDensity a b mid 1
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "M₀" => finiteMixedBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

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

variable {yCut δ : ℝ} {T : ℝ≥0} {x y : Fin (n+1) → ℝ}
  (S : EqualFiniteMixedStage.CompactStage (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun x => Real.sqrt (2*a x)) b A.dualDrift l u yCut δ T x y)

include F in
/-- On the actual finite mixed stage the signed equal-size block has
zero stopped increment on each earlier filtration event. -/
theorem finiteMixed_equal_compactStage_product_block_setIntegral_increment_zero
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
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hθ : (t : ℝ) < θ)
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
  have hm := F.finiteMixed_reflectedPrefix_product_block_closed_exit_setIntegral_increment_zero
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    (stageBrownian (XB := XB) (YB := YB))
    (stageBrownian_isBrownian (hXB := hXB) (hYB := hYB)) ℱ'
    (stageBrownian_adapted (hXBa := hXBa) (hYBa := hYBa))
    (stageBrownian_increment (hindX := hindX) (hindY := hindY)) hcross hjoint (S.blockEquation t)
    hKX hKXI hKY hKYI μ hμ rank f hf θ (CompactStage.traceBox (n := n) l u yCut t)
    (CompactStage.traceBox_compact (n := n) (l := l) (u := u) (yCut := yCut) t)
    (CompactStage.traceBox_geometry l u yCut t θ hθ S.cutoff_lt_upperWall)
    (Eventually.of_forall (S.trace_mem t))
    (Eventually.of_forall (S.upper_contact_actual_rank_or_right t))
    (Eventually.of_forall (S.lower_contact_physical t))
    S.sensor S.sensor_adapted (Eventually.of_forall S.sensor_continuous) T s t hst hcut A₀ hA₀
  simpa only [← S.cutoff_eq_closedExit,S.blockEquation_path] using hm

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
