module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedStageStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedStageCutoffLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBlockBoundary
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedStoppedBlock
public import InterlacingDiffusions.Kernel.FlowBlockPositivity

/-! The actual finite mixed equal-row killed block has zero conditional
increment before the terminal time, with genuine right reflection for X.
The physical lower absorbing hit remains the literal killing event. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 900000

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

variable {c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : EqualFiniteMixedStage.StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun x => Real.sqrt (2*a x)) b A.dualDrift l u c x y)
  (G : StageSequence.LowerPhysicalFamily (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
    (hYBa := hYBa) (hindY := hindY) (y := y) (A.swap Dₗ Dᵤ hlu))

include F G in
/-- The signed actual mixed block has the strict killed increment law
on the original equations when the terminal time is strictly later. -/
theorem finiteMixed_equal_killed_product_block_setIntegral_increment_zero
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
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
    let Q (r : ℝ≥0) := Q₀ μ rank f (θ-r)
    let Δ (ω : Ω) := C.killedTest Q t ω - C.killedTest Q s ω
    Integrable Δ P ∧ (∫ ω in A₀, Δ ω ∂P) = 0 := by
  let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
    flowRankShift equalFlowRank (.inl i) (.inr j)
  let Q (r : ℝ≥0) := Q₀ μ rank f (θ-r)
  let S := A.swap Dₗ Dᵤ hlu
  let D := StageSequence.observationBox (n := n) l u t
  let φ (q : ℝ≥0 × ((Fin (n+1) ⊕ Fin (n+1)) → ℝ)) := (θ - (q.1 : ℝ),q.2)
  have hφ : Continuous φ :=
    (continuous_const.sub (NNReal.continuous_coe.comp continuous_fst)).prodMk continuous_snd
  have hpos (q : ℝ≥0 × ((Fin (n+1) ⊕ Fin (n+1)) → ℝ)) (hq : q ∈ D) :
      0 < θ - (q.1 : ℝ) := sub_pos.mpr ((NNReal.coe_le_coe.mpr hq.1.2).trans_lt hθ)
  have hMap : MapsTo φ D (Ioi (0:ℝ) ×ˢ (univ.pi fun _ : Fin (n+1) ⊕ Fin (n+1) => J)) :=
    fun q hq => ⟨hpos q hq,hq.2⟩
  have hQ : ContinuousOn (Function.uncurry Q) D := by
    change ContinuousOn (fun q : ℝ≥0 × ((Fin (n+1) ⊕ Fin (n+1)) → ℝ) =>
      Q₀ μ rank f (θ-(q.1 : ℝ)) q.2) D
    have h := finiteMixedProductBlockTest_continuousOn X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
      hρ hNoise X₀ hKX hKXI hKY hKYI μ hμ rank f hf
    exact (h.comp hφ.continuousOn hMap).congr (fun _ _ => rfl)
  have hZero (q) (hq : q ∈ D)
      (hDead : (¬ Function.Injective (fun k : Fin (n+1) => q.2 (.inr k))) ∨
        ∃ k : Fin (n+1), q.2 (.inr k) = u) : Function.uncurry Q q = 0 :=
    finiteMixedProductBlockTest_eq_zero_of_lower_death X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      μ rank f (hpos q hq) q.2 hDead
  have hMean (j : ℕ) : Integrable (fun ω => C.cutoffTest Q t j ω-C.cutoffTest Q s j ω) P ∧
      (∫ ω in A₀, C.cutoffTest Q t j ω-C.cutoffTest Q s j ω ∂P) = 0 := by
    have h := F.finiteMixed_equal_compactStage_product_block_setIntegral_increment_zero
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      (C.stages j) hcross hjoint hKX hKXI hKY hKYI μ hμ f hf θ s t hst hθ A₀ hA₀
    exact h
  exact C.killedTest_setIntegral_increment_zero S G (C.glued_of_bcPlus R hlu Dₗ Dᵤ L hb) hlu
    hNull' Q s t hst A₀ hQ hZero hMean

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
