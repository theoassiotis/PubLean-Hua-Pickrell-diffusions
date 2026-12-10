module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomCutoffLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedStageStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBlockBoundary

/-! Positive-delay mixed determinant increments on the actual random
start, including the physical lower-death cutoff limit on earlier events. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2600000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
open InterlacingDiffusions.Stochastic.EqualFiniteMixedStage.StageSequence
  (observationBox observationBox_isCompact)
open InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage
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
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {𝒢 ℱ' : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ' s) P}
  {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ') (YB := YB) (hYB := hYB)
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    a b A.dualDrift l u x y)
  {hYJ : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindYJ : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ' s) P}

local notation "Idx" => Fin (n+1) ⊕ Fin (n+1)
local notation "κ" => C.cutoff

include F hYJ hindYJ in
/-- Signed increment of the actual finite mixed equal block, through a
closed compact random-start stage and on each earlier filtration event. -/
theorem finiteMixed_randomStage_product_block_increment
    (hcross : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox (n+1) (n+1) KX KY))
    (f : (Idx → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) (j : ℕ) :
    let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
      flowRankShift equalFlowRank (.inl i) (.inr j)
    let Q (r : ℝ≥0) := Q₀ μ rank f (θ-r)
    let Δ (ω : Ω) := C.cutoffTest Q t j ω - C.cutoffTest Q s j ω
    Integrable Δ P ∧ (∫ ω in A₀, Δ ω ∂P) = 0 := by
  let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
    flowRankShift equalFlowRank (.inl i) (.inr j)
  let yCut := rightCap C.capBase u j
  let w := CompactStage.traceBox (n := n) l u yCut t
  let S := C.blockEquation (hYJ := hYJ) (hindYJ := hindYJ) j t
  have hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime (C.cutoffSensor j) (scalarInteriorHorizon j) ω) ≤
      min t (κ j ω) :=
    Eventually.of_forall fun ω => by rw [← C.cutoff_eq_closedExit j]
  have htrace : ∀ᵐ ω ∂P, ∀ r ≤ min t (κ j ω), ((r : ℝ),fun i => (S i).path r ω) ∈ w := by
    apply Eventually.of_forall
    intro ω r hr
    refine ⟨⟨by positivity,NNReal.coe_le_coe.mpr (hr.trans (min_le_left _ _))⟩, ?_⟩
    intro i _
    change (S i).path r ω ∈ Sum.elim (fun _ : Fin (n+1) => Icc l u)
      (fun _ : Fin (n+1) => Icc l yCut) i
    change (C.blockEquation (hYJ := hYJ) (hindYJ := hindYJ) j t i).path r ω ∈ _
    rw [C.blockEquation_path]
    exact C.rawBlock_mem j ω (hr.trans (min_le_right _ _)) i
  have hX : ∀ᵐ ω ∂P, ∀ r ≤ min t (κ j ω), ∀ i : Fin (n+1),
      (S (.inl i)).path r ω = C.lowerBarrier j (.inl i) ω r ∨
        (S (.inl i)).path r ω = C.upperBarrier j (.inl i) ω r →
      (S (.inl i)).path r ω = u ∨ ∃ k : Fin (n+1), (S (.inl i)).path r ω = (S (.inr k)).path r ω := by
    exact Eventually.of_forall fun ω r hr i h =>
      C.upper_contact_geometry j ω (hr.trans (min_le_right _ _)) i h
  have hY : ∀ᵐ ω ∂P, ∀ r ≤ min t (κ j ω), ∀ k : Fin (n+1),
      (S (.inr k)).path r ω = C.lowerBarrier j (.inr k) ω r ∨
        (S (.inr k)).path r ω = C.upperBarrier j (.inr k) ω r →
      (S (.inr k)).path r ω = l := by
    exact Eventually.of_forall fun ω r hr k h =>
      C.lower_contact_geometry j ω (hr.trans (min_le_right _ _)) k h
  have hm := F.finiteMixed_reflectedPrefix_product_block_closed_exit_setIntegral_increment_zero
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    (stageBrownian (XB := XB) (YB := YB))
    (stageBrownian_isBrownian (hXB := hXB) (hYB := hYB)) ℱ'
    (stageBrownian_adapted (hXBa := hXBa) (hYBa := hYJ))
    (stageBrownian_increment (hindX := hindX) (hindY := hindYJ)) hcross hjoint S
    hKX hKXI hKY hKYI μ hμ rank f hf θ w
    (CompactStage.traceBox_compact (n := n) (l := l) (u := u) (yCut := yCut) t)
    (CompactStage.traceBox_geometry l u yCut t θ hθ (rightCap_lt C.capBase_mem.2 j))
    htrace hX hY
    (C.cutoffSensor j) (C.cutoffSensor_adapted j) (Eventually.of_forall (C.cutoffSensor_continuous j))
    (scalarInteriorHorizon j) s t hst hcut A₀ hA₀
  dsimp only [S] at hm
  simpa only [← C.cutoff_eq_closedExit j,C.blockEquation_path,Construction.cutoffTest] using hm

include F hYJ hindYJ in
/-- The actual finite mixed random-start process satisfies the signed
killed product-block increment identity at every positive delay. -/
theorem finiteMixed_random_killed_product_block_increment
    (hcross : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox (n+1) (n+1) KX KY))
    (f : (Idx → ℝ) → ℝ) (hf : Continuous f)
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
  let D := observationBox (n := n) l u t
  let φ (q : ℝ≥0 × (Idx → ℝ)) := (θ-(q.1:ℝ),q.2)
  have hφ : Continuous φ :=
    (continuous_const.sub (NNReal.continuous_coe.comp continuous_fst)).prodMk continuous_snd
  have hPos (q : ℝ≥0 × (Idx → ℝ)) (hq : q ∈ D) : 0 < θ-(q.1:ℝ) :=
    sub_pos.mpr ((NNReal.coe_le_coe.mpr hq.1.2).trans_lt hθ)
  have hMap : MapsTo φ D (Ioi (0:ℝ) ×ˢ univ.pi (fun _ : Idx => J)) :=
    fun q hq => ⟨hPos q hq,hq.2⟩
  have hQ : ContinuousOn (Function.uncurry Q) D := by
    change ContinuousOn (fun q : ℝ≥0 × (Idx → ℝ) => Q₀ μ rank f (θ-(q.1:ℝ)) q.2) D
    have h := finiteMixedProductBlockTest_continuousOn X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
      hρ hNoise X₀ hKX hKXI hKY hKYI μ hμ rank f hf
    exact (h.comp hφ.continuousOn hMap).congr (fun _ _ => rfl)
  have hZero (q) (hq : q ∈ D)
      (hDead : (¬ Function.Injective (fun k : Fin (n+1) => q.2 (.inr k))) ∨
        ∃ k : Fin (n+1), q.2 (.inr k) = u) : Function.uncurry Q q = 0 :=
    finiteMixedProductBlockTest_eq_zero_of_lower_death X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      μ rank f (hPos q hq) q.2 hDead
  have hMean (j : ℕ) :
      Integrable (fun ω => C.cutoffTest Q t j ω-C.cutoffTest Q s j ω) P ∧
        (∫ ω in A₀, C.cutoffTest Q t j ω-C.cutoffTest Q s j ω ∂P) = 0 :=
    F.finiteMixed_randomStage_product_block_increment X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      C (hYJ := hYJ) (hindYJ := hindYJ) hcross hjoint hKX hKXI hKY hKYI μ hμ f hf θ s t hst hθ A₀ hA₀ j
  exact C.killedTest_setIntegral_increment_zero (C.upperPatch_of_bcPlus R Dₗ Dᵤ L hb)
    Q s t hst A₀ hQ hZero hMean

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
