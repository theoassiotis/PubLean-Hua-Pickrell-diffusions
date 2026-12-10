module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedKilledLawBoxes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedLowerProjectionKM

/-! Construct the finite regular mixed equal-size source SDER and identify
the actual killed transition in Proposition 5.7. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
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

variable {x y : Fin (n+1) → ℝ}

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "q" => finiteMixedEqualBlockDensity (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

include F in
/-- Construct the actual finite mixed source process on the supplied
Brownian basis, with the true lower collision/right-absorption clock,
both genuine walls, and the exact positive-time killed block law. -/
theorem exists_finiteMixed_equal_sder_with_sourceBlock [P.IsComplete]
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
    (hx : ∀ i, x i ∈ Icc l u) (hy : ∀ i, y i ∈ Ico l u)
    (hyRank : StrictMono y) (hxy : equalInterlaces x y) :
    ∃ C : EqualFiniteMixedStage.StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
      (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun z => Real.sqrt (2*a z)) b A.dualDrift l u mid x y,
      ∃ G : StageSequence.LowerPhysicalFamily (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
        (hYBa := hYBa) (hindY := hindY) (y := y) (A.swap Dₗ Dᵤ hlu),
        C.Glued ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.jointLifetime ω ↔
          ω ∉ collisionEvent (StageSequence.lowerPhysicalPath (A.swap Dₗ Dᵤ hlu) G) t ∧
          ∀ s ≤ t, ∀ i, StageSequence.lowerPhysicalPath (A.swap Dₗ Dᵤ hlu) G s ω i < u) ∧
        ∀ t : ℝ≥0, 0 < t →
          let O := rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I
          (∀ z ∈ O, 0 ≤ q t (Sum.elim x y) z) ∧
            C.killedLaw t = (volume.restrict O).withDensity
              (fun z => ENNReal.ofReal (q t (Sum.elim x y) z)) := by
  have hc : mid ∈ I := ⟨by linarith,by linarith⟩
  obtain ⟨C⟩ := EqualFiniteMixedStage.exists_stageSequence_of_bcPlus
    (P := P) (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    R RY Dₗ Dᵤ DY hlu hc L LY hb hbY hρ hNoise hNull' hPaths hx hy hyRank hxy
  obtain ⟨G⟩ := StageSequence.exists_lowerPhysicalFamily
    (P := P) (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
    (A.swap Dₗ Dᵤ hlu) hlu (fun i => Ico_subset_Icc_self (hy i)) hNull'
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion isOpen_Ioo ordConnected_Ioo hc
  obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) R hc E
  obtain ⟨V⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) RY hc E
  refine ⟨C,G,C.glued_of_bcPlus R hlu Dₗ Dᵤ L hb,
    C.lt_jointLifetime_iff_physical_lower (A.swap Dₗ Dᵤ hlu) G hlu hNull',?_⟩
  intro t ht
  exact F.finiteMixed_equal_killedLaw_eq_sourceBlock
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ C G U V
    hNull' hcross hjoint hInd ht

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
