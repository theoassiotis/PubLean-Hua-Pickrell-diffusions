module

public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapConstruction

/-! The autonomous physical lower family can be constructed in the
initial-state and lower-driver filtration, then carried unchanged into
the joint Brownian filtration. Paths and both physical pushes are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
namespace EqualFiniteMixedRandomStage.LowerFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {hBg : ∀ i, StronglyAdapted 𝒢 (B i)}
  {hindg : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (𝒢 s) P}
  {a d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : LowerFamily P B hB ℱ hBa hind a d l u y) (hFG : ℱ ≤ 𝒢)

/-- Lift the actual fixed-wall equations without reconstructing the lower row. -/
def enlargeFiltration : LowerFamily P B hB 𝒢 hBg hindg a d l u y :=
  fun j i => (G j i).enlargeFiltration hFG

theorem enlargeFiltration_raw :
    (G.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG).raw = G.raw := rfl

theorem enlargeFiltration_path :
    (G.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG).path = G.path := rfl

theorem enlargeFiltration_lowerPush (j : ℕ) (i : Fin (n+1)) :
    ((G.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG) j i).equation.lowerPush =
      (G j i).equation.lowerPush := rfl

theorem enlargeFiltration_upperPush (j : ℕ) (i : Fin (n+1)) :
    ((G.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG) j i).equation.upperPush =
      (G j i).equation.upperPush := rfl

theorem enlargeFiltration_clock (J : EqualRegularLeftStage.RandomStageGaps ℱ y) (j : ℕ) :
    GreaterYRegularInitialGapStage.clock
      (G.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG) (J.enlargeFiltration hFG) j =
      GreaterYRegularInitialGapStage.clock G J j := rfl

theorem enlargeFiltration_lifetime (J : EqualRegularLeftStage.RandomStageGaps ℱ y) :
    GreaterYRegularInitialGapStage.lifetime
      (G.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG) (J.enlargeFiltration hFG) =
      GreaterYRegularInitialGapStage.lifetime G J := rfl

theorem enlargeFiltration_stoppedWall (J : EqualRegularLeftStage.RandomStageGaps ℱ y)
    (j : ℕ) (i : Fin (n+1)) :
    GreaterYRegularInitialGapStage.stoppedWall
      (G.enlargeFiltration (hBg := hBg) (hindg := hindg) hFG) (J.enlargeFiltration hFG) j i =
      GreaterYRegularInitialGapStage.stoppedWall G J j i := rfl

end EqualFiniteMixedRandomStage.LowerFamily

namespace GreaterYRegularInitialGapStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {hYBg : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindYg : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted 𝒢 (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (𝒢 s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ} {ξ : Fin n → Ω → ℝ}

/-- Construct the lower row autonomously before constructing the upper
moving-gap equations in the joint filtration. The retained lower family
and gap selection remain measurable in the smaller filtration. -/
theorem exists_source_twoFiltration_stageConstruction
    (E : ScalarTwoRegularExtension a b l u)
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L Ld : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hd : LipschitzOnWith Ld E.dualDrift (Ioo l u))
    (hFG : ℱ ≤ 𝒢)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hyM : Measurable[ℱ 0] y) (hyD : ∀ ω i, y ω i ∈ Icc l u)
    (hyStrict : ∀ ω, StrictMono (y ω))
    (hξ : ∀ i, StronglyMeasurable[𝒢 0] (ξ i))
    (hxy : ∀ ω, greaterYInterlaces (fun i => ξ i ω) (y ω)) :
    ∃ J : EqualRegularLeftStage.RandomStageGaps ℱ y,
    ∃ G : EqualFiniteMixedRandomStage.LowerFamily P YB hYB ℱ hYBa hindY a E.dualDrift l u y,
      Nonempty (StageConstruction (b := b) (XB := XB) (hXB := hXB)
        (hXBa := hXBa) (hindX := hindX)
        (G.enlargeFiltration (hBg := hYBg) (hindg := hindYg) hFG) (J.enlargeFiltration hFG) ξ) := by
  obtain ⟨J⟩ := EqualRegularLeftStage.exists_randomStageGaps hyM.stronglyMeasurable hyStrict
  obtain ⟨G⟩ := EqualFiniteMixedRandomStage.exists_lowerFamily
    (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY) E hlu Ld hd hNull hyM hyD
  obtain ⟨Lσ,hσ⟩ := EqualFiniteMixedRandomStage.exists_compact_noise_lipschitz E
  have hDc := EqualFiniteMixedRandomStage.dual_lipschitzOn_Icc E hlu Ld hd
  obtain ⟨K,hBc,hσc,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dₗ Dᵤ L hb
  exact ⟨J,G,exists_stageConstruction _ _ ξ hlu Lσ Ld L K hσ hDc hBc hσc hN
    (fun N hN h0 => hFG 0 N (hNull N hN h0)) hξ hxy⟩

end GreaterYRegularInitialGapStage
end InterlacingDiffusions.Stochastic
