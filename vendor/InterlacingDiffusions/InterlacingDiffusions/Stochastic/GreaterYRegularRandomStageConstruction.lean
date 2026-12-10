module

public import InterlacingDiffusions.Stochastic.GreaterYRegularRandomStageGluing

/-! Constructed cofinal random greater-Y physical stages. All lower and
upper paths and both moving pushes remain on their original drivers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularRandomStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : EqualFiniteMixedRandomStage.LowerFamily P YB hYB ℱ hYBa hindY a d l u y)
  (δ : ℕ → ℝ) (ξ : Fin n → Ω → ℝ)
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}


/-- Actual cofinal equations and their proved agreement on common
physical prefixes. The lower physical walls are never killed. -/
structure StageConstruction where
  prefixes : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun z => Real.sqrt (2*a z)) b l u (scalarInteriorHorizon j)
    (fun i => GreaterYRegularRandomCompactStage.stoppedWall (G j) (δ j) i.castSucc)
    (fun i => GreaterYRegularRandomCompactStage.stoppedWall (G j) (δ j) i.succ) ξ
  delta_pos : ∀ j, 0 < δ j
  delta_antitone : Antitone δ
  delta_zero : Tendsto δ atTop (𝓝 0)
  gap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc
  lower_patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω
  lower_regular : ∀ᵐ ω ∂P, Continuous (G.path · ω) ∧ ∀ t i, G.path t ω i ∈ Icc l u
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock G (δ j) j ω → ∀ i,
    rawX G δ ξ prefixes j t ω i = path G δ ξ prefixes t ω i ∧
      ((prefixes j).equation i).lowerPush ω t = lowerPush G δ ξ prefixes t ω i ∧
      ((prefixes j).equation i).upperPush ω t = upperPush G δ ξ prefixes t ω i

theorem exists_stageConstruction (hlu : l < u) (Lσ Ld L K : ℝ≥0)
    (hσ : LipschitzOnWith Lσ (fun z => Real.sqrt (2*a z)) (Icc l u))
    (hd : LipschitzOnWith Ld d (Icc l u)) (hb : LipschitzOnWith L b (Icc l u))
    (hσc : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u,
      (Real.sqrt (2*a z)-Real.sqrt (2*a v))^2 ≤ (K : ℝ)*|z-v|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hξ : ∀ i, StronglyMeasurable[ℱ 0] (ξ i))
    (hxy : ∀ ω, greaterYInterlaces (fun i => ξ i ω) (y ω))
    (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc) :
    Nonempty (StageConstruction (b := b) (XB := XB) (hXB := hXB)
      (hXBa := hXBa) (hindX := hindX) G δ ξ) := by
  obtain ⟨S⟩ := exists_upperStages (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    G δ ξ hlu.le L K hb hσc hN hNull hξ hxy hδ hgap
  exact ⟨⟨S,hδ,hδm,hδ0,hgap,path_ae_eq_raw G hlu Lσ Ld hσ hd,
    path_ae_regular G hlu Lσ Ld hσ hd,
    patches_agree_of_coefficients G δ ξ S hlu Lσ Ld L K hσ hd hb hN hδ hδm hgap⟩⟩

omit G in
/-- Original regular scalar coefficients and the dual Lipschitz
premise construct the entire random physical family on the supplied basis. -/
theorem exists_source_stageConstruction (E : ScalarTwoRegularExtension a b l u)
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L Ld : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hd : LipschitzOnWith Ld E.dualDrift (Ioo l u))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hyM : Measurable[ℱ 0] y) (hyD : ∀ ω i, y ω i ∈ Icc l u)
    (hξ : ∀ i, StronglyMeasurable[ℱ 0] (ξ i))
    (hxy : ∀ ω, greaterYInterlaces (fun i => ξ i ω) (y ω))
    (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc) :
    ∃ G : EqualFiniteMixedRandomStage.LowerFamily P YB hYB ℱ hYBa hindY a E.dualDrift l u y,
      Nonempty (StageConstruction (b := b) (XB := XB) (hXB := hXB)
        (hXBa := hXBa) (hindX := hindX) G δ ξ) := by
  obtain ⟨G⟩ := EqualFiniteMixedRandomStage.exists_lowerFamily
    (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY) E hlu Ld hd hNull hyM hyD
  obtain ⟨Lσ,hσ⟩ := EqualFiniteMixedRandomStage.exists_compact_noise_lipschitz E
  have hDc := EqualFiniteMixedRandomStage.dual_lipschitzOn_Icc E hlu Ld hd
  obtain ⟨K,hBc,hσc,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dₗ Dᵤ L hb
  exact ⟨G,exists_stageConstruction G δ ξ hlu Lσ Ld L K hσ hDc hBc hσc hN
    hNull hξ hxy hδ hδm hδ0 hgap⟩

end InterlacingDiffusions.Stochastic.GreaterYRegularRandomStage
