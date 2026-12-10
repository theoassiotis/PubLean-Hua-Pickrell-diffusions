module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRandomInitialProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalJointStateSupport

/-! Full transformed laws from strict deterministic joint starts with two
regular reflecting endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw ContinuousPathHorizon ScalarTwoRegularSiegmundFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber (Ioo l u) (n+2)) (rate : ℝ)
  (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞)

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "hpair" => (h ∘ (liveYProjection : Live → Y))
local notation "η" => fellerDoobEigenvalue rate
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := E)) hNull₀ hc
  (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "K" => F₀.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Qh" => F₀.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull₀ Lb hb R G hc

include hB hBi Dₗ Dᵤ hρ hNoise in
/-- Starting at a fixed strict joint pair, the actual lower Doob tilt
preserves the full physical two-wall equation and both original pushes.
The finite-horizon readouts come from the same original product paths. -/
theorem exists_actualTwoRegularUnequalJointStartFullLaw
    (y : StrictUnequalInitialFibre x) (z₀ : Live)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    let z := twoRegularStrictFibrePair x y
    let μ : Measure (StrictUnequalInitialFibre x) := Measure.dirac y
    let Pj := (μ.prod P).completion
    let Ξ := InitialProductSpace μ P
    let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
    let BL := B ∘ Sum.inr
    let ℱL := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration BL (fun i => hBm (.inr i)))
    let XB (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ) := B (.inl i) t ω.2
    letI : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
    letI : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    ∃ (C : TwoRegularUnequalCouplingBasis Pj ℱj ℱL XB a b l u x (fun ω => ω.1.val) K)
      (ν : Measure Path) (F : ∀ m : ℕ, Ξ → Segment V m) (hν : IsProbabilityMeasure ν),
      letI := hν
      let Jobs (t : ℝ≥0) (p : Path) := observationIn z₀ (fun q : V => q.1) (p t)
      let Q (t : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ C.observation C.lifetime hpair η t
      let Wref := reflectedPathValues C.observation C.lowerPush C.upperPush XB
      let Borig (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B i t ω.2
      HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ p ∂ν, ∀ t : ℝ≥0, (p t).1 ∈ Live) ∧
      (∀ᵐ p ∂ν, (p 0).1 = z.val) ∧
      (∀ (t : ℝ≥0), 0 < t → ∀ i j, ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j) ∧
      (∀ (t : ℝ≥0), 0 < t → ∀ i, ∀ᵐ p ∂ν, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u) ∧
      (∀ m : ℕ, Measurable[ℱj (m : ℝ≥0)] (F m)) ∧
      (∀ᵐ ω ∂Pj, ∀ m : ℕ, ((m : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω →
        ∀ t : Iic (m : ℝ≥0), F m ω t = Wref t ω) ∧
      (∀ m, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (F m)) ∧
      (∀ (t : ℝ≥0), IsProbabilityMeasure (Q t) ∧
        BrownianVectorTilt Pj (Q t) XB (initialDriverInput BL) ℱj ∧
        (∀ᵐ ω ∂Q t, (t : WithTop ℝ≥0) < C.lifetime ω)) ∧
      (∀ᵐ ω ∂Pj, C.observation 0 ω = z.val) ∧
      (∀ᵐ ω ∂Pj, liveCarrierPath z₀ C.observation 0 ω = z) ∧
      (∀ t : ℝ≥0, Q t = Pj.withDensity ({ω | (t : WithTop ℝ≥0) < C.lifetime ω}.indicator
        fun ω => ((η t)⁻¹ / hpair z) * hpair (liveCarrierPath z₀ C.observation t ω))) ∧
      (∃ (hC : ∀ i, IsBrownianReal (Borig i) Pj) (hCa : ∀ i, StronglyAdapted ℱj (Borig i))
        (hInd : ∀ i s t, s ≤ t → Indep
          (MeasurableSpace.comap (fun ω => Borig i t ω-Borig i s ω) inferInstance) (ℱj s) Pj)
        (κ : ℕ → Ξ → ℝ≥0), ∀ {r s : ℝ}, Icc r s ⊆ Ioo l u → (∀ i, x.val i ∈ Ioo r s) →
          ∀ {T : ℝ≥0}, 0 < T → Nonempty (TwoLevelInteriorChartPrefixData Pj ℱj Borig hC hCa hInd
            a b w C.observation C.lowerPush C.upperPush κ C.lifetime r s T)) ∧
      ∃ M : MarkovTransitionFamily Live,
        (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
        HasMarkovFiniteDimensionalLaws ν Jobs (Measure.dirac z) M := by
  intro z μ Pj Ξ ℱj BL ℱL XB
  let : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  obtain ⟨C,hC,hCa,hInd,κ,hCharts⟩ := exists_twoRegularUnequalProductCouplingBasis_withInteriorCharts F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    P B hB hBm hBi x μ hρ hNoise Ly hyb
  obtain ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hState,hF,hWindow,hLaw,hHorizon,M,hM,hFDD⟩ :=
    exists_actualTwoRegularUnequalDoobFullLaw_of_product_reference F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
      P B hB hBm hBi x rate h μ z₀ hh hPosFin hEigen C
  let : IsProbabilityMeasure ν := hν
  let Z := C.observation
  let τ := C.lifetime
  let Q (t : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hpair η t
  let Jobs (t : ℝ≥0) (p : Path) := observationIn z₀ (fun q : V => q.1) (p t)
  have hCar : MeasurableSet (Live : Set Pair) :=
    measurableSet_twoRegularBlockLiveCarrier (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  have hJ (t : ℝ≥0) : Measurable (Jobs t) :=
    (measurable_observationIn hCar z₀ continuous_fst.measurable).comp
      (ContinuousMap.measurable_eval t)
  have hDirac : ∀ᵐ p ∂μ, p = y := by simp [μ,ae_dirac_eq]
  have hFactor := initialProductCompleteFiltration_initial_hasLaw μ P
  have hSample : ∀ᵐ ω : Ξ ∂Pj, ω.1 = y :=
    ae_of_ae_map hFactor.aemeasurable (hFactor.map_eq.symm ▸ hDirac)
  have hRawInit : ∀ᵐ ω ∂Pj, Z 0 ω = z.val :=
    hSample.mono fun ω hω => by
      change C.observation 0 ω = z.val
      rw [C.initial ω,hω]
      rfl
  have hCarrierInit : ∀ᵐ ω ∂Pj, liveCarrierPath z₀ Z 0 ω = z := by
    filter_upwards [hRawInit] with ω hω
    have hMem : Z (0 : ℝ).toNNReal ω ∈ Live := by
      rw [Real.toNNReal_zero,hω]
      exact z.property
    apply Subtype.ext
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hMem,Real.toNNReal_zero,hω]
  have hZzero : Pj.map (liveCarrierPath z₀ Z 0) = Measure.dirac z := by
    rw [Measure.map_congr hCarrierInit,Measure.map_const]
    simp
  change HasMarkovFiniteDimensionalLaws ν Jobs (Pj.map (liveCarrierPath z₀ Z 0)) M at hFDD
  rw [hZzero] at hFDD
  have hνzero : ν.map (Jobs 0) = Measure.dirac z := hFDD.initial
  change ∀ᵐ p ∂ν, ∀ t, (Jobs t p).val = (p t).1 at hState
  have hLive : ∀ᵐ f ∂ν, ∀ t, (f t).1 ∈ Live := by
    filter_upwards [hState] with f hs t
    rw [← hs t]
    exact (Jobs t f).property
  have hAtZero : ∀ᵐ p ∂ν, (p 0).1 = z.val := by
    have hz : ∀ᵐ q ∂(Measure.dirac z : Measure Live), q = z := by simp [ae_dirac_eq]
    filter_upwards [ae_of_ae_map (hJ 0).aemeasurable (hνzero.symm ▸ hz),hState] with p hp hs
    exact (hs 0).symm.trans (congrArg Subtype.val hp)
  have hEval (t : ℝ≥0) : ν.map (Jobs t) = Qh t (η t) h z := by
    have he : ν.map (Jobs t) = M.kernel 0 t ∘ₘ Measure.dirac z := by
      simpa [markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,observedChain]
        using hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
    rw [he,hM,tsub_zero]
    exact Measure.dirac_bind (Qh t (η t) h).measurable z
  have hNoContact (t : ℝ≥0) (ht : 0 < t) (i : Fin (n+2)) (j : Fin (n+1)) :
      ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j := by
    have hn := actualTwoRegularUnequalYDoobKernel_ae_unequalCrossCoordinates F₀ hlu hNull₀ Lb hb R G hc
      rate h hh ht z i j
    filter_upwards [ae_of_ae_map (hJ t).aemeasurable ((hEval t).symm ▸ hn),hState]
      with p hp he
    simpa only [← he t] using hp
  have hNoWall (t : ℝ≥0) (ht : 0 < t) (i : Fin (n+2)) :
      ∀ᵐ p ∂ν, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u := by
    have hm := F₀.actualTwoRegularUnequalYDoobKernel_ae_upper_strictInterior
      hlu hNull₀ Lb hb R G hc ht rate h hh z
    filter_upwards [ae_of_ae_map (hJ t).aemeasurable ((hEval t).symm ▸ hm),hState]
      with p hp he
    have hi : (p t).1.1 i ∈ Ioo l u := by
      rw [← he t]
      exact hp.2 i
    exact ⟨hi.1.ne',hi.2.ne⟩
  have hDensity (t : ℝ≥0) :
      Q t = Pj.withDensity ({ω | (t : WithTop ℝ≥0) < τ ω}.indicator fun ω =>
        ((η t)⁻¹ / hpair z) * hpair (liveCarrierPath z₀ Z t ω)) := by
    unfold Q nnrealKilledRandomInitialDoobMeasure
    apply withDensity_congr_ae
    filter_upwards [hCarrierInit] with ω hω
    by_cases hs : ω ∈ {ω | (t : WithTop ℝ≥0) < τ ω}
    · simp only [indicator_of_mem hs,hω]
    · simp only [indicator_of_notMem hs]
  exact ⟨C,ν,F,hν,hSDER,hVInd,hDInd,hYInd,hLive,hAtZero,hNoContact,hNoWall,hF,hWindow,hLaw,
    hHorizon,hRawInit,hCarrierInit,hDensity,⟨hC,hCa,hInd,κ,hCharts⟩,M,hM,hFDD⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
