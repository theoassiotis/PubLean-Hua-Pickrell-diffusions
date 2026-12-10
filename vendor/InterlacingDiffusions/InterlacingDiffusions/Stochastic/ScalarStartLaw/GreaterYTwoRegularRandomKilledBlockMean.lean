module

public import InterlacingDiffusions.Stochastic.GreaterYRegularRandomCutoffCollapse
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularRandomStoppedMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularKilledBlockMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularStoppedBlock

/-! The literal reverse-absorbed determinant on the constructed physical
greater-Y stages. The common gap clock is removed using only its lower
collision trace, on the original Brownian filtration. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 4
set_option Elab.async false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw GreaterYRegularRandomStage
open GreaterYRegularCompactStage (observationSet continuousOn_backwardTest)

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ E)
  (hlu : l < u) (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (H : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hBa₀ hind₀)
  (hc : c ∈ Ioo l u) (hk : 0 < k)
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
  (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {primal dual : ℝ → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : EqualFiniteMixedRandomStage.LowerFamily P (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u y)
  {δ : ℕ → ℝ} {ξ : Fin n → Ω → ℝ}
  (C : GreaterYRegularRandomStage.StageConstruction (b := primal) (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G δ ξ)

local notation "Q₀" => F.reverseAbsorbedProductBlockTest (nx := n) (ny := n+1) hlu hNull₀ L hb R H hc hk


variable (hcross : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hPrimal : EqOn primal E.dualDrift (Icc l u))
  (hDual : EqOn dual E.drift (Icc l u))
  {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ Ioo l u)
  (hKY : IsCompact KY) (hKYI : KY ⊆ Ioo l u)
  (μ : Measure ((Fin n ⊕ Fin (n+1)) → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox n (n+1) KX KY))
  (rankShift : Matrix (Fin n) (Fin (n+1)) ℝ) (f : ((Fin n ⊕ Fin (n+1)) → ℝ) → ℝ) (hf : Continuous f)

include rankShift hKX hKXI hKY hKYI hμ hf

include hcross hjoint hPrimal hDual in
/-- The actual determinant test has zero increment on each earlier
event at the literal common gap cutoff of the constructed system. -/
theorem reverseAbsorbed_randomStage_cutoff_setIntegral_increment_zero
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) (j : ℕ) :
    let Q (r : ℝ≥0) := Q₀ μ rankShift f (θ-(r : ℝ))
    Integrable (fun ω => cutoffTest C Q t j ω-cutoffTest C Q s j ω) P ∧
      (∫ ω in A, cutoffTest C Q t j ω-cutoffTest C Q s j ω ∂P) = 0 := by
  have h := F.reverseAbsorbed_randomCompactStage_setIntegral_increment_zero hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind (G j) (C.prefixes j) hcross hjoint hPrimal hDual
    hKX hKXI hKY hKYI μ hμ rankShift f hf θ s t hst htθ A hA
  simpa only [GreaterYRegularRandomStage.cutoffTest,GreaterYRegularRandomStage.rawState,
    GreaterYRegularRandomCompactStage.rawState,GreaterYRegularRandomCompactStage.clock,
    GreaterYRegularRandomStage.clock,GreaterYRegularRandomStage.lowerPath_eq_raw] using h

include hcross hjoint hPrimal hDual in
/-- Removing the actual compact gap stops gives the conditional killed
determinant identity, with lower collision as the only death event. -/
theorem reverseAbsorbed_randomKilledTest_setIntegral_increment_zero
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let Q (r : ℝ≥0) := Q₀ μ rankShift f (θ-(r : ℝ))
    Integrable (fun ω => killedTest C Q t ω-killedTest C Q s ω) P ∧
      (∫ ω in A, killedTest C Q t ω-killedTest C Q s ω ∂P) = 0 := by
  let Q (r : ℝ≥0) := Q₀ μ rankShift f (θ-(r : ℝ))
  have hQ := reverseAbsorbed_stage_test_continuousOn F hlu hNull₀ L hb R H hc hk
    hKX hKXI hKY hKYI μ hμ rankShift f hf θ t htθ
  have hZero : ∀ q ∈ observationSet (n := n) l u t,
      ¬ Function.Injective (fun i : Fin (n+1) => q.2 (.inr i)) → uncurry Q q = 0 :=
    fun q _ hbad => reverseAbsorbedProductBlockTest_zero_of_lower_collision F hlu hNull₀ L hb R H hc hk
      μ rankShift f (θ-(q.1 : ℝ)) q.2 hbad
  exact killedTest_setIntegral_increment_zero C Q s t hst A hQ hZero
    (fun j => reverseAbsorbed_randomStage_cutoff_setIntegral_increment_zero F hlu hNull₀ L hb R H hc hk
      B hB ℱ hBa hind G C hcross hjoint hPrimal hDual hKX hKXI hKY hKYI μ hμ rankShift f hf
      θ s t hst htθ A hA j)

include hcross hjoint hPrimal hDual in
/-- The positive-delay killed determinant mean of the actual random
physical construction equals the genuine random initial determinant mean. -/
theorem reverseAbsorbed_randomKilledTest_mean
    (θ : ℝ) (t : ℝ≥0) (htθ : (t : ℝ) < θ) :
    let Q (r : ℝ≥0) := Q₀ μ rankShift f (θ-(r : ℝ))
    Integrable (killedTest C Q t) P ∧
      (∫ ω, killedTest C Q t ω ∂P) =
        ∫ ω, Q₀ μ rankShift f θ (Sum.elim (fun i => ξ i ω) (y ω)) ∂P := by
  let Q (r : ℝ≥0) := Q₀ μ rankShift f (θ-(r : ℝ))
  have h := reverseAbsorbed_randomKilledTest_setIntegral_increment_zero F hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind G C hcross hjoint hPrimal hDual hKX hKXI hKY hKYI μ hμ rankShift f hf
    θ 0 t bot_le htθ univ MeasurableSet.univ
  have hQ := reverseAbsorbed_stage_test_continuousOn F hlu hNull₀ L hb R H hc hk
    hKX hKXI hKY hKYI μ hμ rankShift f hf θ t htθ
  have hInit := initialTest_integrable C Q t hQ
  have hZero := killedTest_zero C Q
  have heq : (fun ω => killedTest C Q t ω-Q 0 (state C 0 ω)) =ᵐ[P]
      (fun ω => killedTest C Q t ω-killedTest C Q 0 ω) := by
    filter_upwards [hZero] with ω hω
    rw [hω]
  have hI : Integrable (fun ω => killedTest C Q t ω-Q 0 (state C 0 ω)) P := h.1.congr heq.symm
  have hi : Integrable (killedTest C Q t) P :=
    (hI.add hInit).congr (Eventually.of_forall fun ω => sub_add_cancel _ _)
  have he : (∫ ω, killedTest C Q t ω-Q 0 (state C 0 ω) ∂P)=0 := by
    exact (integral_congr_ae heq).trans (by simpa only [Measure.restrict_univ] using h.2)
  rw [integral_sub hi hInit,sub_eq_zero] at he
  refine ⟨hi,?_⟩
  simpa only [Q,NNReal.coe_zero,sub_zero,state_initial] using he

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
