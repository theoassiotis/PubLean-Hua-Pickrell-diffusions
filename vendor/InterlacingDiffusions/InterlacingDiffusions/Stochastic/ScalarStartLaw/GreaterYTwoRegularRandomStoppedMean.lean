module

public import InterlacingDiffusions.Stochastic.GreaterYRegularRandomJoinedPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularStoppedBlock

/-! The literal reverse-absorbed determinant on an actual random-start
physical greater-Y compact stage, on the original Brownian filtration.
Both moving upper contacts and both physical lower reflectors are kept. -/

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
open ScalarStartLaw
open GreaterYRegularCompactStage (joinedTraceBox joinedTraceBox_isCompact)
open GreaterYRegularRandomCompactStage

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
  {primal dual : ℝ → ℝ} {T : ℝ≥0} {y : Ω → Fin (n+1) → ℝ}
  (Y : LowerPrefixes P (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u T y)
  {δ : ℝ} {ξ : Fin n → Ω → ℝ}
  (S : CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    (fun z => Real.sqrt (2*a z)) primal l u T
    (fun i => stoppedWall Y δ i.castSucc) (fun i => stoppedWall Y δ i.succ) ξ)

local notation "Q₀" => F.reverseAbsorbedProductBlockTest (nx := n) (ny := n+1) hlu hNull₀ L hb R H hc hk
local notation "κ" => clock B hB ℱ hBa hind Y (δ := δ)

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
theorem reverseAbsorbed_randomCompactStage_setIntegral_increment_zero
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let Q (r : ℝ≥0) := Q₀ μ rankShift f (θ-(r : ℝ))
    let ρ (r : ℝ≥0) (ω : Ω) := min r (κ ω)
    let Δ (ω : Ω) := Q (ρ t ω) (rawState B hB ℱ hBa hind Y S (ρ t ω) ω) -
      Q (ρ s ω) (rawState B hB ℱ hBa hind Y S (ρ s ω) ω)
    Integrable Δ P ∧ (∫ ω in A, Δ ω ∂P) = 0 := by
  let q := interlacingGapSensor δ (lowerPath Y)
  have hq := interlacingGapControl_process ℱ δ (lowerPath Y) (lowerPath_adapted Y) (lowerPath_continuous Y)
  have hgeom : ∀ z ∈ joinedTraceBox (n := n) l u t,
      0 < θ-z.1 ∧ ∀ i, z.2 i ∈ Icc l u :=
    fun z hz => ⟨sub_pos.mpr (hz.1.2.trans_lt htθ),mem_univ_pi.mp hz.2⟩
  have hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ min t (κ ω) :=
    Eventually.of_forall fun _ => le_rfl
  have h := F.reverseAbsorbed_reflectedPrefix_product_block_closed_exit_setIntegral_increment_zero
    hlu hNull₀ L hb R H hc hk B hB ℱ hBa hind hcross hjoint primal dual hPrimal hDual
    (joinedEquation B hB ℱ hBa hind Y S t) hKX hKXI hKY hKYI μ hμ rankShift f hf θ
    (joinedTraceBox l u t) (joinedTraceBox_isCompact l u t) hgeom
    (joinedEquation_trace B hB ℱ hBa hind Y S t)
    (joinedEquation_upper_contact B hB ℱ hBa hind Y S t)
    (joinedEquation_lower_contact B hB ℱ hBa hind Y S t)
    q hq.2.2.1 (Eventually.of_forall hq.2.2.2) T s t hst hcut A hA
  simpa only [clock,interlacingGapExit,q,joinedEquation_state] using h


end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
