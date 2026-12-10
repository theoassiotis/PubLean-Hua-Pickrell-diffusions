module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedFixedStartSourceLaw
public import InterlacingDiffusions.Stochastic.GreaterYRandomInitialKilledLaw
public import InterlacingDiffusions.Kernel.KilledDoobTransition

/-! Transfer the actual opposite unequal killed transition to a
supplied reflected system on its original Brownian basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialTwoLevelCompactStage

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

variable (B : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (z : GreaterYInitialLive I (n+1))

local notation "w" => InterlacingWallIndices.greaterY (n+1)
local notation "X" => (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I))
local notation "Y" => z.val.2
local notation "K" => actualGreaterYFellerBlockKernel (n := n+1) F₀ G₀ R hNull₀ hc hk

variable (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b (InterlacingWallIndices.greaterY (n+1))
    (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I)) (fun _ => z.val.2))
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerN a b I c k v = ⊤)
  (hUpper : scalarFellerUpperN a b I c k v = ⊤)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (Lb Ly Kσ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kσ : ℝ)*ρ |s-r|)

include hv hLower hUpper hNull hInd hcross hjoint hb hyb hρ hnoise

set_option maxHeartbeats 1600000 in
/-- The opposite unequal killed law for a supplied pair, starting from
a fixed weakly interlaced live configuration. -/
theorem suppliedFixedGreaterY_killedLaw_eq_bind_block_of_both_primalN
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime s).bind (K (t-s)) := by
  obtain ⟨E,G,C,hτ,hZ⟩ := suppliedFixedGreaterY_agrees_with_ranked_reference
    R B hB ℱ hBa hind z E₀ S hNull Lb Ly Kσ hb hyb hρ hnoise
  let F := RandomInitialDualClock.prefixes G
  let Z := observation B hB ℱ hBa hind G w X C.outer C.prefixes
  let τ := lifetime F w X C.outer C.inner C.prefixes
  have hLive (u : ℝ≥0) : MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt_lifetime B hB ℱ hBa hind G w X C.outer C.inner C.prefixes u
  have he (u : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime u =
        nnrealKilledCarrierMeasure (P.restrict A) z Z τ u :=
    nnrealKilledCarrierMeasure_congr_live z hτ hZ A u (by simpa only [Real.toNNReal_coe] using hLive u)
  rw [he s,he t]
  exact greaterY_random_killedLaw_eq_bind_block_of_both_primalN F₀ G₀ R hNull₀ hc hk
    B hB ℱ hBa hind G X C hv hLower hUpper (fun _ => z.property.2.1) hInd hcross hjoint z hst A hA

/-- The supplied opposite unequal pair's fixed-time killed measure is the literal
source block kernel at its prescribed live start. -/
theorem suppliedFixedGreaterY_killedLaw_eq_block_of_both_primalN (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z S.observation S.lifetime t = K t z := by
  have hz : ∀ᵐ ω ∂P, S.observation 0 ω = z.val := by
    filter_upwards [S.upper_initial,S.lower_initial] with ω hx hy
    exact Prod.ext (funext hx) hy
  have h0 := nnrealKilledCarrierMeasure_zero_eq_dirac P z S.observation S.lifetime hz
    S.ae_lifetime_pos
  rcases eq_zero_or_pos t with rfl | ht
  · rw [NNReal.coe_zero,h0,actualGreaterYFellerBlockKernel_zero,Kernel.id_apply]
  · have h := suppliedFixedGreaterY_killedLaw_eq_bind_block_of_both_primalN F₀ G₀ R hNull₀ hc hk
      B hB ℱ hBa hind z S hv hLower hUpper hNull hInd hcross hjoint Lb Ly Kσ hb hyb hρ hnoise
      ht univ MeasurableSet.univ
    rw [Measure.restrict_univ,tsub_zero,NNReal.coe_zero,h0,
      Measure.dirac_bind (Kernel.measurable _)] at h
    exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
