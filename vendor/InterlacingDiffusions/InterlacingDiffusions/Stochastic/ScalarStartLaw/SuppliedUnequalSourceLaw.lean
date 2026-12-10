module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibre
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedKilledLaw

/-! Proposition 2.9 on a supplied standard unequal SDER, with the actual
death and observations. The reference is built on the supplied basis,
so the conditional identity holds on each event of the same past. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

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
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)

set_option quotPrecheck false
local notation "w" => InterlacingWallIndices.unequal (n+1)

set_option maxHeartbeats 2000000 in
/-- The block transition identity for a supplied nonregular unequal
source pair, under its full earlier filtration. The premise concerns
only actual local equations strictly before the literal lower death. -/
theorem suppliedUnequal_killedLaw_eq_bind_block_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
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
    (x : interiorStrictChamber I (n+2)) (y : Ω → StrictUnequalInitialFibre x)
    (hya : Measurable[ℱ 0] y)
    (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b w
      (fun i => ⟨x.val i,x.property.2 i⟩) (fun ω => (y ω).val))
    (z₀ : UnequalInitialLive I (n+1))
    {s t : ℝ≥0} (hst : s < t) (D : Set Ω) (hD : MeasurableSet[ℱ s] D) :
    nnrealKilledCarrierMeasure (P.restrict D) z₀ S.observation S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict D) z₀ S.observation S.lifetime s).bind
        (actualUnequalFellerBlockKernel F₀ G₀ R hNull₀ hc hk (t-s)) := by
  let X (i : Fin (n+2)) : I := ⟨x.val i,x.property.2 i⟩
  let Y (ω : Ω) := (y ω).val
  have hHull : Icc (x.val 0) (x.val (Fin.last (n+1))) ⊆ I :=
    R.ordConnected.out (x.property.2 0) (x.property.2 (Fin.last (n+1)))
  obtain ⟨E,hE⟩ := E₀.exists_with_initial_compact isCompact_Icc hHull
  have hG (i : Fin (n+1)) :
      Nonempty (RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
        (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => Y ω i)) :=
    exists_randomInitialInteriorFamily_yw (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i)) hNull
      R.dual Ly hyb hρ Kσ hnoise E _ ((measurable_pi_apply i).comp
        (measurable_subtype_coe.comp hya)).stronglyMeasurable
      (fun ω => hE ((y ω).hull i))
  let G := fun i => (hG i).some
  have hy (ω : Ω) : StrictMono (Y ω) := (y ω).strictMono
  obtain ⟨C⟩ := exists_interiorStageConstruction
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G w X
    R hNull hc hk hv (Or.inr hLower) (Or.inr hUpper) Lb Kσ hb hρ hnoise hy
    (fun ω => (y ω).weak_incidence.1) (fun ω => (y ω).weak_incidence.2)
  let F := RandomInitialDualClock.prefixes G
  let Z := observation B hB ℱ hBa hind G w X C.outer C.prefixes
  let τ := lifetime F w X C.outer C.inner C.prefixes
  obtain ⟨hτ,hZ⟩ := suppliedPredeathSystem_agrees_with_ranked_reference S G C
    hy hNull Lb Ly Kσ hb hyb hρ hnoise
  have href := unequal_killedLaw_eq_bind_block_of_nonregular_BC F₀ G₀ R hNull₀ hc hk
    B hB ℱ hBa hind G X C hv hLower hUpper hy hInd hcross hjoint z₀ hst D hD
  have hObs : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → S.observation t ω = Z t ω := hZ
  have hLive (u : ℝ≥0) : MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt_lifetime B hB ℱ hBa hind G w X C.outer C.inner C.prefixes u
  have he (u : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict D) z₀ S.observation S.lifetime u =
        nnrealKilledCarrierMeasure (P.restrict D) z₀ Z τ u :=
    nnrealKilledCarrierMeasure_congr_live z₀ hτ hObs D u (by simpa only [Real.toNNReal_coe] using hLive u)
  rw [he s,he t]
  exact href

end InterlacingDiffusions.Stochastic.ScalarStartLaw
