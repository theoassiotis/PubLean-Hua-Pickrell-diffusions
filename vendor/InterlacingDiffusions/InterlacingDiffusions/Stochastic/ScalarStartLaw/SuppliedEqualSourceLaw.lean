module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathInitialEvent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLowerInitialEvent
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreConstruction

/-! The actual supplied equal-size system. The unrestricted initial fibre
uses a time-zero countable chart selection on its original Brownian
basis. Each branch carries the exact earlier-event block transition. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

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
  (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)

set_option quotPrecheck false
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "K" => actualEqualFellerBlockKernel (n := n+1) F₀ G₀ R hNull₀ hc hk

set_option maxHeartbeats 2800000 in
/-- Conditional killed block law of an arbitrary supplied equal-size
nonregular source pair on every earlier event of its original filtration.
There is no compact-support hypothesis on the initial equal fibre. -/
theorem suppliedEqual_killedLaw_eq_bind_block_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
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
    (x : interiorStrictChamber I (n+1)) (y : Ω → StrictEqualInitialFibre x)
    (hya : Measurable[ℱ 0] y) (fallback : StrictEqualInitialFibre x)
    (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b w
      (fun i => ⟨x.val i,x.property.2 i⟩) (fun ω => (y ω).lowerState))
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) fallback.pair S.observation S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A) fallback.pair S.observation S.lifetime s).bind
        (K (t-s)) := by
  let charts := (exists_equalInitialCharts E₀ fallback).some
  let index (ω : Ω) := StrictEqualInitialFibre.chartIndex charts.dual (y ω)
  have hIndex : Measurable[ℱ 0] index :=
    (StrictEqualInitialFibre.chartIndex_measurable charts.dual).comp hya
  let ξ (q : ℕ) (ω : Ω) := (charts.branch y q ω).lowerState
  have hξa (q : ℕ) : StronglyMeasurable[ℱ 0] (ξ q) :=
    (StrictEqualInitialFibre.lowerState_measurable.comp (charts.branch_measurable hya q)).stronglyMeasurable
  have hY (q : ℕ) (ω : Ω) : StrictMono (ξ q ω) := (charts.branch y q ω).strictMono
  let X (i : Fin (n+1)) : I := ⟨x.val i,x.property.2 i⟩
  have hG (q : ℕ) (i : Fin (n+1)) :
      Nonempty (RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
        (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z)
        (charts.dual.shift q) (fun ω => ξ q ω i)) :=
    exists_randomInitialInteriorFamily_yw (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i)) hNull
      R.dual Ly hyb hρ Kσ hnoise (charts.dual.shift q) _
      ((continuous_apply i).comp_stronglyMeasurable (hξa q))
      (fun ω => charts.branch_contains y q 0 ω i)
  let G (q : ℕ) (i : Fin (n+1)) := (hG q i).some
  let C (q : ℕ) := (exists_interiorStageConstruction
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i))
    (hindX := fun i => hind (.inl i)) (G q) w X R hNull hc hk hv
    (Or.inl fun i => ⟨i,rfl⟩) (Or.inr hUpper) Lb Kσ hb hρ hnoise
    (hY q) (fun ω => (charts.branch y q ω).weak_incidence.1)
    (fun ω => (charts.branch y q ω).weak_incidence.2)).some
  let Z (q : ℕ) := observation B hB ℱ hBa hind (G q) w X (C q).outer (C q).prefixes
  let τ (q : ℕ) := lifetime (RandomInitialDualClock.prefixes (G q)) w X (C q).outer (C q).inner (C q).prefixes
  let E (q : ℕ) := {ω | index ω = q}
  have hE (q : ℕ) : MeasurableSet[ℱ 0] (E q) := hIndex (measurableSet_singleton q)
  have agrees (q : ℕ) : ∀ᵐ ω ∂P, ω ∈ E q → S.lifetime ω = τ q ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ q ω → S.observation t ω = Z q t ω := by
    have hY₀ : ∀ᵐ ω ∂P, ω ∈ E q → S.lower 0 ω = ξ q ω := by
      filter_upwards [S.lower_initial] with ω h hm
      change index ω = q at hm
      rw [h,← hm]
      exact congrArg StrictEqualInitialFibre.lowerState (charts.branch_eq_of_index y ω).symm
    obtain ⟨hStage,hLife⟩ := predeathLowerLifetime_eq_reference_of_equations_on_initialEvent
      (G q) (E q) (hE q) S.lower S.lower_adapted S.lifetime S.lifetime_isStoppingTime
      S.ae_lifetime_pos hY₀ (hY q) hNull
      (S.lower_live.mono fun _ h _ => h) (S.lower_death.mono fun _ h _ d hd => (h d hd).2)
      S.lower_prefix hρ Kσ Ly hnoise hyb
    exact (C q).supplied_pair_agreement_on_initial_event S (hE q) (hY q)
      (hLife.mono fun _ h hm => (h hm).1) hStage Lb Kσ hb hρ hnoise
  let Zref := fun (t : ℝ≥0) (ω : Ω) => Z (index ω) t ω
  let τref := fun ω => τ (index ω) ω
  have hτ (q : ℕ) : IsStoppingTime ℱ (τ q) :=
    lifetime_isStoppingTime (RandomInitialDualClock.prefixes (G q)) w X
      (C q).outer (C q).inner (C q).prefixes
  have hZm (q : ℕ) (t : ℝ≥0) : Measurable (Z q t) :=
    observation_measurable B hB ℱ hBa hind (G q) w X (C q).outer (C q).prefixes t
  have hτref : IsStoppingTime ℱ τref := isStoppingTime_initial_nat_select index hIndex τ hτ
  have hAll : ∀ᵐ ω ∂P, S.lifetime ω = τref ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τref ω → S.observation t ω = Zref t ω := by
    filter_upwards [ae_all_iff.mpr agrees] with ω h
    exact h (index ω) rfl
  have hAlive (u : ℝ≥0) : MeasurableSet {ω | (u : WithTop ℝ≥0) < τref ω} := by
    simpa only [compl_ofPred,not_le] using (ℱ.le u _ (hτref u)).compl
  have he (u : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict A) fallback.pair S.observation S.lifetime u =
      nnrealKilledCarrierMeasure (P.restrict A) fallback.pair Zref τref u :=
    nnrealKilledCarrierMeasure_congr_live fallback.pair (hAll.mono fun _ h => h.1)
      (hAll.mono fun _ h => h.2) A u (by simpa only [Real.toNNReal_coe] using hAlive u)
  have hLiveSet : MeasurableSet (interlacingLiveSet (equalInitialWeak (n+1)) I I) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  rw [he s,he t]
  exact nnrealKilledCarrierMeasure_bind_initial_nat_select hIndex hLiveSet fallback.pair hZm hτ hA
    (K (t-s)) (fun q D hD => equal_killedLaw_eq_bind_block_of_nonregular_BC F₀ G₀ R hNull₀ hc hk
      B hB ℱ hBa hind (G q) X (C q) hv hLower hUpper (hY q) hInd hcross hjoint fallback.pair hst D hD)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
