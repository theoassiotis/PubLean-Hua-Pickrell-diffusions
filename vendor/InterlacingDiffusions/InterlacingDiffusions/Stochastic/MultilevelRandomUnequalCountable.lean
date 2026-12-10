module

public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalLocalization
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreKilledLaw

/-! Exact conditional transitions on the original probability space after a
countable initial-chart selection of genuine compact random-start bases.
This gives no unproved SDER or lower-filtration pasting assertion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCouplingBasis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {I : Set ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ ℱY : Filtration ℝ≥0 mΩ} {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ}
  {a b : ℝ → ℝ} {x : ℕ → Ω → Fin (n+2) → ℝ} {y : ℕ → Ω → Fin (n+1) → ℝ}
  {K : ℝ≥0 → Kernel (UnequalInitialLive I (n+1)) (UnequalInitialLive I (n+1))}
  (C : ∀ j, MultilevelRandomUnequalCouplingBasis P ℱ ℱY XB a b (x j) (y j) K)
  (index : Ω → ℕ)

def selectedObservation (t : ℝ≥0) (ω : Ω) := (C (index ω)).observation t ω

def selectedLifetime (ω : Ω) := (C (index ω)).lifetime ω

theorem selected_initial (ω : Ω) :
    selectedObservation C index 0 ω = (x (index ω) ω,y (index ω) ω) :=
  (C (index ω)).initial ω

theorem selected_adapted (hi : Measurable[ℱ 0] index) :
    StronglyAdapted ℱ (selectedObservation C index) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (ScalarStartLaw.measurable_countable_select
    (hi.mono (ℱ.mono bot_le) le_rfl) (fun j => ((C j).adapted t).measurable)).stronglyMeasurable

theorem selected_lifetime_isStoppingTime (hi : Measurable[ℱ 0] index) :
    IsStoppingTime ℱ (selectedLifetime C index) :=
  isStoppingTime_initial_nat_select index hi (fun j => (C j).lifetime)
    (fun j => (C j).lifetime_isStoppingTime)

theorem selected_lifetime_pos : ∀ᵐ ω ∂P, 0 < selectedLifetime C index ω := by
  filter_upwards [ae_all_iff.mpr fun j => (C j).lifetime_pos] with ω h
  exact h (index ω)

theorem selected_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < selectedLifetime C index ω →
    selectedObservation C index t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
  filter_upwards [ae_all_iff.mpr fun j => (C j).live] with ω h
  exact h (index ω)

theorem selected_continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < selectedLifetime C index ω →
    ContinuousAt (fun u => selectedObservation C index u ω) t := by
  filter_upwards [ae_all_iff.mpr fun j => (C j).continuous_live] with ω h
  exact h (index ω)

theorem selected_upper_strict (t : ℝ≥0) : ∀ᵐ ω ∂P,
    (t : WithTop ℝ≥0) < selectedLifetime C index ω →
    (selectedObservation C index t ω).1 ∈ interiorStrictChamber I (n+2) := by
  filter_upwards [ae_all_iff.mpr fun j => (C j).upper_strict t] with ω h
  exact h (index ω)

theorem selected_killed (hi : Measurable[ℱ 0] index) (hI : IsOpen I)
    (z₀ : UnequalInitialLive I (n+1)) {s t : ℝ≥0} (hst : s < t)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ (selectedObservation C index)
        (selectedLifetime C index) t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ (selectedObservation C index)
        (selectedLifetime C index) s).bind (K (t-s)) := by
  exact nnrealKilledCarrierMeasure_bind_initial_nat_select hi
    (interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
      hI.isLocallyClosed hI.isLocallyClosed) z₀
    (fun j u => (((C j).adapted u).mono (ℱ.le u)).measurable)
    (fun j => (C j).lifetime_isStoppingTime) hA (K (t-s))
    (fun j D hD => (C j).killed z₀ s t hst D hD)

end InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCouplingBasis

namespace InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCompactStage.InitialChartLocalization

/-- The original initial pair is recovered exactly by the actual selected
compact stochastic bases, including on every initial chart boundary. -/
theorem selected_basis_initial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {I : Set ℝ} {c : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ ℱY : Filtration ℝ≥0 mΩ}
    {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {a b : ℝ → ℝ}
    {x : Ω → Fin (n+2) → ℝ} {y : Ω → Fin (n+1) → ℝ}
    {K : ℝ≥0 → Kernel (UnequalInitialLive I (n+1)) (UnequalInitialLive I (n+1))}
    (L : InitialChartLocalization ℱ I c x y)
    (C : ∀ j, MultilevelRandomUnequalCouplingBasis P ℱ ℱY XB a b (L.initialX j) (L.initialY j) K)
    (ω : Ω) :
    MultilevelRandomUnequalCouplingBasis.selectedObservation C L.index 0 ω = (x ω,y ω) := by
  rw [MultilevelRandomUnequalCouplingBasis.selected_initial C L.index ω,
    (L.selected ω).1,(L.selected ω).2]

end InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCompactStage.InitialChartLocalization


namespace InterlacingDiffusions.Stochastic
namespace ScalarStartLaw
variable {Ω₀ Ω : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (x : Ω → Fin (n+2) → ℝ) (y : Ω → Fin (n+1) → ℝ)

set_option quotPrecheck false
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk

include hB hBa hind in
/-- Arbitrary initial rows have actual compact source models on the original
Brownian space and an exactly selected conditional killed transition. This
statement retains the models, so it does not assert an unproved SDER paste. -/
theorem exists_multilevelRandomUnequal_countableKilledTransition
    (hNullJ : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPathind : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (hx : StronglyMeasurable[ℱ 0] x) (hyM : StronglyMeasurable[ℱ 0] y)
    (hxS : ∀ ω, x ω ∈ interiorStrictChamber I (n+2))
    (hyS : ∀ ω, StrictMono (y ω)) (hyI : ∀ ω i, y ω i ∈ I)
    (hxy : ∀ ω, unequalInterlaces (x ω) (y ω))
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    ∃ L : MultilevelRandomUnequalCompactStage.InitialChartLocalization ℱ I c x y,
    ∃ C : ∀ j, MultilevelRandomUnequalCouplingBasis P ℱ ℱ
      (fun i => B (.inl i)) a b (L.initialX j) (L.initialY j) pKilled,
    ∀ (z₀ : UnequalInitialLive I (n+1)) (s t : ℝ≥0), s < t →
      ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀
          (MultilevelRandomUnequalCouplingBasis.selectedObservation C L.index)
          (MultilevelRandomUnequalCouplingBasis.selectedLifetime C L.index) t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀
          (MultilevelRandomUnequalCouplingBasis.selectedObservation C L.index)
          (MultilevelRandomUnequalCouplingBasis.selectedLifetime C L.index) s).bind (pKilled (t-s)) := by
  have : Nonempty Ω := P.nonempty_of_neZero
  obtain ⟨L⟩ := MultilevelRandomUnequalCompactStage.exists_initialChartLocalization
    ℱ E x y hx hyM hxS hyS hyI hxy
  have hC (j : ℕ) : Nonempty (MultilevelRandomUnequalCouplingBasis P ℱ ℱ
      (fun i => B (.inl i)) a b (L.initialX j) (L.initialY j) pKilled) := by
    have hgap := ((L.exhaustion.lower_initial j).trans (L.exhaustion.upper_initial j)).le
    exact exists_multilevelRandomUnequalCouplingBasis_nonregular_BC F₀ G₀ R hNull hc hk B hB ℱ hBa hind
      ℱ le_rfl (fun i => hBa (.inr i)) (fun i => hind (.inr i)) (L.initialX j) (L.initialY j)
      hNullJ hNullJ hPathind hCross hJoint (L.measurable_initialX j) (L.measurable_initialY j)
      (L.upper_strict j) (L.lower_strict j)
      (fun ω => (InterlacingWallIndices.unequal_weak_incidence (L.interlaces j ω)).1)
      (fun ω => (InterlacingWallIndices.unequal_weak_incidence (L.interlaces j ω)).2)
      (L.exhaustion.inside j ⟨le_rfl,hgap⟩) (L.exhaustion.inside j ⟨hgap,le_rfl⟩)
      (fun ω i => Ioo_subset_Icc_self (L.boundsX j ω i))
      (fun ω i => Ioo_subset_Icc_self (L.boundsY j ω i))
      hv hLower hUpper Lb Ly K hb hyb hρ hnoise
  let C := fun j => (hC j).some
  exact ⟨L,C,fun z₀ s t hst A hA =>
    MultilevelRandomUnequalCouplingBasis.selected_killed C L.index L.measurable_index R.isOpen z₀ hst A hA⟩

end ScalarStartLaw
end InterlacingDiffusions.Stochastic
