module

public import InterlacingDiffusions.Stochastic.FoldedBrownianClockPath
public import LaguerreEvolution.Internal.ClosedExitClockControl

/-! A nonsticky singular reflected chart has a finite actual absorption
clock. Its all-time continuous absorbed path is obtained from eventually
identical spatially stopped observations on the original Brownian basis. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

def foldedBrownianStoppedStage {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x d : ℝ)
    (A : Ω → C(ℝ≥0,ℝ)) (T : ℝ≥0) (u : ℝ) (ω : Ω) : ℝ :=
  |x + B (min (boundedClosedExitTime (fun t ω => u - A ω t) T ω)
    (foldedBrownianSpatialExit B x d T ω)) ω|

def foldedBrownianStoppedPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x d : ℝ)
    (A : Ω → C(ℝ≥0,ℝ)) (u : ℝ) (ω : Ω) : ℝ :=
  limUnder atTop (fun n : ℕ => foldedBrownianStoppedStage B x d A (n : ℝ≥0) u ω)

def foldedBrownianUncappedSpatialExit {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x d : ℝ)
    (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ n : ℕ, (foldedBrownianSpatialExit B x d (n : ℝ≥0) ω : WithTop ℝ≥0)

/-- Translate the actual, almost surely finite, Brownian hitting time into
physical time along its own additive clock. -/
def foldedBrownianPhysicalExit {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x d : ℝ)
    (A : Ω → C(ℝ≥0,ℝ)) (ω : Ω) : ℝ :=
  A ω (foldedBrownianUncappedSpatialExit B x d ω).untopA

theorem foldedBrownianUncappedSpatialExit_isStoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (hBa : StronglyAdapted ℱ B) (hBc : ∀ ω, Continuous (B · ω)) (x d : ℝ) :
    IsStoppingTime ℱ (foldedBrownianUncappedSpatialExit B x d) := by
  intro t
  have he : {ω | foldedBrownianUncappedSpatialExit B x d ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ n : ℕ, {ω | (foldedBrownianSpatialExit B x d (n : ℝ≥0) ω : WithTop ℝ≥0) ≤ t} := by
    ext ω
    simp only [foldedBrownianUncappedSpatialExit,mem_ofPred_eq,mem_iInter,iSup_le_iff]
  rw [he]
  exact MeasurableSet.iInter fun n => foldedBrownianSpatialExit_isStoppingTime ℱ hBa hBc x d (n : ℝ≥0) t

theorem foldedBrownianStoppedStage_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (hBa : StronglyAdapted ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (x d : ℝ) (A : Ω → C(ℝ≥0,ℝ)) (hAa : StronglyAdapted ℱ (fun t ω => A ω t))
    (T : ℝ≥0) (u : ℝ) : Measurable (foldedBrownianStoppedStage B x d A T u) := by
  let τ := boundedClosedExitTime (fun t ω => u - A ω t) T
  let σ := foldedBrownianSpatialExit B x d T
  let ρ ω := min (τ ω) (σ ω)
  have hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ _
      (fun t => stronglyMeasurable_const.sub (hAa t)) (fun ω => continuous_const.sub (A ω).continuous) T
  have hσ := foldedBrownianSpatialExit_isStoppingTime ℱ hBa hBc x d T
  have hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)) := by
    simpa only [ρ,WithTop.coe_min] using hτ.min hσ
  have hb := stronglyMeasurable_stoppedValue_of_le (hBa.isStronglyProgressive_of_continuous hBc) hρ
    (fun ω => WithTop.coe_le_coe.mpr ((min_le_right _ _).trans (foldedBrownianSpatialExit_le B x d T ω)))
  exact continuous_abs.measurable.comp (measurable_const.add (hb.mono (ℱ.le T)).measurable)

theorem foldedBrownianStoppedPath_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (hBa : StronglyAdapted ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (x d : ℝ) (A : Ω → C(ℝ≥0,ℝ)) (hAa : StronglyAdapted ℱ (fun t ω => A ω t))
    (u : ℝ) : Measurable (foldedBrownianStoppedPath B x d A u) :=
  (StronglyMeasurable.limUnder fun n : ℕ =>
    (foldedBrownianStoppedStage_measurable ℱ hBa hBc x d A hAa (n : ℝ≥0) u).stronglyMeasurable).measurable

theorem foldedBrownianSpatialExit_eq_of_hit
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {x d : ℝ} {S T : ℝ≥0} (hST : S ≤ T) (ω : Ω)
    (hHit : foldedBrownianSpatialExit B x d S ω < S) :
    foldedBrownianSpatialExit B x d T ω = foldedBrownianSpatialExit B x d S ω := by
  unfold foldedBrownianSpatialExit at hHit ⊢
  have hPrefix := boundedClosedExitTime_prefix (fun t ω => d - |x + B t ω|) S T hST ω
  by_cases h : S ≤ boundedClosedExitTime (fun t ω => d - |x + B t ω|) T ω
  · rw [hPrefix,min_eq_left h] at hHit
    exact (lt_irrefl _ hHit).elim
  · exact (hPrefix.trans (min_eq_right (le_of_not_ge h))).symm

theorem foldedBrownianStoppedStage_eq_of_hit
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {x d : ℝ} (A : Ω → C(ℝ≥0,ℝ)) {S T : ℝ≥0}
    (hST : S ≤ T) (ω : Ω) (hHit : foldedBrownianSpatialExit B x d S ω < S) (u : ℝ) :
    foldedBrownianStoppedStage B x d A T u ω = foldedBrownianStoppedStage B x d A S u ω := by
  rw [foldedBrownianStoppedStage,foldedBrownianStoppedStage,foldedBrownianSpatialExit_eq_of_hit hST ω hHit,
    boundedClosedExitTime_prefix _ S T hST ω]
  congr 2
  have h : foldedBrownianSpatialExit B x d S ω ≤ S := hHit.le
  rw [min_comm S, min_assoc, min_eq_right h]

theorem foldedBrownianStoppedPath_eq_of_cap_hit
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {x d : ℝ} (A : Ω → C(ℝ≥0,ℝ)) (ω : Ω) {n : ℕ}
    (hHit : foldedBrownianSpatialExit B x d (n : ℝ≥0) ω < n) (u : ℝ) :
    foldedBrownianStoppedPath B x d A u ω = foldedBrownianStoppedStage B x d A (n : ℝ≥0) u ω := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (foldedBrownianStoppedStage_eq_of_hit A (by exact_mod_cast hm) ω hHit u).symm

theorem foldedBrownianUncappedSpatialExit_eq_of_cap_hit
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {x d : ℝ} (ω : Ω) {n : ℕ}
    (hHit : foldedBrownianSpatialExit B x d (n : ℝ≥0) ω < n) :
    foldedBrownianUncappedSpatialExit B x d ω = (foldedBrownianSpatialExit B x d (n : ℝ≥0) ω : WithTop ℝ≥0) := by
  apply le_antisymm _ (le_iSup _ n)
  apply iSup_le
  intro m
  apply WithTop.coe_le_coe.mpr
  rcases le_total m n with hm | hm
  · exact boundedClosedExitTime_mono _ _ _ (by exact_mod_cast hm) ω
  · rw [foldedBrownianSpatialExit_eq_of_hit (by exact_mod_cast hm) ω hHit]

end InterlacingDiffusions.Stochastic
