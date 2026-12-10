module

public import InterlacingDiffusions.Stochastic.ReflectedCouplingHorizon
public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalChangeMeasure

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

namespace MultilevelRandomUnequalCompactStage.InteriorStageConstruction

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ}
  {G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i)}
  {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → Ω → ℝ}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : InteriorStageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x)

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G
local notation "S" => C.prefixes
local notation "κ" => clock F w x C.outer C.inner S
local notation "X" => path F w x C.outer S
local notation "Y" => RandomInitialDualClock.path G

/-- Repackage the original chart witnesses with the tilted drivers. -/
def reflectedCouplingHorizon
    (hBQ : ∀ i, IsBrownianReal (XB i) Q)
    (hindQ : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (T : ℝ≥0) (hy : ∀ ω, StrictMono (y ω))
    (hLive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < lifetime F w x C.outer C.inner S ω) :
    ReflectedCouplingHorizon Q hBQ ℱ hXBa hindQ a b w (fun t ω => (X t ω,Y t ω)) T where
  lowerPush := lowerPush F w x C.outer S
  upperPush := upperPush F w x C.outer S
  lowerPush_adapted := C.lowerPush_adapted
  upperPush_adapted := C.upperPush_adapted
  cutoff := fun j ω => min T (κ j ω)
  lo := lower F w C.outer
  hi := upper F w C.outer
  equation := C.tiltedPrefixEquation hBQ hindQ hac T
  covers := by
    filter_upwards [C.ae_tilted_horizon_prefix hBQ hindQ hac T hLive] with ω h
    obtain ⟨j,hj,he⟩ := h
    exact ⟨j,fun t ht => le_min ht (ht.trans hj.le),he⟩
  genuine_contacts := C.tilted_regulator_contacts hBQ hindQ hac T hy
  physical_equation := fun i => by
    have he := C.tilted_original_equation_prefix hBQ hindQ hac T i
    simpa only [path_initial] using he

end MultilevelRandomUnequalCompactStage.InteriorStageConstruction
end InterlacingDiffusions.Stochastic
