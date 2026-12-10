module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedAutonomousLocalEquation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedReflectedLocalEquation

/-! A supplied solution on a sequence of localizing clocks gives the
predeath system used to identify the original block transition law. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.SuppliedPredeathSystem

open ScalarStartLaw

variable {Ω ι : Type*} [Fintype ι] {n : ℕ} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {x : ι → I} {y : Ω → Fin (n+1) → ℝ}

local notation "σ" => fun z => Real.sqrt (2*a z)

/-- Assemble the source witness from the literal positions and compatible
local equations. The cofinal clock and contact hypotheses refer to the
supplied solution through its own death. -/
def of_localEquations
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (ζ : Ω → WithTop ℝ≥0)
    (hζ : IsStoppingTime ℱ ζ)
    (hX₀ : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = (x i).val)
    (hY₀ : Y 0 =ᵐ[P] y)
    (hYa : StronglyAdapted ℱ Y)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i, Y t ω i ∈ I) ∧ StrictMono (Y t ω) ∧ ContinuousAt (fun s => Y s ω) t)
    (hInc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hDeath : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) →
      0 < d ∧ IsLowerDeathTrace I (fun t => Y t ω) d)
    (clock : ℕ → Ω → ℝ≥0)
    (lowerEquation : ∀ j i, UnreflectedPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i))
      (hind (.inr i)) σ (fun z => deriv a z-b z) (clock j))
    (hLowerEq : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ clock j ω, ∀ i, (lowerEquation j i).path t ω = Y t ω i)
    (upperEquation : ∀ j, SuppliedRankedReflectedPrefix P (fun i => B (.inl i))
      (fun i => hB (.inl i)) ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
      σ b w X Y (clock j))
    (hPush : ∀ i, ∀ᵐ ω ∂P, ∀ j k t, t ≤ min (clock j ω) (clock k ω) →
      ((upperEquation j).equation i).lowerPush ω t = ((upperEquation k).equation i).lowerPush ω t ∧
      ((upperEquation j).equation i).upperPush ω t = ((upperEquation k).equation i).upperPush ω t)
    (hCofinal : ∀ᵐ ω ∂P, Monotone (fun j => clock j ω) ∧ ζ ω = ⨆ j, (clock j ω : WithTop ℝ≥0)) :
    SuppliedPredeathSystem P B hB ℱ hBa hind a b w x y where
  upper := X
  lower := Y
  lifetime := ζ
  lifetime_isStoppingTime := hζ
  upper_initial := hX₀
  lower_initial := hY₀
  lower_adapted := hYa
  lower_live := hLive
  ranked_incidence := hInc
  lower_death := hDeath
  lower_prefix T r hr _ hBefore :=
    exists_unreflectedVectorPrefix_of_exhausting_local_equations R.isOpen.measurableSet
      (continuousOn_const.mul R.diffusion.continuousOn).sqrt R.dual.drift hNull Y ζ
      (hLive.mono fun _ h t ht => (h t ht).1) clock lowerEquation hLowerEq hCofinal r hr hBefore
  upper_prefix :=
    suppliedRankedReflectedPrefix_of_exhausting_local_equations clock upperEquation hCofinal hPush hNull

end InterlacingDiffusions.Stochastic.SuppliedPredeathSystem
