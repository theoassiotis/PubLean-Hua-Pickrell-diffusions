module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayInitialRegulators
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntranceRestartMarginals

/-! Proposition 3.4 on the common independent Brownian driver basis,
including the original time-zero contact pushes. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Analysis
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
local notation "F" N => constructedBrownianDriverFiltration (BrownianGTDriverIndex N)

/-- The true signed regulator of the original row is adapted on the
original Brownian filtration. -/
theorem CoincidentCoordinateRegulators.net_adapted
    {N : ℕ} {c : ℝ} {n : ℕ} {i : Fin (n+1)} {T : ℝ≥0}
    (R : CoincidentCoordinateRegulators N c n i T) :
    StronglyAdapted (F N) (fun t p => R.lower p t - R.upper p t) := by
  let C := constructedBrownianDrivers_contract (BrownianGTDriverIndex N)
  let A (t : ℝ≥0) (p : Driver N) := coincidentRow N c n t p i -
    (c + constructedBrownianGTDriver N n i t p)
  have hA : Adapted (F N) A := by
    intro t
    exact (((continuous_apply i).comp_stronglyMeasurable
      (coincidentRow_stronglyAdapted N c n t)).measurable).sub
      (measurable_const.add ((C.2.1 (brownianGTDriverIndex N n i)) t).measurable)
  apply (adapted_of_ae_eq_with_initial_nulls hA ?_ C.2.2.2.2.2).stronglyAdapted
  intro t
  filter_upwards [R.decomposition,coincidentInputs_ae N c] with p hR hIn
  dsimp only [A]
  rw [hR t,hIn n i t]
  change _ = c + constructedBrownianGTDriver N n i t p + _ - _ -
    (c + constructedBrownianGTDriver N n i t p)
  ring

/-- All data in the coincident-start proposition belong to one actual
continuous array and one original independent Brownian basis. -/
structure BrownianDysonArrayProposition34 (N : ℕ) (c : ℝ) where
  push (n : ℕ) (hn : n < N) (i : Fin (n+2)) : CoincidentUpperCoordinate N c n i 1
  independent_drivers : iIndepFun (fun (a : BrownianGTDriverIndex N) p t =>
    constructedBrownianDriver (BrownianGTDriverIndex N) a t p) (P N)
  brownian_drivers : ∀ a : BrownianGTDriverIndex N,
    IsBrownianReal (constructedBrownianDriver (BrownianGTDriverIndex N) a) (P N)
  continuous (n : ℕ) (p : Driver N) : Continuous (fun t => coincidentRow N c n t p)
  initial (n : ℕ) (p : Driver N) : coincidentRow N c n 0 p = fun _ => c
  interlaces (n : ℕ) (t : ℝ≥0) (p : Driver N) :
    unequalInterlaces (coincidentRow N c (n+1) t p) (coincidentRow N c n t p)
  strict_positive : ∀ᵐ p ∂P N, ∀ n ≤ N, ∀ t : ℝ≥0, 0 < t →
    StrictMono (coincidentRow N c n t p)
  bottom_equation : ∀ᵐ p ∂P N, ∀ t,
    coincidentRow N c 0 t p 0 = c + constructedBrownianGTDriver N 0 0 t p
  reflected_equation : ∀ n (hn : n < N) i, ∀ᵐ p ∂P N, ∀ t,
    coincidentRow N c (n+1) t p i = c + constructedBrownianGTDriver N (n+1) i t p +
      (push n hn i).pushes.lower p t - (push n hn i).pushes.upper p t
  reflected_adapted : ∀ n (hn : n < N) i, StronglyAdapted (F N)
    (fun t p => (push n hn i).pushes.lower p t - (push n hn i).pushes.upper p t)
  gibbs (t : PositiveBrownianTime) :
    HasLaw (driverPositions N c t.val)
      ((translatedBrownianEntranceMeasure (N+1) c t ⊗ₘ gibbsLink N).map gibbsPositions) (P N)
  row_entrance (t : PositiveBrownianTime) (n : ℕ) (hn : n ≤ N) :
    HasLaw (coincidentRow N c n t.val) ((coincidentTopEntrance n c t).map Subtype.val) (P N)
  row_initial (n : ℕ) (hn : n ≤ N) (t : PositiveBrownianTime)
    (f : GTPhysicalRow n → ℝ) (hf : Measurable f) :
    (P N)[(fun p => f (coincidentRow N c n t.val p)) |
      Filtration.natural (coincidentRow N c n) (fun u => (measurable_coincidentRow N c n u).stronglyMeasurable) 0]
      =ᵐ[P N] fun _ => ∫ a, f a.val ∂(coincidentTopEntrance n c t)
  row_markov : ∀ n ≤ N, ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ f : GTPhysicalRow n → ℝ, Measurable f →
    ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
      (P N)[(fun p => f (coincidentRow N c n t p)) |
        Filtration.natural (coincidentRow N c n) (fun u => (measurable_coincidentRow N c n u).stronglyMeasurable) s]
        =ᵐ[P N] fun p => ∫ a, f a.val ∂(brownianGTTransitions n).kernel s t
          (gtObserve brownianGTPoint (coincidentRow N c) n s p)

/-- Proposition 3.4, with the printed common origin translated by
an arbitrary constant. In particular `c = 0` is the source statement. -/
theorem proposition34 (N : ℕ) (c : ℝ) : Nonempty (BrownianDysonArrayProposition34 N c) := by
  let R (n : ℕ) (hn : n < N) (i : Fin (n+2)) :=
    Classical.choice (exists_coincidentUpperCoordinate N c 1 zero_lt_one n hn i)
  refine ⟨{
    push := R
    independent_drivers := constructedBrownianDrivers_iIndepFun_paths (BrownianGTDriverIndex N)
    brownian_drivers := (constructedBrownianDrivers_contract (BrownianGTDriverIndex N)).1
    continuous := continuous_coincidentRow N c
    initial := coincidentRow_zero N c
    interlaces := coincidentRow_interlaces N c
    strict_positive := coincidentRow_strict_all_positive N c
    bottom_equation := ?_
    reflected_equation := ?_
    reflected_adapted := fun n hn i => (R n hn i).pushes.net_adapted
    gibbs := driverPositions_entranceLaw N c
    row_entrance := coincidentRow_entranceLaw N c
    row_initial := coincidentRow_initial_natural_condExp N c
    row_markov := coincidentRow_positive_natural_markov N c }⟩
  · filter_upwards [coincidentInputs_ae N c] with p h t
    change closedGTMap (coincidentInputs N c p) 0 0 t = _
    rw [closedGTMap_bottom]
    exact h 0 0 t
  · intro n hn i
    filter_upwards [(R n hn i).pushes.decomposition,coincidentInputs_ae N c] with p h hI t
    rw [h t,hI (n+1) i t]
    rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
