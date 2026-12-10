module

public import HuaPickrell.MultilevelEquation15
public import HuaPickrell.MultilevelLaw
public import HuaPickrell.CayleyLaw
public import HuaPickrell.CayleyDensityLaw

@[expose] public section
noncomputable section

open HuaPickrell HuaPickrell.Cayley HuaPickrell.Multilevel
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open LaguerreGeneral.Internal

namespace HuaPickrellComparator.Multilevel

section Equation
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {B : ∀ n, Fin (n+1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}

/-- The local-time equation with the meaning retained from the production predicate. -/
def paperEquation15 (s : ℂ) (N : ℕ) (Y LP UP : ∀ n, Time → Ω → GTPhysicalRow n) : Prop :=
  HasHPContactLocalTimes μ N Y LP UP ∧
  let K (n : ℕ) (i : Fin (n+1)) (t : Time) (ω : Ω) := sigma (Y n t ω i)
  ∃ (hKa : ∀ n i, StronglyAdapted ℱ (K n i))
    (hKc : ∀ n, n ≤ N → ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => K n i t ω)),
    ∀ᵐ ω ∂μ, ∀ n (hn : n ≤ N) i t,
      Y n t ω i = Y n 0 ω i +
        continuousLocalIto (hB n i) ℱ (hBa n i) (hind n i) (K n i) (hKa n i) (hKc n hn i) t ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift s (n+1) (Y n r.toNNReal ω i)) +
        (1/2 : ℝ) * (2 * LP n t ω i) - (1/2 : ℝ) * (2 * UP n t ω i)

end Equation

/-- The real preimage of the ordered CUE law. -/
def realCUELaw (k : ℕ) : ProbabilityMeasure (Chamber (k + 1)) :=
  finiteHPLaw 0 (k + 1) (Nat.succ_pos k) (by norm_num)

/-- Ordered angular CUE in the principal cut. -/
def paperCUEAngleLaw (k : ℕ) : ProbabilityMeasure (AngleChamber (k+1)) :=
  (realCUELaw k).map (angleEquiv (k+1))

/-- The angular image of the exact product of the orbital Gibbs links. -/
def paperCUEGibbsLaw (N : ℕ) : Measure (GTPhysicalRow N × LowerRows GTPhysicalRow N) :=
  (((realCUELaw N : Measure (Chamber (N+1))) ⊗ₘ
    lowerRowsLink (Row := fun n => Chamber (n+1)) OrbitalBoundary.orbitalAdjacent N)).map
      (mapRowArray (fun n => @angles (n+1)) N)

end HuaPickrellComparator.Multilevel
