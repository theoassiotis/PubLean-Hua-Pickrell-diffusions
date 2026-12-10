module

import PaperComparator.Appendix.Solution
import PaperComparator.Boundary.Solution
import PaperComparator.Core.Solution
import PaperComparator.Matrix.Solution
import PaperComparator.Multilevel.Solution

#check @HuaPickrellComparator.Appendix.lemma81
#print axioms HuaPickrellComparator.Appendix.lemma81
#check @HuaPickrellComparator.Appendix.equation13_strict
#print axioms HuaPickrellComparator.Appendix.equation13_strict
#check @HuaPickrellComparator.Boundary.corollary52
#print axioms HuaPickrellComparator.Boundary.corollary52
#check @HuaPickrellComparator.Boundary.canonical_corollary53
#print axioms HuaPickrellComparator.Boundary.canonical_corollary53
#check @HuaPickrellComparator.Boundary.proposition54
#print axioms HuaPickrellComparator.Boundary.proposition54
#check @HuaPickrellComparator.Boundary.dyson_finite_intertwining
#print axioms HuaPickrellComparator.Boundary.dyson_finite_intertwining
#check @HuaPickrellComparator.Boundary.dyson_boundary_lift
#print axioms HuaPickrellComparator.Boundary.dyson_boundary_lift
#check @HuaPickrellComparator.Boundary.brownianRow_kernel_strict
#print axioms HuaPickrellComparator.Boundary.brownianRow_kernel_strict
#check @HuaPickrellComparator.Boundary.ornsteinUhlenbeckRow_kernel_strict
#print axioms HuaPickrellComparator.Boundary.ornsteinUhlenbeckRow_kernel_strict
#check @HuaPickrellComparator.Boundary.proposition55
#print axioms HuaPickrellComparator.Boundary.proposition55
#check @HuaPickrellComparator.Boundary.brownianBoundary_no_invariant
#print axioms HuaPickrellComparator.Boundary.brownianBoundary_no_invariant
#check @HuaPickrellComparator.Boundary.ornsteinUhlenbeck_boundary_coordinates
#print axioms HuaPickrellComparator.Boundary.ornsteinUhlenbeck_boundary_coordinates
#check @HuaPickrellComparator.Boundary.ornsteinUhlenbeckBoundary_unique_invariant
#print axioms HuaPickrellComparator.Boundary.ornsteinUhlenbeckBoundary_unique_invariant
#check @HuaPickrellComparator.Boundary.tendsto_ornsteinUhlenbeck_flow
#print axioms HuaPickrellComparator.Boundary.tendsto_ornsteinUhlenbeck_flow
#check @HuaPickrellComparator.Boundary.ornsteinUhlenbeckRow_unique_invariant
#print axioms HuaPickrellComparator.Boundary.ornsteinUhlenbeckRow_unique_invariant
#check @HuaPickrellComparator.Boundary.ornsteinUhlenbeckRow_equilibrium_entryLaw
#print axioms HuaPickrellComparator.Boundary.ornsteinUhlenbeckRow_equilibrium_entryLaw
#check @HuaPickrellComparator.Core.lemma41
#print axioms HuaPickrellComparator.Core.lemma41
#check @HuaPickrellComparator.Core.lemma42
#print axioms HuaPickrellComparator.Core.lemma42
#check @HuaPickrellComparator.Core.lemma43
#print axioms HuaPickrellComparator.Core.lemma43
#check @HuaPickrellComparator.Core.proposition44
#print axioms HuaPickrellComparator.Core.proposition44
#check @HuaPickrellComparator.Core.theorem51
#print axioms HuaPickrellComparator.Core.theorem51
#check @HuaPickrellComparator.Core.corollary53
#print axioms HuaPickrellComparator.Core.corollary53
#check @HuaPickrellComparator.Core.feller_lift
#print axioms HuaPickrellComparator.Core.feller_lift
#check @HuaPickrellComparator.Matrix.lemma71_exists
#print axioms HuaPickrellComparator.Matrix.lemma71_exists
#check @HuaPickrellComparator.Matrix.lemma71_unique
#print axioms HuaPickrellComparator.Matrix.lemma71_unique
#check @HuaPickrellComparator.Matrix.proposition72
#print axioms HuaPickrellComparator.Matrix.proposition72
#check @HuaPickrellComparator.Matrix.proposition73
#print axioms HuaPickrellComparator.Matrix.proposition73
#check @HuaPickrellComparator.Matrix.proposition72_density
#print axioms HuaPickrellComparator.Matrix.proposition72_density
#check @HuaPickrellComparator.Multilevel.proposition61
#print axioms HuaPickrellComparator.Multilevel.proposition61
#check @HuaPickrellComparator.Multilevel.equation18
#print axioms HuaPickrellComparator.Multilevel.equation18
#check @HuaPickrellComparator.Multilevel.cue_density
#print axioms HuaPickrellComparator.Multilevel.cue_density
#check @HuaPickrellComparator.Multilevel.cue_invariant
#print axioms HuaPickrellComparator.Multilevel.cue_invariant
#check @HuaPickrellComparator.Multilevel.cue_gibbs_coherence
#print axioms HuaPickrellComparator.Multilevel.cue_gibbs_coherence
#check @HuaPickrellComparator.Multilevel.cue_gibbs_evolution
#print axioms HuaPickrellComparator.Multilevel.cue_gibbs_evolution

public section

open HuaPickrell MeasureTheory ProbabilityTheory
open scoped BigOperators ZeroAtInfty

universe u

namespace HuaPickrellReleaseChecks.Core

example {n : ℕ} (s : ℂ) (x : Fin n → ℝ) :
    (∑ i, generator s n (fun t => vandermonde (Function.update x i t)) (x i)) =
      eigenvalue s n * vandermonde x := HuaPickrell.generator_vandermonde s x

example :
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∃! P : MarkovSemigroup (Chamber n), IsFiniteHPSemigroup.{u} s n P := HuaPickrell.lemma42.{u}

example :
  ∀ (s : ℂ) (n : ℕ), 0 < n → ∀ P : MarkovSemigroup (Chamber n),
    IsFiniteHPSemigroup.{u} s n P → IsFeller P := HuaPickrell.lemma43.{u}

example :
  ∀ (s : ℂ) (n : ℕ), 0 < n → -(1 / 2 : ℝ) < s.re →
    ∀ P : MarkovSemigroup (Chamber n), IsFiniteHPSemigroup.{u} s n P →
      ∃ μ : ProbabilityMeasure (Chamber n), IsFiniteHPLaw s n μ ∧ IsUniqueInvariant P μ := HuaPickrell.proposition44.{u}

example :
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∀ (P : MarkovSemigroup (Chamber n)) (P' : MarkovSemigroup (Chamber (n + 1)))
      (K : Kernel (Chamber (n + 1)) (Chamber n)),
      IsFiniteHPSemigroup.{u} s n P → IsFiniteHPSemigroup.{u} s (n + 1) P' →
      IsSpectralLink K →
      ∀ (t : Time) (f : C₀(Chamber n, ℝ)) (x : Chamber (n + 1)),
        kernelAction (P'.kernel t) (kernelAction K f) x =
          kernelAction K (kernelAction (P.kernel t) f) x := HuaPickrell.theorem51.{u}

example :
  ∀ (s : ℂ) (P : FiniteFamily) (links : BoundaryLinks),
    (∀ k, IsFiniteHPSemigroup.{u} s (k + 1) (P k)) →
    (∀ k, IsBoundaryLink (links k)) →
    ∃ Q : MarkovSemigroup Boundary,
      IsFeller Q ∧ BoundaryCompatible links P Q ∧
      (∀ Q' : MarkovSemigroup Boundary,
        IsFeller Q' → BoundaryCompatible links P Q' → Q' = Q) ∧
      (-(1 / 2 : ℝ) < s.re →
        ∃ μ : ProbabilityMeasure Boundary, IsBoundaryHPLaw s links μ ∧ IsUniqueInvariant Q μ) := HuaPickrell.corollary53.{u}

example :
  ∀ (K : AdjacentLinks) (links : BoundaryLinks) (P : FiniteFamily),
    HasFellerBoundary K links → FiniteCompatible K P → (∀ k, IsFeller (P k)) →
      ∃! Q : MarkovSemigroup Boundary,
        IsFeller Q ∧ ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k) := BoundaryLift.boundaryLiftingInput

end HuaPickrellReleaseChecks.Core
