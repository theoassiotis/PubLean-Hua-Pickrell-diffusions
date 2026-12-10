module

public import HuaPickrell.Prerequisites
import HuaPickrell.CheckpointTheorems

public section

open HuaPickrell MeasureTheory ProbabilityTheory
open scoped BigOperators ZeroAtInfty

universe u

namespace HuaPickrellComparator.Core

theorem lemma41 {n : ℕ} (s : ℂ) (x : Fin n → ℝ) :
    (∑ i, generator s n (fun t => vandermonde (Function.update x i t)) (x i)) =
      eigenvalue s n * vandermonde x := HuaPickrell.generator_vandermonde s x

theorem lemma42 :
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∃! P : MarkovSemigroup (Chamber n), IsFiniteHPSemigroup.{u} s n P := HuaPickrell.lemma42.{u}

theorem lemma43 :
  ∀ (s : ℂ) (n : ℕ), 0 < n → ∀ P : MarkovSemigroup (Chamber n),
    IsFiniteHPSemigroup.{u} s n P → IsFeller P := HuaPickrell.lemma43.{u}

theorem proposition44 :
  ∀ (s : ℂ) (n : ℕ), 0 < n → -(1 / 2 : ℝ) < s.re →
    ∀ P : MarkovSemigroup (Chamber n), IsFiniteHPSemigroup.{u} s n P →
      ∃ μ : ProbabilityMeasure (Chamber n), IsFiniteHPLaw s n μ ∧ IsUniqueInvariant P μ := HuaPickrell.proposition44.{u}

theorem theorem51 :
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∀ (P : MarkovSemigroup (Chamber n)) (P' : MarkovSemigroup (Chamber (n + 1)))
      (K : Kernel (Chamber (n + 1)) (Chamber n)),
      IsFiniteHPSemigroup.{u} s n P → IsFiniteHPSemigroup.{u} s (n + 1) P' →
      IsSpectralLink K →
      ∀ (t : Time) (f : C₀(Chamber n, ℝ)) (x : Chamber (n + 1)),
        kernelAction (P'.kernel t) (kernelAction K f) x =
          kernelAction K (kernelAction (P.kernel t) f) x := HuaPickrell.theorem51.{u}

theorem corollary53 :
  ∀ (s : ℂ) (P : FiniteFamily) (links : BoundaryLinks),
    (∀ k, IsFiniteHPSemigroup.{u} s (k + 1) (P k)) →
    (∀ k, IsBoundaryLink (links k)) →
    ∃ Q : MarkovSemigroup Boundary,
      IsFeller Q ∧ BoundaryCompatible links P Q ∧
      (∀ Q' : MarkovSemigroup Boundary,
        IsFeller Q' → BoundaryCompatible links P Q' → Q' = Q) ∧
      (-(1 / 2 : ℝ) < s.re →
        ∃ μ : ProbabilityMeasure Boundary, IsBoundaryHPLaw s links μ ∧ IsUniqueInvariant Q μ) := HuaPickrell.corollary53.{u}

theorem feller_lift :
  ∀ (K : AdjacentLinks) (links : BoundaryLinks) (P : FiniteFamily),
    HasFellerBoundary K links → FiniteCompatible K P → (∀ k, IsFeller (P k)) →
      ∃! Q : MarkovSemigroup Boundary,
        IsFeller Q ∧ ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k) := BoundaryLift.boundaryLiftingInput

end HuaPickrellComparator.Core
