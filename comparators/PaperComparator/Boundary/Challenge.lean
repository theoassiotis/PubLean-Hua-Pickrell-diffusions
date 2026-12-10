module

public import PaperComparator.Boundary.Objects
public import HuaPickrell.BoundaryApproximation
public import HuaPickrell.DysonGaussianIdentification
public import HuaPickrell.DysonGaussianKernelsSemigroup
public import HuaPickrell.DysonBoundaryFlow
public import HuaPickrell.AdditiveEndpoint
public import HuaPickrell.FiniteInvariant

public section

open HuaPickrell HuaPickrell.BoundaryApproximation HuaPickrell.OrbitalBoundary
open HuaPickrell.Dyson InterlacingDiffusions Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ZeroAtInfty
namespace HuaPickrellComparator.Boundary

theorem corollary52 (s : ℂ) (hs : -(1 / 2 : ℝ) < s.re) :
    Coherent orbitalAdjacent (fun k => finiteHPLaw s (k + 1) (Nat.succ_pos k) hs) := by
  sorry

theorem canonical_corollary53 (s : ℂ) :
    ∃ Q : MarkovSemigroup Boundary,
      IsFeller Q ∧ BoundaryCompatible OrbitalBoundary.orbitalLink (fun k => hpMarkovSemigroup s (k+1) (Nat.succ_pos k)) Q ∧
      (∀ Q' : MarkovSemigroup Boundary,
        IsFeller Q' → BoundaryCompatible OrbitalBoundary.orbitalLink (fun k => hpMarkovSemigroup s (k+1) (Nat.succ_pos k)) Q' → Q' = Q) ∧
      (-(1 / 2 : ℝ) < s.re →
        ∃ μ : MeasureTheory.ProbabilityMeasure Boundary,
          IsBoundaryHPLaw s OrbitalBoundary.orbitalLink μ ∧ IsUniqueInvariant Q μ) := by
  sorry

theorem proposition54 :
  ∀ (K : AdjacentLinks) (links : BoundaryLinks) (P : FiniteFamily)
    (Q : MarkovSemigroup Boundary),
    (∀ k, IsSpectralLink (K k)) →
    (∀ k, IsBoundaryLink (links k)) →
    (∀ k, IsFeller (P k)) →
    FiniteCompatible K P →
    IsFeller Q →
    BoundaryCompatible links P Q →
    ∀ (ν : LevelLaws), Coherent K ν →
    ∀ (μ : ProbabilityMeasure Boundary), ProjectsTo links μ ν →
    ∀ t : Time,
      Tendsto (fun k => (BoundaryLift.evolve P t ν k).map (rowEmbedding k)) atTop
        (𝓝 (boundaryEvolution Q t μ)) := by
  sorry

theorem dyson_finite_intertwining (C : GaussianClock) :
    FiniteCompatible SpectralLink.kernel C.rowSemigroup := by
  sorry

theorem dyson_boundary_lift (C : GaussianClock) :
    ∃! Q : MarkovSemigroup Boundary, IsFeller Q ∧
      ∀ k t, (orbitalLink k).comp (Q.kernel t) = ((C.rowSemigroup k).kernel t).comp (orbitalLink k) := by
  sorry

theorem brownianRow_kernel_strict (k : ℕ) (t : Time) (ht : 0 < t)
    (x : StrictY (k+1)) :
    (brownianClock.rowSemigroup k).kernel t ⟨x.val,x.property.monotone⟩ =
      (gaussianDyson (k+1) t x).map (fun y => (⟨y.val,y.property.monotone⟩ : Chamber (k+1))) := by
  sorry

theorem ornsteinUhlenbeckRow_kernel_strict (c : ℝ) (hc : 0 < c) (k : ℕ)
    (t : Time) (ht : 0 < t) (x : StrictY (k+1)) :
    ((ornsteinUhlenbeckClock c hc).rowSemigroup k).kernel t ⟨x.val,x.property.monotone⟩ =
      (gaussianDyson (k+1) (ouVariance c t) (dilateStrictRow (ouScale c t) (ouScale_pos c t) x)).map
        (fun y => (⟨y.val,y.property.monotone⟩ : Chamber (k+1))) := by
  sorry

theorem proposition55 (t : Time) (w : Boundary) :
    let z := brownianClock.flow t w
    brownianClock.boundarySemigroup.kernel t w = Measure.dirac z ∧
      z.val.1 = w.val.1 ∧ z.val.2.1 = w.val.2.1 ∧ z.val.2.2.1 = w.val.2.2.1 ∧
      z.gamma2 = w.gamma2 + (t : ℝ) := by
  sorry

theorem brownianBoundary_no_invariant :
    ¬ ∃ ν : ProbabilityMeasure Boundary, IsInvariant brownianClock.boundarySemigroup ν := by
  sorry

theorem ornsteinUhlenbeck_boundary_coordinates (c : ℝ) (hc : 0 < c)
    (t : Time) (w : Boundary) :
    let C := ornsteinUhlenbeckClock c hc
    let z := C.flow t w
    C.boundarySemigroup.kernel t w = Measure.dirac z ∧
      z.val.1 = (fun i => Real.exp (-c*(t : ℝ)) * w.val.1 i) ∧
      z.val.2.1 = (fun i => Real.exp (-c*(t : ℝ)) * w.val.2.1 i) ∧
      z.val.2.2.1 = Real.exp (-c*(t : ℝ)) * w.val.2.2.1 ∧
      z.gamma2 = Real.exp (-2*c*(t : ℝ)) * w.gamma2 +
        (1 - Real.exp (-2*c*(t : ℝ))) / (2*c) := by
  sorry

theorem ornsteinUhlenbeckBoundary_unique_invariant {c : ℝ} (hc : 0 < c) :
    IsUniqueInvariant (ornsteinUhlenbeckClock c hc).boundarySemigroup (equilibriumBoundaryLaw c) := by
  sorry

theorem tendsto_ornsteinUhlenbeck_flow {c : ℝ} (hc : 0 < c) (w : Boundary) :
    Tendsto (fun t => (ornsteinUhlenbeckClock c hc).flow t w) atTop
      (𝓝 (gaussianPoint (equilibriumVariance c))) := by
  sorry

theorem ornsteinUhlenbeckRow_unique_invariant {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IsUniqueInvariant ((ornsteinUhlenbeckClock c hc).rowSemigroup k)
      (equilibriumRowLaw k (equilibriumVariance c)) := by
  sorry

theorem ornsteinUhlenbeckRow_equilibrium_entryLaw (c : ℝ) (hc : 0 < c) (k : ℕ) :
    (equilibriumRowLaw k (equilibriumVariance c) : Measure (Chamber (k+1))) =
      (DysonReuse.denseGUEEntryLaw (k+1) 0 (1 / (2*c))).map
        (orderedSpectrum ∘ MatrixProcess.nativeHermitianEquiv (k+1)) := by
  sorry

end HuaPickrellComparator.Boundary
