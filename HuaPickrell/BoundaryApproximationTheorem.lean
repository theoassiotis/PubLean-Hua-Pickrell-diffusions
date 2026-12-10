module

public import HuaPickrell.BoundaryApproximation
public import HuaPickrell.BoundaryMatrixRealisation

/-! The statement and proof for arXiv:1703.01813v3, Proposition 5.4,
printed p. 26. It states the paper's equivalent fixed-time weak convergence
of the embedded marginal laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace HuaPickrell.BoundaryApproximation

open HuaPickrell.OrbitalBoundary

/-- Exact measure formulation of Proposition 5.4.

`K` and `links` are the source's spectral and boundary links. The Feller
semigroup `Q` is specified by the intertwining which characterizes the lift.
The initial boundary law is the law corresponding to the coherent finite
initial family. Positive rank `N` is represented by `k + 1`. -/
def Proposition54Type : Prop :=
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
        (𝓝 (boundaryEvolution Q t μ))

/-- Fixed-time weak convergence of the embedded boundary laws. -/
theorem proposition54 : Proposition54Type := by
  intro K links P Q _ hlinks _ _ _ hQ ν _ μ hμ t
  have heq : links = orbitalLink :=
    eq_orbitalLink_of_fourier BoundaryMatrix.boundaryFourierIdentification hlinks
  subst links
  exact evolved_embedded_rows_tendsto_of_compatible P Q hQ ν μ hμ t

end HuaPickrell.BoundaryApproximation
