module

public import HuaPickrell.MatrixReuse.SpectralHuaPickrellMatrixSpectralLaw
public import HuaPickrell.MatrixProcessInvariant
public import HuaPickrell.MatrixKernelTransport

/-! Actual dynamic eigenvalue identification for the matrix equation (20),
from strict starts. The spectral Itô, logarithmic noncollision and Brownian
rotation proof chain is . The clock and parameter are unchanged.
No statement of Lemma 4.3 is an input. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6TransitionKernel MatrixBougerol.FiniteBrownianFiltration

namespace HuaPickrell.MatrixProcess

/-- Increasing spectrum on the native normed Hermitian state. -/
def nativeIncreasingSpectrum {N : ℕ} (H : CauchyMoments.HermitianMatrix N) : Chamber N :=
  MatrixReuse.Finite.huaPickrellMatrixChamber H

@[simp] theorem nativeIncreasingSpectrum_eq_orderedSpectrum {N : ℕ}
    (H : CauchyMoments.HermitianMatrix N) :
    nativeIncreasingSpectrum H = orderedSpectrum (nativeHermitianEquiv N H) := by
  apply Subtype.ext
  rfl

private theorem strictAnti_of_nativeIncreasingSpectrum {N : ℕ}
    {H : CauchyMoments.HermitianMatrix N} (hH : Strict (nativeIncreasingSpectrum H)) :
    StrictAnti (MatrixReuse.Finite.orderedHermitianEigenvalues H) := by
  intro i j hij
  have h := hH (Fin.rev_strictAnti hij)
  simpa only [nativeIncreasingSpectrum, MatrixReuse.Finite.huaPickrellMatrixChamber_apply,
    Fin.rev_rev] using h

section Natural

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (D : MatrixBrownian20 (n+1) Ω P) (s : ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The actual fixed-time spectrum of the original matrix solution is the
finite HP diffusion law on the original clock, from every strict start. -/
theorem matrixEquation20_spectralLaw_of_simple
    (H : CauchyMoments.HermitianMatrix (n+1))
    (X : Time → Ω → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hXa : StronglyAdapted D.filtration X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXH : ∀ t ω, (X t ω).IsHermitian)
    (hX0 : X 0 =ᵐ[P] fun _ => (H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
    (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => equation20Drift s (X t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum D.brownian D.filtration D.adapted D.indep_past X hXa hXc r i j T)
    (hH : Strict (nativeIncreasingSpectrum H)) (T : Time) :
    P.map (fun ω => nativeIncreasingSpectrum (hermitianProjectionState (X T ω))) =
      (hpMarkovSemigroup s (n+1) (Nat.succ_pos n)).kernel T (nativeIncreasingSpectrum H) := by
  apply MatrixReuse.Finite.huaPickrellMatrixSpectralLaw_of_simple D.path D.brownian
    D.coordinate_measurable D.independent_paths s H X hXa hXc hXH hX0
    (by simpa only [equation20Drift_eq_equation6, MatrixBrownian20.filtration] using hXI)
    (strictAnti_of_nativeIncreasingSpectrum hH) T

set_option backward.isDefEq.respectTransparency false in
/-- Receiving strict-start spectral projection for every actual Eq20
kernel family on the supplied independent Brownian basis. -/
theorem matrixEquation20_spectralKernel_of_simple
    {κ : Time → Kernel (CauchyMoments.HermitianMatrix (n+1))
      (CauchyMoments.HermitianMatrix (n+1))}
    (K : MatrixEquation20KernelsOnBasis D s κ)
    (H : CauchyMoments.HermitianMatrix (n+1))
    (hH : Strict (orderedSpectrum (nativeHermitianEquiv (n+1) H))) (T : Time) :
    (κ T H).map (orderedSpectrum ∘ nativeHermitianEquiv (n+1)) =
      (hpMarkovSemigroup s (n+1) (Nat.succ_pos n)).kernel T
        (orderedSpectrum (nativeHermitianEquiv (n+1) H)) := by
  rw [K.actual_law, Measure.map_map]
  · simpa only [Function.comp_def, ← nativeIncreasingSpectrum_eq_orderedSpectrum] using
      matrixEquation20_spectralLaw_of_simple D s H (K.paths H) (K.adapted H) (K.continuous H)
        (K.hermitian H) (K.initial H) (K.equation H)
        (by simpa only [nativeIncreasingSpectrum_eq_orderedSpectrum] using hH) T
  · exact (continuous_orderedSpectrum (n+1)).measurable.comp (nativeHermitianEquiv (n+1)).measurable
  · exact (continuous_hermitianProjectionState (n+1)).measurable.comp
      (((K.adapted H T).mono (D.filtration.le T)).measurable)

set_option backward.isDefEq.respectTransparency false in
/-- Every original Eq20 solution has the HP spectral marginal from a
strict start; no choice of the constructed solution changes this law. -/
theorem IsMatrixSolution20.spectralLaw_of_simple
    (H : CauchyMoments.HermitianMatrix (n+1))
    {Y : Time → Ω → Matrix (Fin (n+1)) (Fin (n+1)) ℂ}
    (S : IsMatrixSolution20 D s (H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) Y)
    (hH : Strict (orderedSpectrum (nativeHermitianEquiv (n+1) H))) (T : Time) :
    P.map (fun ω => orderedSpectrum (nativeHermitianEquiv (n+1)
      (hermitianProjectionState (Y T ω)))) =
      (hpMarkovSemigroup s (n+1) (Nat.succ_pos n)).kernel T
        (orderedSpectrum (nativeHermitianEquiv (n+1) H)) := by
  obtain ⟨κ, ⟨K⟩⟩ := exists_matrixEquation20Kernels_on_basis D s
  have h := matrixEquation20_spectralKernel_of_simple D s K H hH T
  rw [matrixEquation20_kernel_eq_of_solution D K H S T, Measure.map_map] at h
  · exact h
  · exact (continuous_orderedSpectrum (n+1)).measurable.comp (nativeHermitianEquiv (n+1)).measurable
  · exact (continuous_hermitianProjectionState (n+1)).measurable.comp
      (((S.adapted T).mono (D.filtration.le T)).measurable)

end Natural
end HuaPickrell.MatrixProcess
