module

public import HuaPickrell.MatrixProcessExistence
public import MatrixBougerol.HuaPickrellKernelInvariance
public import MatrixBougerol.HuaPickrellComplexPowers

/-! Proposition 7.2 of arXiv:1703.01813v3. The native matrix construction
uses the coefficient in equation (20), including its trace term, and the
invariant measure has the exact independent-entry Lebesgue density. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal Topology ProbabilityTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.Equation6TransitionKernel MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6LocalUniqueness
open MatrixBougerol.HuaPickrellKernelInvariance MatrixBougerol.HuaPickrellMatrix

namespace HuaPickrell.MatrixProcess

/-- Normalized finite Hua–Pickrell law on the actual Hermitian matrix carrier. -/
def matrixHPEntryLaw (s : ℂ) (N : ℕ) : Measure (HermitianMatrix N) :=
  (hermitianEntryMeasure N).withDensity fun H => ENNReal.ofReal
    ((∏ i : Fin N, MatrixBougerol.scalarWeight s N (H.isHermitian.eigenvalues i)) /
      matrixNormalizer s N)

theorem matrixHPEntryLaw_eq_native (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    matrixHPEntryLaw s N = matrixMeasure s N hs :=
  (matrixMeasure_eq_entryDensity s N hs).symm

theorem matrixHPEntryLaw_isProbabilityMeasure (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    IsProbabilityMeasure (matrixHPEntryLaw s N) :=
  (matrixHPEntryLaw_eq_native s N hs).symm ▸ inferInstanceAs (IsProbabilityMeasure (matrixMeasure s N hs))

/-- The spectral density is the source determinant of principal matrix
powers against the same independent-entry Lebesgue measure. -/
theorem matrixHPEntryLaw_eq_detPowers (s : ℂ) (N : ℕ) :
    matrixHPEntryLaw s N = (hermitianEntryMeasure N).withDensity (fun H => ENNReal.ofReal
      ((Matrix.det (hermitianComplexCFC (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian
          (fun x : ℝ => (1 + (x : ℂ) * Complex.I) ^ (-s - (N : ℂ)))) *
        Matrix.det (hermitianComplexCFC (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian
          (fun x : ℝ => (1 - (x : ℂ) * Complex.I) ^ (-star s - (N : ℂ))))).re /
          matrixNormalizer s N)) := by
  unfold matrixHPEntryLaw
  apply congrArg ((hermitianEntryMeasure N).withDensity)
  funext H
  rw [det_complex_powers_eq_matrixWeight, Complex.ofReal_re, matrixWeight_eq_prod]

private theorem exists_independent_matrix_real_drivers (ι : Type) [Fintype ι] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_hP : @IsProbabilityMeasure Ω mΩ P),
    letI : MeasurableSpace Ω := mΩ
    ∃ B : ι → Time → Ω → ℝ,
      (∀ i, IsBrownianReal (B i) P) ∧ (∀ i t, Measurable (B i t)) ∧
      iIndepFun (fun i ω t => B i t ω) P := by
  let e := Fintype.equivFin ι
  obtain ⟨Ω, mΩ, P, hP, ⟨D⟩⟩ := exists_brownianBasis.{0} (Fintype.card ι)
  let : MeasurableSpace Ω := mΩ
  exact ⟨Ω, mΩ, P, hP, (fun i => D.B (e i)), (fun i => D.brownian (e i)),
    (fun i t => ((D.adapted (e i) t).mono (D.filtration.le t)).measurable),
    D.independentPaths.precomp e.injective⟩

section OnBasis

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (D : MatrixBrownian20 N Ω P)

/-- Actual fixed-time laws of the original matrix entry equations, using
the corrected drift and the native square-root Itô sum. -/
structure MatrixEquation20KernelsOnBasis (s : ℂ)
    (κ : Time → Kernel (HermitianMatrix N) (HermitianMatrix N)) where
  paths : HermitianMatrix N → Time → Ω → Matrix (Fin N) (Fin N) ℂ
  adapted : ∀ H, StronglyAdapted D.filtration (paths H)
  continuous : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => paths H t ω)
  hermitian : ∀ H t ω, (paths H t ω).IsHermitian
  initial : ∀ H, paths H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ)
  equation : ∀ H r i j T, (fun ω => matrixEntryCoordinate (paths H) r i j T ω -
    matrixEntryCoordinate (paths H) r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => equation20Drift s (paths H t ω)) r i j u.toNNReal ω) =ᵐ[P]
    equation6ItoSum D.brownian D.filtration D.adapted D.indep_past
      (paths H) (adapted H) (continuous H) r i j T
  markov : ∀ t, IsMarkovKernel (κ t)
  actual_law : ∀ t H, κ t H = P.map (fun ω => hermitianProjectionState (paths H t ω))
  weak_continuity : ∀ t, Continuous (fun H => hermitianLawAt (P := P) (paths H) t)

/-- The original matrix fixed-time kernel family is realized on every such
independent standard-real-coordinate Brownian basis. -/
theorem exists_matrixEquation20Kernels_on_basis (s : ℂ) :
    ∃ κ, Nonempty (MatrixEquation20KernelsOnBasis D s κ) := by
  obtain ⟨X, hXa, hXc, hXH, hX0, hXI, κ, hκ, hMap, hWeak⟩ :=
    exists_equation6_transition_kernels D.path D.brownian D.coordinate_measurable D.independent_paths s
  exact ⟨κ, ⟨⟨X, hXa, hXc, hXH, hX0,
    (by simpa only [equation20Drift_eq_equation6, MatrixBrownian20.filtration] using hXI), hκ, hMap, hWeak⟩⟩⟩

/-- The invariant kernel evaluates the original square-root Itô solution
of equation (20) on this basis at every fixed deterministic time. -/
theorem matrixEquation20_kernel_eq_of_solution {s : ℂ}
    {κ : Time → Kernel (HermitianMatrix N) (HermitianMatrix N)}
    (K : MatrixEquation20KernelsOnBasis D s κ) (H : HermitianMatrix N)
    {Y : Time → Ω → Matrix (Fin N) (Fin N) ℂ}
    (S : IsMatrixSolution20 D s (H : Matrix (Fin N) (Fin N) ℂ) Y) (T : Time) :
    κ T H = P.map (fun ω => hermitianProjectionState (Y T ω)) := by
  have hEqual := natural_equation6_pathwise_unique D.path D.brownian D.coordinate_measurable D.independent_paths
    s (H : Matrix (Fin N) (Fin N) ℂ) (K.paths H) Y (K.adapted H) S.adapted
    (K.continuous H) S.continuous (Eventually.of_forall fun ω t => K.hermitian H t ω)
    S.hermitian (K.initial H) S.initial
    (by simpa only [equation20Drift_eq_equation6, MatrixBrownian20.filtration] using K.equation H)
    (fun r i j t => S.eq6_residual.mono fun _ h => h t r i j)
  rw [K.actual_law]
  exact Measure.map_congr (hEqual.mono fun _ he => congrArg hermitianProjectionState (he T))

/-- Proposition 7.2 on the actual matrix fixed-time transition kernels.
The measure and auxiliary Brownian processes are constructed, with no
moment or additional parameter hypotheses. -/
theorem proposition72_of_matrixEquation20Kernels {s : ℂ}
    {κ : Time → Kernel (HermitianMatrix N) (HermitianMatrix N)}
    (K : MatrixEquation20KernelsOnBasis D s κ) (hs : (-1 / 2 : ℝ) < s.re) :
    ∀ t, (κ t).Invariant (matrixHPEntryLaw s N) := by
  obtain ⟨Ω', mΩ', Q, hQ, B, hB, mB, hpathB⟩ :=
    exists_independent_matrix_real_drivers (Bool × MatrixDriver20 N)
  let : MeasurableSpace Ω' := mΩ'
  let : IsProbabilityMeasure Q := hQ
  rw [matrixHPEntryLaw_eq_native s N hs]
  exact actual_equation6_kernels_invariant B hB mB hpathB D.path D.brownian D.coordinate_measurable D.independent_paths s
    K.paths K.adapted K.continuous K.hermitian K.initial
    (by simpa only [equation20Drift_eq_equation6, MatrixBrownian20.filtration] using K.equation) κ K.markov K.actual_law hs

end OnBasis

/-- The exact invariant probability is realized by an actual matrix
transition kernel on a constructed independent Brownian basis. -/
theorem exists_matrixEquation20_invariant_kernels (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (hP : @IsProbabilityMeasure Ω mΩ P),
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure P := hP
    ∃ (D : MatrixBrownian20 N Ω P) (κ : Time → Kernel (HermitianMatrix N) (HermitianMatrix N)),
      Nonempty (MatrixEquation20KernelsOnBasis D s κ) ∧
      ∀ t, (κ t).Invariant (matrixHPEntryLaw s N) := by
  obtain ⟨Ω, mΩ, P, hP, ⟨D⟩⟩ := exists_matrixBrownian20.{0} N
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := hP
  obtain ⟨κ, ⟨K⟩⟩ := exists_matrixEquation20Kernels_on_basis D s
  exact ⟨Ω, mΩ, P, hP, D, κ, ⟨K⟩, proposition72_of_matrixEquation20Kernels D K hs⟩

end HuaPickrell.MatrixProcess
