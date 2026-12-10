module

public import HuaPickrell.MatrixProcessInvariant
public import HuaPickrell.MatrixSpectralFeller
public import HuaPickrell.MatrixKernelTransport
public import HuaPickrell.AdditiveEndpoint
import HuaPickrell.MatrixProposition73

public section

open HuaPickrell HuaPickrell.MatrixProcess CauchyMoments MeasureTheory ProbabilityTheory
open MatrixBougerol.HuaPickrellMatrix
open scoped ProbabilityTheory ENNReal BigOperators
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace HuaPickrellComparator.Matrix

theorem lemma71_exists [IsProbabilityMeasure μ]
    (D : MatrixBrownian20 N Ω μ) (s : ℂ) (X₀ : Matrix (Fin N) (Fin N) ℂ)
    (hX₀ : X₀.IsHermitian) :
    ∃ X, IsMatrixSolution20 D s X₀ X := HuaPickrell.MatrixProcess.exists_matrix_solution20 D s X₀ hX₀

theorem lemma71_unique [IsProbabilityMeasure μ]
    {D : MatrixBrownian20 N Ω μ} {s : ℂ} {X₀ : Matrix (Fin N) (Fin N) ℂ}
    {X Y : Time → Ω → Matrix (Fin N) (Fin N) ℂ}
    (SX : IsMatrixSolution20 D s X₀ X) (SY : IsMatrixSolution20 D s X₀ Y) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω := HuaPickrell.MatrixProcess.matrix_solution20_pathwise_unique SX SY

theorem proposition72 (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    IsProbabilityMeasure (matrixHPEntryLaw s N) ∧
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (hP : @IsProbabilityMeasure Ω mΩ P),
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure P := hP
    ∃ (D : MatrixBrownian20 N Ω P) (κ : Time → Kernel (HermitianMatrix N) (HermitianMatrix N)),
      Nonempty (MatrixEquation20KernelsOnBasis D s κ) ∧
      ∀ t, (κ t).Invariant (matrixHPEntryLaw s N) :=
  ⟨matrixHPEntryLaw_isProbabilityMeasure s N hs,
    HuaPickrell.MatrixProcess.exists_matrixEquation20_invariant_kernels s N hs⟩

theorem proposition73 :
  ∀ (s : ℂ) (k : ℕ),
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (hμ : @IsProbabilityMeasure Ω mΩ μ),
      letI : MeasurableSpace Ω := mΩ
      letI : IsProbabilityMeasure μ := hμ
      ∃ (D : MatrixBrownian20 (k + 1) Ω μ)
        (M : MarkovSemigroup (CauchyMoments.HermitianMatrix (k + 1))),
        Nonempty (MatrixEquation20KernelsOnBasis D s M.kernel) ∧ IsFeller M ∧
          (∀ (t : Time) (H : Hermitian (k + 1)),
            ((transportMatrixSemigroup M).kernel t H).map orderedSpectrum =
              (hpMarkovSemigroup s (k + 1) (Nat.succ_pos k)).kernel t (orderedSpectrum H)) ∧
          IsFeller (hpMarkovSemigroup s (k + 1) (Nat.succ_pos k)) := HuaPickrell.MatrixProcess.proposition73

theorem proposition72_density (s : ℂ) (N : ℕ) :
    matrixHPEntryLaw s N = (hermitianEntryMeasure N).withDensity (fun H => ENNReal.ofReal
      ((Matrix.det (hermitianComplexCFC (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian
          (fun x : ℝ => (1 + (x : ℂ) * Complex.I) ^ (-s - (N : ℂ)))) *
        Matrix.det (hermitianComplexCFC (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian
          (fun x : ℝ => (1 - (x : ℂ) * Complex.I) ^ (-star s - (N : ℂ))))).re /
          matrixNormalizer s N)) := matrixHPEntryLaw_eq_detPowers s N

end HuaPickrellComparator.Matrix
