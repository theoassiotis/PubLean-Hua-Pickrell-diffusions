module

public import HuaPickrell.BrownianBasis
public import MatrixBougerol.Equation6LocalUniqueness

/-! The original matrix equation of arXiv:1703.01813v3, (20), on the
same independent real Brownian coordinates as Matrix Bougerol equation
(6), with the source drift coefficient `-N-2 Re(s)`. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory MatrixOrder ComplexOrder
open scoped Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.Equation6L2Construction MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6LocalUniqueness

namespace HuaPickrell.MatrixProcess

abbrev MatrixDriver20 (N : ℕ) := Fin N × Fin N × Bool

/-- Independent variance-`t` real coordinate paths. The two slots at
each entry are the real and imaginary parts of the source driver. -/
structure MatrixBrownian20 (N : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  path : MatrixDriver20 N → Time → Ω → ℝ
  brownian : ∀ a, IsBrownianReal (path a) μ
  coordinate_measurable : ∀ a t, Measurable (path a t)
  independent_paths : iIndepFun (fun a ω t => path a t ω) μ

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def MatrixBrownian20.filtration (D : MatrixBrownian20 N Ω μ) :=
  naturalFiltration D.coordinate_measurable

theorem MatrixBrownian20.adapted (D : MatrixBrownian20 N Ω μ) (a : MatrixDriver20 N) :
    StronglyAdapted D.filtration (D.path a) :=
  stronglyAdapted_coordinate D.coordinate_measurable a

theorem MatrixBrownian20.indep_past [IsProbabilityMeasure μ] (D : MatrixBrownian20 N Ω μ)
    (a : MatrixDriver20 N) (r t : Time) (hrt : r ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => D.path a t ω - D.path a r ω) inferInstance)
      (D.filtration r) μ :=
  coordinate_increment_indep_past (fun a => (D.brownian a).toIsPreBrownianReal)
    D.coordinate_measurable D.independent_paths a hrt

/-- Literal drift from equation (20), with the trace and imaginary
parameter multiplying the identity matrix. -/
def equation20Drift (s : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((-(N : ℝ) - 2 * s.re : ℝ) : ℂ) • X +
    (Matrix.trace X + ((2 * s.im : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

/-- The Hermitian square-root noise in a single original real driver
direction. Its basis vector is `Eᵢⱼ` or `iEᵢⱼ` according to the slot. -/
def equation20Noise (a : MatrixDriver20 N) (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let E : Matrix (Fin N) (Fin N) ℂ := Matrix.single a.1 a.2.1 (if a.2.2 then Complex.I else 1)
  E * CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) +
    CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) * Eᴴ

theorem equation20Drift_eq_equation6 (s : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) :
    equation20Drift s X = MatrixBougerol.SDECoefficients.drift s X := by
  simp only [equation20Drift, MatrixBougerol.SDECoefficients.drift, Fintype.card_fin,
    add_smul, add_assoc]

theorem equation20Noise_eq_equation6 (a : MatrixDriver20 N) (X : Matrix (Fin N) (Fin N) ℂ) :
    equation20Noise a X = paperDiffusion a X := rfl

/-- An actual continuous Hermitian solution on the original matrix-driver
filtration, with the literal square-root Itô sum and physical drift. -/
structure IsMatrixSolution20 [IsProbabilityMeasure μ] (D : MatrixBrownian20 N Ω μ)
    (s : ℂ) (X₀ : Matrix (Fin N) (Fin N) ℂ)
    (X : Time → Ω → Matrix (Fin N) (Fin N) ℂ) : Prop where
  adapted : StronglyAdapted D.filtration X
  continuous : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)
  hermitian : ∀ᵐ ω ∂μ, ∀ t, (X t ω).IsHermitian
  initial : X 0 =ᵐ[μ] fun _ => X₀
  noiseAdapted : ∀ a r i j, StronglyAdapted D.filtration
    (matrixEntryCoordinate (fun t ω => equation20Noise a (X t ω)) r i j)
  noiseContinuous : ∀ a r i j, ∀ᵐ ω ∂μ, Continuous (fun t =>
    matrixEntryCoordinate (fun t ω => equation20Noise a (X t ω)) r i j t ω)
  equation : ∀ᵐ ω ∂μ, ∀ T r i j,
    matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω -
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
        (fun t ω => equation20Drift s (X t ω)) r i j u.toNNReal ω) =
      ∑ a, continuousLocalIto (D.brownian a) D.filtration (D.adapted a) (D.indep_past a)
        (matrixEntryCoordinate (fun t ω => equation20Noise a (X t ω)) r i j)
        (noiseAdapted a r i j) (noiseContinuous a r i j) T ω

/-- The canonical Eq. (6) residual of the same original solution. -/
theorem IsMatrixSolution20.eq6_residual [IsProbabilityMeasure μ]
    {D : MatrixBrownian20 N Ω μ} {s : ℂ} {X₀ : Matrix (Fin N) (Fin N) ℂ}
    {X : Time → Ω → Matrix (Fin N) (Fin N) ℂ} (S : IsMatrixSolution20 D s X₀ X) :
    ∀ᵐ ω ∂μ, ∀ T r i j,
      matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω -
        (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
          (fun t ω => MatrixBougerol.SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =
        equation6ItoSum D.brownian D.filtration D.adapted D.indep_past
          X S.adapted S.continuous r i j T ω := by
  have h := paper_equation6ItoSum_eq D.brownian D.filtration D.adapted D.indep_past
    X S.adapted S.continuous S.hermitian S.noiseAdapted S.noiseContinuous
  filter_upwards [S.equation, h] with ω he hi T r i j
  have hr := (he T r i j).trans (hi T r i j)
  simpa only [equation20Drift_eq_equation6] using hr

/-- Every deterministic Hermitian start has a global solution in the
natural filtration of the supplied independent matrix Brownian drivers. -/
theorem exists_matrix_solution20 [IsProbabilityMeasure μ]
    (D : MatrixBrownian20 N Ω μ) (s : ℂ) (X₀ : Matrix (Fin N) (Fin N) ℂ)
    (hX₀ : X₀.IsHermitian) :
    ∃ X, IsMatrixSolution20 D s X₀ X := by
  obtain ⟨X, hXa, hXc, hPa, hPc, hH, h0, _, _, hEq⟩ :=
    exists_equation6_l2_solution_natural D.path D.brownian D.coordinate_measurable
      D.independent_paths s X₀ hX₀
  refine ⟨X, ⟨hXa, hXc, Eventually.of_forall (fun ω t => hH t ω), h0, hPa, hPc, ?_⟩⟩
  simpa only [equation20Drift_eq_equation6, equation20Noise_eq_equation6,
    MatrixBrownian20.filtration] using hEq

/-- Pathwise uniqueness on the same original natural Brownian basis for
actual continuous Hermitian solutions, with no state or moment restriction. -/
theorem matrix_solution20_pathwise_unique [IsProbabilityMeasure μ]
    {D : MatrixBrownian20 N Ω μ} {s : ℂ} {X₀ : Matrix (Fin N) (Fin N) ℂ}
    {X Y : Time → Ω → Matrix (Fin N) (Fin N) ℂ}
    (SX : IsMatrixSolution20 D s X₀ X) (SY : IsMatrixSolution20 D s X₀ Y) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω :=
  natural_equation6_pathwise_unique D.path D.brownian D.coordinate_measurable D.independent_paths
    s X₀ X Y SX.adapted SY.adapted SX.continuous SY.continuous SX.hermitian SY.hermitian
    SX.initial SY.initial
    (fun r i j T => SX.eq6_residual.mono fun _ h => h T r i j)
    (fun r i j T => SY.eq6_residual.mono fun _ h => h T r i j)

universe u

/-- Construct the required independent matrix driver from the existing
finite product of standard scalar Brownian paths. -/
theorem exists_matrixBrownian20 (N : ℕ) :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (μ : @Measure Ω m),
      @IsProbabilityMeasure Ω m μ ∧ Nonempty (@MatrixBrownian20 N Ω m μ) := by
  let e := Fintype.equivFin (MatrixDriver20 N)
  obtain ⟨Ω, m, μ, hμ, ⟨D⟩⟩ := exists_brownianBasis.{u} (Fintype.card (MatrixDriver20 N))
  let _ : MeasurableSpace Ω := m
  exact ⟨Ω, m, μ, hμ, ⟨⟨fun a => D.B (e a), fun a => D.brownian (e a),
    fun a t => (((D.adapted (e a)) t).mono (D.filtration.le t)).measurable,
    D.independentPaths.precomp e.injective⟩⟩⟩

end HuaPickrell.MatrixProcess
