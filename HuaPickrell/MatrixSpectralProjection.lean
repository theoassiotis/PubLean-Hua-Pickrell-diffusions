module

public import HuaPickrell.MatrixSpectralFeller
public import HuaPickrell.BoundaryHP
public import HuaPickrell.FinitePaths

/-! The extension of the spectral identification to repeated-eigenvalue
starts. Only the strict-start dynamic identity is required once the
matrix fixed-time laws are weakly continuous. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ZeroAtInfty
open HuaPickrell.BoundaryMatrix

namespace HuaPickrell.MatrixProcess

/-- The all-start kernel identity follows from the simple-spectrum identity
and weak continuity of the actual fixed-time matrix laws. -/
theorem spectralProjection_of_strict_of_continuous {n : ℕ}
    (κ : Time → Kernel (Hermitian n) (Hermitian n)) (hκ : ∀ t, IsMarkovKernel (κ t))
    (hWeak : ∀ (t : Time) (f : C₀(Hermitian n, ℝ)),
      Continuous (kernelAction (κ t) f))
    (P : MarkovSemigroup (Chamber n))
    (hContinuous : ∀ (t : Time) (f : C₀(Chamber n, ℝ)), Continuous (kernelAction (P.kernel t) f))
    (hStrict : ∀ t H, Strict (orderedSpectrum H) →
      (κ t H).map orderedSpectrum = P.kernel t (orderedSpectrum H)) :
    ∀ t H, (κ t H).map orderedSpectrum = P.kernel t (orderedSpectrum H) := by
  intro t H
  let _ := hκ t
  let _ := P.isMarkov t
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g := BoundaryLift.compactToC0 f
  let e := orderedSpectrumCocompact n
  let I (A : Hermitian n) := kernelAction (κ t) (g.comp e) A
  let J (A : Hermitian n) := kernelAction (P.kernel t) g (orderedSpectrum A)
  have hI : Continuous I := hWeak t (g.comp e)
  have hJ : Continuous J := (hContinuous t g).comp (continuous_orderedSpectrum n)
  have hMap (A : Hermitian n) : ∫ y, g y ∂(κ t A).map orderedSpectrum = I A :=
    integral_map_of_stronglyMeasurable (continuous_orderedSpectrum n).measurable
      (f := fun y : Chamber n => g y) g.continuous.stronglyMeasurable
  have hSimple (A : Hermitian n) (hA : Strict (orderedSpectrum A)) : I A = J A := by
    rw [← hMap, hStrict t A hA]
    rfl
  have hSpectrum : BoundaryMatrix.spectrum (orderedDiagonal (orderedSpectrum H)) = BoundaryMatrix.spectrum H :=
    (OrbitalBoundary.rowHomeomorph n).injective (orderedSpectrum_orderedDiagonal (orderedSpectrum H))
  obtain ⟨U, hU⟩ := (spectrum_eq_iff_conjugate _ _).mp hSpectrum
  let z (y : Chamber n) := conjugate U (orderedDiagonal y)
  have hz : Continuous z := (continuous_conjugate n).comp
    (continuous_const.prodMk (continuous_orderedDiagonal n))
  have hRead (y : Chamber n) : orderedSpectrum (z y) = y := by
    change (OrbitalBoundary.rowHomeomorph n) (BoundaryMatrix.spectrum (conjugate U (orderedDiagonal y))) = y
    rw [spectrum_conjugate]
    exact orderedSpectrum_orderedDiagonal y
  have he : I ∘ z = J ∘ z := by
    apply Continuous.ext_on (dense_setOf_strict n) (hI.comp hz) (hJ.comp hz)
    intro y hy
    apply hSimple
    rw [hRead]
    exact hy
  have hEq := congrFun he (orderedSpectrum H)
  change I (conjugate U (orderedDiagonal (orderedSpectrum H))) =
    J (conjugate U (orderedDiagonal (orderedSpectrum H))) at hEq
  rw [hU] at hEq
  change (∫ y, g y ∂(κ t H).map orderedSpectrum) = J H
  exact (hMap H).trans hEq

/-- A Feller row family supplies the continuity needed for the extension. -/
theorem spectralProjection_of_strict {n : ℕ}
    (κ : Time → Kernel (Hermitian n) (Hermitian n)) (hκ : ∀ t, IsMarkovKernel (κ t))
    (hWeak : ∀ (t : Time) (f : C₀(Hermitian n, ℝ)), Continuous (kernelAction (κ t) f))
    (P : MarkovSemigroup (Chamber n)) (hF : IsFeller P)
    (hStrict : ∀ t H, Strict (orderedSpectrum H) →
      (κ t H).map orderedSpectrum = P.kernel t (orderedSpectrum H)) :
    ∀ t H, (κ t H).map orderedSpectrum = P.kernel t (orderedSpectrum H) := by
  apply spectralProjection_of_strict_of_continuous κ hκ hWeak P _ hStrict
  intro t f
  obtain ⟨u, hu, _⟩ := hF f
  rw [← funext (hu t)]
  exact (u t).continuous

end HuaPickrell.MatrixProcess
