module

public import HuaPickrell.MatrixSpectrumTopology
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! The descent argument of Proposition 7.3. The claim on the actual
matrix evolution also requires identification of its spectral kernels,
which is stated explicitly at the interface below. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ZeroAtInfty
open HuaPickrell.BoundaryMatrix

namespace HuaPickrell.MatrixProcess

/-- The diagonal section of the full ascending spectral map. -/
def orderedDiagonal {n : ℕ} (x : Chamber n) : Hermitian n :=
  BoundaryMatrix.diagonal ((OrbitalBoundary.rowHomeomorph n).symm x).val

theorem continuous_orderedDiagonal (n : ℕ) : Continuous (@orderedDiagonal n) :=
  (continuous_diagonal n).comp (continuous_subtype_val.comp (OrbitalBoundary.rowHomeomorph n).symm.continuous)

@[simp] theorem orderedSpectrum_orderedDiagonal {n : ℕ} (x : Chamber n) :
    orderedSpectrum (orderedDiagonal x) = x := by
  change (OrbitalBoundary.rowHomeomorph n)
    (BoundaryMatrix.spectrum (BoundaryMatrix.diagonal ((OrbitalBoundary.rowHomeomorph n).symm x).val)) = x
  rw [spectrum_diagonal, Homeomorph.apply_symm_apply]

theorem isCompact_preimage_orderedDiagonal {n : ℕ} {K : Set (Hermitian n)} (hK : IsCompact K) :
    IsCompact (orderedDiagonal ⁻¹' K) := by
  apply (hK.image (continuous_orderedSpectrum n)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_orderedDiagonal n))
  intro x hx
  exact ⟨orderedDiagonal x, hx, orderedSpectrum_orderedDiagonal x⟩

def orderedDiagonalCocompact (n : ℕ) : CocompactMap (Chamber n) (Hermitian n) where
  toFun := orderedDiagonal
  continuous_toFun := continuous_orderedDiagonal n
  cocompact_tendsto' := Filter.hasBasis_cocompact.tendsto_right_iff.mpr fun _ hK =>
    (isCompact_preimage_orderedDiagonal hK).compl_mem_cocompact

/-- Exact dynamic compatibility of the matrix and eigenvalue transition
measures, including at repeated-eigenvalue starts. -/
def HasSpectralProjection {n : ℕ} (M : MarkovSemigroup (Hermitian n))
    (P : MarkovSemigroup (Chamber n)) : Prop :=
  ∀ t H, (M.kernel t H).map orderedSpectrum = P.kernel t (orderedSpectrum H)

/-- The source's descent of the Feller property. This uses properness of
the spectral map, the diagonal section, and the dynamic projection law. -/
theorem spectralFeller_of_matrixFeller {n : ℕ} (M : MarkovSemigroup (Hermitian n))
    (P : MarkovSemigroup (Chamber n)) (hM : IsFeller M) (hProjection : HasSpectralProjection M P) :
    IsFeller P := by
  intro f
  let e := orderedSpectrumCocompact n
  let d := orderedDiagonalCocompact n
  obtain ⟨v, hv, hLim⟩ := hM (f.comp e)
  let R : C₀(Hermitian n, ℝ) →L[ℝ] C₀(Chamber n, ℝ) :=
    (ZeroAtInftyContinuousMap.compLinearMap d).mkContinuous 1 (fun g => by
      rw [one_mul]
      change ‖(g.comp d).toBCF‖ ≤ ‖g.toBCF‖
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
        g.toBCF.norm_coe_le_norm (d x))
  have hR : R (f.comp e) = f := by
    ext x
    change f (orderedSpectrum (orderedDiagonal x)) = f x
    rw [orderedSpectrum_orderedDiagonal]
  refine ⟨fun t => R (v t), ?_, hR ▸ (R.continuous.tendsto _).comp hLim⟩
  intro t x
  change v t (orderedDiagonal x) = kernelAction (P.kernel t) f x
  rw [hv t (orderedDiagonal x)]
  unfold kernelAction
  have hproj := hProjection t (orderedDiagonal x)
  rw [orderedSpectrum_orderedDiagonal] at hproj
  rw [← hproj]
  exact (integral_map_of_stronglyMeasurable (μ := M.kernel t (orderedDiagonal x))
    (continuous_orderedSpectrum n).measurable
    (f := fun y : Chamber n => f y) f.continuous.stronglyMeasurable).symm

end HuaPickrell.MatrixProcess
