module

public import HuaPickrell.BoundaryMatrixRealisation
public import OrbitalBeta.Foundations.FinitePrefixCompactness
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.ContinuousMap.CocompactMap

/-! The spectral map and the diagonal section used in the alternative
Feller proof in §7. The continuity argument uses bounded eigenvalues and
characteristic coefficients, as in `OV.HermitianSpectrum` at `76bdc63`. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Finset Matrix
open scoped Topology
open OrbitalBeta.Draft OrbitalBeta.Foundations HuaPickrell.BoundaryMatrix

namespace HuaPickrell.MatrixProcess

private def entryNormSum {n : ℕ} (H : Hermitian n) : ℝ := ∑ i, ∑ j, ‖H.val i j‖

private theorem continuous_entryNormSum (n : ℕ) : Continuous (@entryNormSum n) := by
  change Continuous (fun H : Hermitian n => ∑ i : Fin n, ∑ j : Fin n, ‖H.val i j‖)
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have h : Continuous (Subtype.val : Hermitian n → Matrix (Fin n) (Fin n) ℂ) := continuous_subtype_val
  exact (h.matrix_elem i j).norm

private theorem spectrum_abs_le_entryNormSum {n : ℕ} (A : Hermitian n) (i : Fin n) :
    |(BoundaryMatrix.spectrum A).val i| ≤ entryNormSum A := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let j := Fin.cast (Fintype.card_fin n).symm i
  let k := e j
  have he : (BoundaryMatrix.spectrum A).val i = A.property.eigenvalues k := by
    change A.property.eigenvalues₀ j = A.property.eigenvalues₀ (e.symm (e j))
    rw [e.symm_apply_apply]
  rw [he]
  have hmem : (A.property.eigenvalues k : ℂ) ∈ _root_.spectrum ℂ A.val := by
    rw [A.property.spectrum_eq_image_range]
    exact ⟨_, ⟨k, rfl⟩, rfl⟩
  have hlin : (A.property.eigenvalues k : ℂ) ∈ _root_.spectrum ℂ (Matrix.toLin' A.val) := by
    change (A.property.eigenvalues k : ℂ) ∈
      _root_.spectrum ℂ ((Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin n))) A.val)
    rwa [AlgEquiv.spectrum_eq]
  obtain ⟨r, hr⟩ := eigenvalue_mem_ball (Module.End.HasEigenvalue.of_mem_spectrum hlin)
  simp only [Metric.mem_closedBall, dist_eq_norm] at hr
  have hrow : ‖(A.property.eigenvalues k : ℂ)‖ ≤ ∑ j, ‖A.val r j‖ := by
    calc
      _ ≤ ‖(A.property.eigenvalues k : ℂ) - A.val r r‖ + ‖A.val r r‖ := norm_le_norm_sub_add _ _
      _ ≤ (∑ j ∈ univ.erase r, ‖A.val r j‖) + ‖A.val r r‖ := by linarith only [hr]
      _ = _ := Finset.sum_erase_add _ _ (mem_univ r)
  have htotal : (∑ j, ‖A.val r j‖) ≤ entryNormSum A :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (mem_univ r)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hrow.trans htotal

/-- The full ordered Hermitian spectrum is continuous at every start,
including a repeated eigenvalue. -/
theorem continuous_spectrum (n : ℕ) : Continuous (@BoundaryMatrix.spectrum n) := by
  apply continuous_iff_continuousAt.mpr
  intro H
  let B := entryNormSum H + 1
  have hb : ∀ᶠ A in 𝓝 H, BoundaryMatrix.spectrum A ∈ rowIntervalBox n (-B) B := by
    filter_upwards [((continuous_entryNormSum n).tendsto H).eventually_le_const (lt_add_one _)] with A hA
    exact ⟨fun i => (abs_le.mp ((spectrum_abs_le_entryNormSum A i).trans hA)).1,
      fun i => (abs_le.mp ((spectrum_abs_le_entryNormSum A i).trans hA)).2⟩
  apply (isCompact_rowIntervalBox n (-B) B).tendsto_nhds_of_unique_mapClusterPt hb
  intro x _ hx
  apply rowCoefficients_injective n
  have hc := hx.continuousAt_comp (continuous_rowCoefficients n).continuousAt
  have hT : Tendsto (rowCoefficients ∘ BoundaryMatrix.spectrum) (𝓝 H)
      (𝓝 (rowCoefficients (BoundaryMatrix.spectrum H))) := by
    apply tendsto_pi_nhds.mpr
    intro d
    simpa only [Function.comp_def, rowCoefficients_spectrum] using
      (Complex.continuous_re.comp ((CauchyMoments.continuous_matrix_charpoly_coeff n d).comp
        continuous_subtype_val)).tendsto H
  exact eq_of_nhds_neBot (hc.clusterPt.mono hT)

theorem continuous_orderedSpectrum (n : ℕ) : Continuous (@orderedSpectrum n) :=
  (OrbitalBoundary.rowHomeomorph n).continuous.comp (continuous_spectrum n)

/-- The spectrum has compact inverse images because each spectral fibre
is the unitary orbit of its diagonal matrix. -/
theorem isCompact_preimage_spectrum {n : ℕ} {K : Set (Row n)} (hK : IsCompact K) :
    IsCompact (BoundaryMatrix.spectrum ⁻¹' K) := by
  let f (p : UnitaryMatrix n × Row n) := conjugate p.1 (diagonal p.2.val)
  have hf : Continuous f := (continuous_conjugate n).comp
    (f := fun p : UnitaryMatrix n × Row n => (p.1, BoundaryMatrix.diagonal p.2.val))
    (continuous_fst.prodMk
      ((BoundaryMatrix.continuous_diagonal n).comp (continuous_subtype_val.comp continuous_snd)))
  have he : BoundaryMatrix.spectrum ⁻¹' K = f '' (Set.univ ×ˢ K) := by
    ext H
    constructor
    · intro hH
      obtain ⟨U, hU⟩ := (spectrum_eq_iff_conjugate (diagonal (BoundaryMatrix.spectrum H).val) H).mp
        (spectrum_diagonal (BoundaryMatrix.spectrum H))
      exact ⟨(U, BoundaryMatrix.spectrum H), ⟨mem_univ _, hH⟩, hU⟩
    · rintro ⟨⟨U, x⟩, ⟨_, hx⟩, rfl⟩
      simpa [f] using hx
  rw [he]
  exact (isCompact_univ.prod hK).image hf

theorem isCompact_preimage_orderedSpectrum {n : ℕ} {K : Set (Chamber n)} (hK : IsCompact K) :
    IsCompact (orderedSpectrum ⁻¹' K) := by
  change IsCompact (BoundaryMatrix.spectrum ⁻¹' ((OrbitalBoundary.rowHomeomorph n) ⁻¹' K))
  exact isCompact_preimage_spectrum ((OrbitalBoundary.rowHomeomorph n).isCompact_preimage.mpr hK)

/-- The spectral pullback sends a function vanishing at infinity on the
chamber to a function vanishing at infinity on Hermitian matrices. -/
def orderedSpectrumCocompact (n : ℕ) : CocompactMap (Hermitian n) (Chamber n) where
  toFun := orderedSpectrum
  continuous_toFun := continuous_orderedSpectrum n
  cocompact_tendsto' := Filter.hasBasis_cocompact.tendsto_right_iff.mpr fun _ hK =>
    (isCompact_preimage_orderedSpectrum hK).compl_mem_cocompact

end HuaPickrell.MatrixProcess
