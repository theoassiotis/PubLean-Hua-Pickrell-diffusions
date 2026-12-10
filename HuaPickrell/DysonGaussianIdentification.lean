module

public import HuaPickrell.DysonGaussianKernels
public import HuaPickrell.DysonSpectralIdentification
public import HuaPickrell.DysonReuse.GUETranslation
public import CauchyMoments.HermitianMeasureInvariance

/-! The positive-time pure Gaussian corner noise has the original
Dyson entry-law normalization. The static spectral bridge then identifies
the affine row kernel from every simple start. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped Topology NNReal ENNReal ProbabilityTheory
open OrbitalBeta CauchyMoments InterlacingDiffusions
open HuaPickrell.BoundaryMatrix HuaPickrell.MatrixProcess HuaPickrell.DysonReuse

namespace HuaPickrell.Dyson

theorem denseGUEEntryLaw_zero_conjugate {N : ℕ} (q : Time) (hq : 0 < q)
    (U : UnitaryMatrix N) :
    (denseGUEEntryLaw N 0 q).map (hermitianConjugate U) = denseGUEEntryLaw N 0 q := by
  let c := ENNReal.ofReal (denseSourceGaussianConstant N (0 : Fin N → ℝ) q)
  have hDensity : denseGUEEntryLaw N 0 q = (hermitianEntryMeasure N).withDensity
      (fun H => c * denseWegnerGaussianRadial (q : ℝ) H) := by
    refine (denseGUEEntryLaw_eq_withDensity_source N 0 (NNReal.coe_pos.mpr hq)).trans ?_
    congr 1
    funext H
    have h : denseSourceTilt (fun i => (0 : Fin N → ℝ) i / (q : ℝ)) H = 1 := by
      simp [denseSourceTilt]
    rw [h, mul_one]
    rfl
  rw [hDensity]
  apply map_hermitianEntryMeasure_withDensity_conjugate
  · exact measurable_const.mul (measurable_denseWegnerGaussianRadial (q : ℝ))
  · intro V H
    exact congrArg (c * ·) (denseWegnerGaussianRadial_classFunction (q : ℝ) V H)

theorem denseGUEEntryLaw_zero_invariant {N : ℕ} (q : Time) (hq : 0 < q) :
    UnitarilyInvariant ((denseGUEEntryLaw N 0 q).map (nativeHermitianEquiv N)) := by
  intro U
  let e := nativeHermitianEquiv N
  have he : conjugate U ∘ e = e ∘ hermitianConjugate U := by
    funext H
    apply Subtype.ext
    rfl
  rw [Measure.map_map (measurable_conjugate U) e.measurable, he,
    ← Measure.map_map e.measurable (measurable_hermitianConjugate U),
    denseGUEEntryLaw_zero_conjugate q hq U]

theorem denseGUEEntryLaw_zero_diagonal (N : ℕ) (q : Time) :
    ((denseGUEEntryLaw N 0 q).map (nativeHermitianEquiv N)).map realDiagonal =
      Measure.pi (fun _ : Fin N => gaussianReal 0 q) := by
  let e := nativeHermitianEquiv N
  let d := hermitianCoordinateMeasurableEquiv N
  have he : ((realDiagonal ∘ e) ∘ d.symm) = (Prod.fst : HermitianCoordinates N → Fin N → ℝ) := by
    funext z
    change (hermitianToCoordinates (d.symm z)).1 = z.1
    rw [← hermitianCoordinateMeasurableEquiv_apply, MeasurableEquiv.apply_symm_apply]
  rw [Measure.map_map (measurable_realDiagonal N) e.measurable,
    denseGUEEntryLaw,
    Measure.map_map ((measurable_realDiagonal N).comp e.measurable)
      d.symm.measurable, he]
  unfold denseGUEEntryCoordinateLaw
  simpa only [Pi.zero_apply, Real.toNNReal_coe] using
    (measurePreserving_fst (μ := Measure.pi (fun _ : Fin N => gaussianReal 0 q))
    (ν := Measure.pi fun _ : HermitianUpperIndex N =>
      (gaussianReal 0 ((q : ℝ)/2).toNNReal).prod (gaussianReal 0 ((q : ℝ)/2).toNNReal))).map_eq

/-- The pure corner in the parameterization of the boundary is the actual
Hermitian Gaussian of variance `q` on the diagonal and `q/2` in each real
off-diagonal direction. -/
theorem gaussianCorner_eq_denseGUEEntryLaw (k : ℕ) (q : Time) (hq : 0 < q) :
    (gaussianCorner k q : Measure (Hermitian (k+1))) =
      (denseGUEEntryLaw (k+1) 0 q).map (nativeHermitianEquiv (k+1)) := by
  let μ := (denseGUEEntryLaw (k+1) 0 q).map (nativeHermitianEquiv (k+1))
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (nativeHermitianEquiv (k+1)).measurable.aemeasurable).mpr
      inferInstance
  let ν : ProbabilityMeasure (Hermitian (k+1)) := ⟨μ, hprob⟩
  have hν : IsBoundaryMatrixLaw (gaussianPoint q) ν := by
    intro T
    change (∫ H : Hermitian (k+1),
      Complex.exp (Complex.I * ((Matrix.trace (T.val * H.val)).re : ℂ)) ∂μ) = _
    rw [integral_trace_char_eq_jointDiagonal μ (denseGUEEntryLaw_zero_invariant q hq) T,
      denseGUEEntryLaw_zero_diagonal, jointDiagonalFourier, charFunDual_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [charFunDual_real_eq_charFun, charFun_gaussianReal, characteristic_gaussianPoint]
    simp [jointDiagonalLinearForm, ContinuousLinearMap.comp_apply, Pi.single_apply, mul_ite, neg_div]
  have h := OrbitalBoundary.boundaryMatrixLaw_unique
    (boundaryMatrixProbability_fourier k (gaussianPoint q)) hν
  exact congrArg (fun p : ProbabilityMeasure (Hermitian (k+1)) => (p : Measure (Hermitian (k+1)))) h

/-- Positive dilation of a strictly ordered source row. The variance of its
Gaussian evolution is still `q` in the original time units. -/
def dilateStrictRow {N : ℕ} (a : Time) (ha : 0 < a) (x : StrictY N) : StrictY N :=
  ⟨fun i => (a : ℝ) * x.val i,
    fun _ _ hij => mul_lt_mul_of_pos_left (x.property hij) (NNReal.coe_pos.mpr ha)⟩

theorem affineMatrix_nativeDiagonal_eq_native_shift {N : ℕ} (a : Time) (x : Chamber N) :
    (fun G => affineMatrix a (nativeHermitianEquiv N (CauchyMoments.hermitianDiagonal x.val)) G) ∘
        nativeHermitianEquiv N =
      nativeHermitianEquiv N ∘
        (fun G => CauchyMoments.hermitianDiagonal (fun i => (a : ℝ) * x.val i) + G) := by
  funext G
  apply Subtype.ext
  change (a : ℝ) • (CauchyMoments.hermitianDiagonal x.val).val + G.val =
    (CauchyMoments.hermitianDiagonal (fun i => (a : ℝ) * x.val i)).val + G.val
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [CauchyMoments.hermitianDiagonal, Complex.real_smul, Complex.ofReal_mul]
  · simp [CauchyMoments.hermitianDiagonal, hij]

/-- The actual affine row kernel agrees with the normalized Dyson
transition from a strictly ordered start at every positive variance. -/
theorem rowGaussianKernel_eq_gaussianDyson_of_strict (k : ℕ) (a q : Time)
    (ha : 0 < a) (hq : 0 < q) (x : StrictY (k+1)) :
    rowGaussianKernel k a q ⟨x.val, x.property.monotone⟩ =
      (gaussianDyson (k+1) q (dilateStrictRow a ha x)).map
        (fun y => (⟨y.val, y.property.monotone⟩ : Chamber (k+1))) := by
  let hX : Chamber (k+1) := ⟨x.val, x.property.monotone⟩
  let e := nativeHermitianEquiv (k+1)
  let L : CauchyMoments.HermitianMatrix (k+1) → CauchyMoments.HermitianMatrix (k+1) :=
    fun G => CauchyMoments.hermitianDiagonal (fun i => (a : ℝ) * x.val i) + G
  have hL : Measurable L := measurable_const.add measurable_id
  let H := e (CauchyMoments.hermitianDiagonal hX.val)
  have hSpectrum : orderedSpectrum H = hX := by
    rw [← denseWegnerAscendingSpectrumSubtype_eq_orderedSpectrum]
    apply Subtype.ext
    exact denseWegnerAscendingSpectrum_diagonal_of_monotone hX.val hX.property
  have hProj := matrixGaussianKernel_spectrum k a q H
  rw [hSpectrum] at hProj
  have hRm : Measurable (fun G => affineMatrix a H G) := measurable_affineMatrix_right a H
  have hSm := (continuous_orderedSpectrum (k+1)).measurable
  change rowGaussianKernel k a q hX = _
  rw [← hProj, matrixGaussianKernel_apply, gaussianCorner_eq_denseGUEEntryLaw k q hq,
    Measure.map_map hRm e.measurable, affineMatrix_nativeDiagonal_eq_native_shift,
    ← Measure.map_map e.measurable hL, denseGUEEntryLaw_translate, Measure.map_map hSm e.measurable]
  simpa only [Real.toNNReal_coe, dilateStrictRow, e] using
    denseGUEEntryLaw_orderedSpectrum (dilateStrictRow a ha x) (NNReal.coe_pos.mpr hq)

end HuaPickrell.Dyson
