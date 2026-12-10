module

public import HuaPickrell.MatrixKernelTransport
public import HuaPickrell.MatrixSpectralProjection
public import HuaPickrell.MatrixEigenvalueLaw
public import HuaPickrell.MatrixProcessFeller
public import HuaPickrell.AdditiveEndpoint
public import HuaPickrell.FinitePathEstimates

/-! The source's matrix proof of finite Feller continuity. The approximation
at tied starts uses synchronous stability of the realized row diffusion. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ZeroAtInfty

namespace HuaPickrell.MatrixProcess

/-- The original row kernels are continuous in their start by synchronous
stability, independently of the finite Feller theorem. -/
theorem continuous_hpKernelAction_of_paths (s : ℂ) {n : ℕ} (hn : 0 < n)
    (t : Time) (f : C₀(Chamber n, ℝ)) :
    Continuous (kernelAction ((hpMarkovSemigroup s n hn).kernel t) f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := continuousAt_kernelAction_of_realizesHPSDE.{0}
    (realizes_hpMarkovSemigroup s n hn) f t x
  exact h.comp (continuous_const.prodMk continuous_id).continuousAt

/-- The matrix law identification at simple starts extends to the whole
chamber. The only row input here is fixed-time continuity from actual solutions. -/
theorem hasSpectralProjection_of_native_strict (s : ℂ) {n : ℕ} (hn : 0 < n)
    (M : MarkovSemigroup (CauchyMoments.HermitianMatrix n)) (hM : IsFeller M)
    (hStrict : ∀ (t : Time) (H : CauchyMoments.HermitianMatrix n), Strict ((orderedSpectrum ∘ nativeHermitianEquiv n) H) →
      (M.kernel t H).map (orderedSpectrum ∘ nativeHermitianEquiv n) =
        (hpMarkovSemigroup s n hn).kernel t ((orderedSpectrum ∘ nativeHermitianEquiv n) H)) :
    HasSpectralProjection (transportMatrixSemigroup M) (hpMarkovSemigroup s n hn) := by
  let A := transportMatrixSemigroup M
  have hA := transportMatrixSemigroup_isFeller M hM
  have hWeak (t : Time) (f : C₀(Hermitian n, ℝ)) :
      Continuous (kernelAction (A.kernel t) f) := by
    obtain ⟨v, hv, _⟩ := hA f
    rw [← funext (hv t)]
    exact (v t).continuous
  apply spectralProjection_of_strict_of_continuous A.kernel A.isMarkov hWeak
    (hpMarkovSemigroup s n hn) (continuous_hpKernelAction_of_paths s hn)
  intro t H hH
  rw [transportMatrixSemigroup_kernel, Measure.map_map (continuous_orderedSpectrum n).measurable
    (nativeHermitianEquiv n).measurable]
  apply (hStrict t ((nativeHermitianEquiv n).symm H) ?_).trans
  · simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  · simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hH

/-- Proposition 7.3 with its actual matrix realization and all-start spectral
identification retained explicitly. The index `k` denotes positive rank `k + 1`. -/
def Proposition73Type : Prop :=
  ∀ (s : ℂ) (k : ℕ),
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (hμ : @IsProbabilityMeasure Ω mΩ μ),
      letI : MeasurableSpace Ω := mΩ
      letI : IsProbabilityMeasure μ := hμ
      ∃ (D : MatrixBrownian20 (k + 1) Ω μ)
        (M : MarkovSemigroup (CauchyMoments.HermitianMatrix (k + 1))),
        Nonempty (MatrixEquation20KernelsOnBasis D s M.kernel) ∧ IsFeller M ∧
          HasSpectralProjection (transportMatrixSemigroup M)
            (hpMarkovSemigroup s (k + 1) (Nat.succ_pos k)) ∧
          IsFeller (hpMarkovSemigroup s (k + 1) (Nat.succ_pos k))

/-- The actual Eq. (20) semigroup has the finite Hua–Pickrell spectrum.
Its Feller property gives the matrix proof of Proposition 7.3. -/
theorem proposition73 : Proposition73Type := by
  intro s k
  obtain ⟨Ω, mΩ, μ, hμ, hModel⟩ := exists_matrixEquation20_fellerSemigroup (k + 1) s
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨D, M, ⟨K⟩, hM⟩ := hModel
  have hProj := hasSpectralProjection_of_native_strict s (Nat.succ_pos k) M hM
    (fun t H hH => matrixEquation20_spectralKernel_of_simple D s K H hH t)
  exact ⟨Ω, mΩ, μ, hμ, D, M, ⟨K⟩, hM, hProj,
    spectralFeller_of_matrixFeller _ _ (transportMatrixSemigroup_isFeller M hM) hProj⟩

end HuaPickrell.MatrixProcess
