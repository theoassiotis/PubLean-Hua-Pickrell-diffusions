module

public import HuaPickrell.MatrixReuse.SpectralHuaPickrellMatrixSpectralIto
public import HuaPickrell.MatrixReuse.SpectralFiniteBrownianRotation
public import HuaPickrell.PathComparison
public import HuaPickrell.AdditiveEndpoint

@[expose] public section
/-! Strict-start dynamic spectral identification on the ascending HP chamber.
The conclusion uses the actual HP semigroup directly.
The proof uses neither a companion semigroup nor Lemma 4.3 as an input.
 -/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator NNReal ProbabilityTheory Topology

namespace HuaPickrell.MatrixReuse.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.HuaPickrellInfinitesimalInvariance
open OrbitalBeta.Draft
open HuaPickrell.SpectralLink (rowHomeomorph)

variable {N : ℕ}

theorem portSpectralHuaPickrellMatrixSpectralLaw_sigma_pos (z : ℝ) : 0 < HuaPickrell.sigma z := by
  unfold HuaPickrell.sigma HuaPickrell.a
  positivity

theorem portSpectralHuaPickrellMatrixSpectralLaw_sigma_sq (z : ℝ) : HuaPickrell.sigma z ^ 2 = 2 * HuaPickrell.a z := by
  rw [HuaPickrell.sigma, Real.sq_sqrt]
  unfold HuaPickrell.a
  positivity

theorem portSpectralHuaPickrellMatrixSpectralLaw_continuous_sigma : Continuous HuaPickrell.sigma := by
  unfold HuaPickrell.sigma HuaPickrell.a
  fun_prop

theorem portSpectralHuaPickrellMatrixSpectralLaw_continuous_particleDrift_of_strict {E : Type*} [TopologicalSpace E]
    (s : ℂ) (X : E → HuaPickrell.Chamber N) (hX : Continuous X) (hS : ∀ t, HuaPickrell.Strict (X t))
    (i : Fin N) : Continuous (fun t => HuaPickrell.particleDrift s N i (X t)) := by
  have h (j : Fin N) : Continuous (fun t => (X t).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp hX)
  have ha : Continuous HuaPickrell.a := by unfold HuaPickrell.a; fun_prop
  have hb : Continuous (HuaPickrell.drift s N) := by unfold HuaPickrell.drift; fun_prop
  unfold HuaPickrell.particleDrift
  refine (hb.comp (h i)).add (continuous_finsetSum _ fun j hj => ?_)
  exact (continuous_const.mul (ha.comp (h i))).div ((h i).sub (h j))
    (fun t => sub_ne_zero.mpr ((hS t).injective.ne (ne_of_mem_erase hj).symm))

section Rotation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : MatrixDriver N → Time → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
  (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω)) (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a p q, p ≤ q → Indep
    (MeasurableSpace.comap (fun w => B a q w - B a p w) inferInstance) (ℱ p) P)
  (hcross : ∀ a c, a ≠ c → ∀ p q, p ≤ q → IndepFun
    (fun w => B a q w - B a p w) (fun w => B c q w - B c p w) P)
  (hjoint : ∀ a c, a ≠ c → ∀ p q, p ≤ q → Indep (MeasurableSpace.comap
    (fun w => (B a q w - B a p w, B c q w - B c p w)) inferInstance) (ℱ p) P)
  (U : Time → Ω → Hermitian N)
  (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w))
  (hSimple : ∀ᵐ w ∂P, ∀ t, StrictAnti (orderedHermitianEigenvalues (U t w)))

include hcross hjoint in
/-- The increasing matrix spectrum solves the actual particle SDE on an
independent Brownian basis carried by the original filtration. -/
theorem exists_huaPickrellSpectralBrownianBasis (s : ℂ) (H : Hermitian N)
    (hStart : U 0 =ᵐ[P] fun _ => H)
    (hIto : ∀ᵐ w ∂P, ∀ T : Time, ∀ i : Fin N,
      (huaPickrellMatrixChamber (U T w)).val i - (huaPickrellMatrixChamber (U 0 w)).val i =
        (∑ a, huaPickrellMatrixSpectralIto hB ℱ hBa hind U hUa hUc hSimple i a T w) +
          ∫ r in Ioc (0 : ℝ) (T : ℝ),
            HuaPickrell.particleDrift s N i (huaPickrellMatrixChamber (U r.toNNReal w))) :
    ∃ D : HuaPickrell.BrownianBasis N Ω P, D.filtration = ℱ ∧
      HuaPickrell.IsHPSolution s D (huaPickrellMatrixChamber H)
        (fun t w => huaPickrellMatrixChamber (U t w)) := by
  let X (t : Time) (w : Ω) := huaPickrellMatrixChamber (U t w)
  have hXa : StronglyAdapted ℱ X := fun t =>
    continuous_huaPickrellMatrixChamber.comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w) :=
    hUc.mono fun _ h => continuous_huaPickrellMatrixChamber.comp h
  have hS : ∀ᵐ w ∂P, ∀ t, HuaPickrell.Strict (X t w) :=
    hSimple.mono fun w h t => huaPickrellMatrixChamber_strict (U t w) (h t)
  let F (i : Fin N) (t : Time) (w : Ω) := HuaPickrell.sigma ((X t w).val i)
  have hFi (i : Fin N) : Continuous (fun x : HuaPickrell.Chamber N => HuaPickrell.sigma (x.val i)) :=
    portSpectralHuaPickrellMatrixSpectralLaw_continuous_sigma.comp ((continuous_apply i).comp continuous_subtype_val)
  have hFa (i : Fin N) : StronglyAdapted ℱ (F i) := fun t => (hFi i).comp_stronglyMeasurable (hXa t)
  have hFc (i : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => F i t w) := hXc.mono fun _ h => (hFi i).comp h
  let C (i : Fin N) (a : MatrixDriver N) (t : Time) (w : Ω) :=
    huaPickrellMatrixEigenvalueNoise i a (U t w) / F i t w
  have hCa (i : Fin N) (a : MatrixDriver N) : StronglyAdapted ℱ (C i a) := fun t =>
    ((huaPickrellEigenvalueNoise_adapted hUa i a t).measurable.div (hFa i t).measurable).stronglyMeasurable
  have hCc (i : Fin N) (a : MatrixDriver N) : ∀ᵐ w ∂P, Continuous (fun t => C i a t w) := by
    filter_upwards [huaPickrellEigenvalueNoise_continuous hUc hSimple i a, hFc i] with w hn hd
    exact hn.div hd (fun t => (portSpectralHuaPickrellMatrixSpectralLaw_sigma_pos ((X t w).val i)).ne')
  have hGram : ∀ᵐ w ∂P, ∀ t i j, (∑ a, C i a t w * C j a t w) = if i = j then 1 else 0 := by
    filter_upwards [hSimple] with w hs t i j
    dsimp only [C, F]
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    rw [huaPickrellMatrixEigenvalueNoise_covariance _ (hs t)]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, X]
      rw [← pow_two, portSpectralHuaPickrellMatrixSpectralLaw_sigma_sq]
      exact div_self (by unfold HuaPickrell.a; positivity)
    · simp [hij]
  let D := finiteBrownianRotationBasis B hB ℱ hBa hind C hCa hCc hcross hjoint hGram
  have hFI (i : Fin N) := finiteBrownianRotationBasis_integral_substitution B hB ℱ hBa hind C hCa hCc
    hcross hjoint hGram i (F i) (hFa i) (hFc i)
  have hEq (i : Fin N) (a : MatrixDriver N) := continuousLocalIto_prefix_locality
    (hB a) ℱ (hBa a) (hind a) (fun t w => F i t w * C i a t w)
    (fun t w => huaPickrellMatrixEigenvalueNoise i a (U t w))
    (fun t => (hFa i t).mul (hCa i a t))
    (huaPickrellEigenvalueNoise_adapted hUa i a)
    (((hFc i).and (hCc i a)).mono fun _ h => h.1.mul h.2)
    (huaPickrellEigenvalueNoise_continuous hUc hSimple i a)
  have hLocal : ∀ᵐ w ∂P, ∀ T i,
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
        (D.coordinateIncrementIndependent i) (F i) (hFa i) (hFc i) T w =
        ∑ a, huaPickrellMatrixSpectralIto hB ℱ hBa hind U hUa hUc hSimple i a T w := by
    filter_upwards [ae_all_iff.mpr hFI, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hEq i))]
      with w hF hE T i
    rw [hF i T]
    apply Finset.sum_congr rfl
    intro a _
    exact hE i a T (fun t _ => by
      dsimp only [C]
      exact mul_div_cancel₀ _ (portSpectralHuaPickrellMatrixSpectralLaw_sigma_pos ((X t w).val i)).ne') T le_rfl
  refine ⟨D, rfl, ?_⟩
  change HuaPickrell.IsHPSolution s D (huaPickrellMatrixChamber H) X
  refine ⟨⟨hStart.mono (fun w h => congrArg huaPickrellMatrixChamber h),
    hXa, hXc, hFa, hFc, ?_, ?_⟩, ?_⟩
  · filter_upwards [hXc, hS] with w hc hsw T i
    exact (portSpectralHuaPickrellMatrixSpectralLaw_continuous_particleDrift_of_strict s _ (hc.comp continuous_real_toNNReal)
      (fun t => hsw t.toNNReal) i).intervalIntegrable _ _
  · filter_upwards [hStart, hLocal, hIto] with w h0 hn he T i
    have h := he T i
    rw [h0, ← hn T i] at h
    linarith only [h]
  · filter_upwards [hS] with w hs
    exact Eventually.of_forall fun t => hs t.toNNReal

end Rotation

section Natural

open MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6TransitionKernel
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MatrixItoProduct

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : ℕ}
variable (B : MatrixDriver (n + 1) → Time → Ω → ℝ)
  (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
  (hpath : iIndepFun (fun a w t => B a t w) P) (s : ℂ)

/-- From a simple start the actual matrix spectrum has the finite Hua–Pickrell
transition law on the same clock, by the strong solution on the rotated basis. -/
theorem huaPickrellMatrixSpectralLaw_of_simple
    (H : Hermitian (n + 1)) (X : Time → Ω → (ComplexMatrix (n + 1)))
    (hXa : StronglyAdapted (naturalFiltration mB) X) (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hXH : ∀ t w, (X t w).IsHermitian) (hX0 : X 0 =ᵐ[P] fun _ => (H : (ComplexMatrix (n + 1))))
    (hXI : ∀ r i j T, (fun w => matrixEntryCoordinate X r i j T w -
        matrixEntryCoordinate X r i j 0 w - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t w => MatrixBougerol.SDECoefficients.drift s (X t w))
          r i j u.toNNReal w) =ᵐ[P]
      equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB) (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv) X hXa hXc r i j T)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (T : Time) :
    P.map (fun w => huaPickrellMatrixChamber (hermitianProjectionState (X T w))) =
      (HuaPickrell.hpMarkovSemigroup s (n + 1) (Nat.succ_pos n)).kernel T (huaPickrellMatrixChamber H) := by
  let U (t : Time) (w : Ω) : Hermitian (n + 1) := ⟨X t w, (hXH t w).isSelfAdjoint⟩
  have hUa : StronglyAdapted (naturalFiltration mB) U := fun t => ((hXa t).measurable.subtype_mk).stronglyMeasurable
  have hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w) :=
    hXc.mono fun w hc => hc.subtype_mk (fun t => (hXH t w).isSelfAdjoint)
  have hUs : ∀ᵐ w ∂P, ∀ t, StrictAnti (orderedHermitianEigenvalues (U t w)) :=
    huaPickrellMatrix_ae_simple B hB mB hpath s H X hXa hXc hXH hX0 hXI hH
  have hU0 : U 0 =ᵐ[P] fun _ => H := hX0.mono fun _ h => Subtype.ext h
  have hIto := huaPickrellMatrixEigenvalue_original_drivers hB (naturalFiltration mB) (stronglyAdapted_coordinate mB) (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv) U hUa hUc hUs s
    (fun f hf => huaPickrellMatrix_ito_C2_natural B hB mB hpath s H X hXa hXc hXH hX0 hXI f hf)
  obtain ⟨D, _, hSol⟩ := exists_huaPickrellSpectralBrownianBasis hB (naturalFiltration mB) (stronglyAdapted_coordinate mB) (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv)
    (fun a c hac u v _ => distinct_increment_indepFun hpath a c hac u v)
    (fun a c _ u v huv => pair_increment_indep_past (s := u) (t := v)
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a c huv)
    U hUa hUc hUs s H hU0 hIto
  obtain ⟨Y, hY, hLaw⟩ := HuaPickrell.realizes_hpMarkovSemigroup s (n + 1) (Nat.succ_pos n)
    Ω P D (huaPickrellMatrixChamber H)
  have hEq := HuaPickrell.isHPSolution_pathwise_unique D hSol hY.1
  have hproj (w : Ω) : hermitianProjectionState (X T w) = U T w := by
    apply Subtype.ext
    exact MatrixBougerol.Equation6CoordinateLipschitz.hermitianProjection_eq _ (hXH T w)
  rw [← HuaPickrell.measure_map_eq_kernel_of_initial hLaw hY.1.1.initial T]
  apply Measure.map_congr
  filter_upwards [hEq] with w hw
  rw [hproj]
  exact hw T

end Natural

end HuaPickrell.MatrixReuse.Finite
