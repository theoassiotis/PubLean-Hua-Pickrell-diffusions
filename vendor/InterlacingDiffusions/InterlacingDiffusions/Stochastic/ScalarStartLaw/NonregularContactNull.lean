module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Kernel.MarkovFunctionsFinite
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibre

/-! An actual positive-time block Doob row assigns zero mass to all
moving-wall contact hyperplanes. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The two row coordinates have distinct values almost everywhere for
ambient product volume. -/
theorem ae_volume_unequalCrossCoordinates (p q : ℕ) (i : Fin p) (j : Fin q) :
    ∀ᵐ z : (Fin p → ℝ) × (Fin q → ℝ) ∂volume, z.1 i ≠ z.2 j := by
  let D : Set ((Fin p → ℝ) × (Fin q → ℝ)) := {z | z.1 i ≠ z.2 j}
  have hD : MeasurableSet D := (measurableSet_eq_fun
    ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply j).comp measurable_snd)).compl
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae hD).2
  exact Eventually.of_forall fun x => by
    simpa only [volume_pi,ne_comm] using
      (Measure.ae_eval_ne (fun _ : Fin q => (volume : Measure ℝ)) j (x i))

/-- The full live chamber reference volume also gives each incidence
hyperplane zero mass. -/
theorem ae_interlacingLiveVolume_unequalCrossCoordinates
    {p q : ℕ} {weak : Set ((Fin p → ℝ) × (Fin q → ℝ))}
    (hw : IsClosed weak) {I J : Set ℝ} (hI : IsLocallyClosed I) (hJ : IsLocallyClosed J)
    (i : Fin p) (j : Fin q) :
    ∀ᵐ z ∂interlacingLiveVolume weak I J, z.val.1 i ≠ z.val.2 j := by
  let S := interlacingLiveSet weak I J
  have hSm : MeasurableSet S := interlacingLiveSet_measurableSet hw hI hJ
  have hEq : (interlacingLiveVolume weak I J).map (Subtype.val : S → _) = volume.restrict S := by
    exact map_comap_subtype_coe hSm volume
  have hN : ∀ᵐ z : (Fin p → ℝ) × (Fin q → ℝ) ∂volume.restrict S, z.1 i ≠ z.2 j :=
    ae_restrict_of_ae (ae_volume_unequalCrossCoordinates p q i j)
  exact ae_of_ae_map (p := fun z : (Fin p → ℝ) × (Fin q → ℝ) => z.1 i ≠ z.2 j)
    measurable_subtype_coe.aemeasurable (hEq.symm ▸ hN)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {v : ℝ} (hv : v ∈ I)
  (hl : scalarFellerLowerSigma a b I c k v = ⊤)
  (hu : scalarFellerUpperSigma a b I c k v = ⊤)
  {n : ℕ}

local notation "S" => UnequalInitialLive I n

/-- Actual nonregular unequal Doob transitions at a strictly positive
elapsed time never put mass on a contact hyperplane. -/
theorem actualUnequalFellerYDoobKernel_ae_unequalCrossCoordinates
    {t : ℝ≥0} (ht : 0 < t) (rate : ℝ) (h : interiorStrictChamber I n → ℝ≥0∞)
    (hh : Measurable h) (z : S) (i : Fin (n+1)) (j : Fin n) :
    ∀ᵐ r ∂actualUnequalFellerYDoobKernel F G R hNull hc hk hv hl hu t (fellerDoobEigenvalue rate t) h z,
      r.val.1 i ≠ r.val.2 j := by
  rw [actualUnequalFellerYDoobKernel_apply F G R hNull hc hk hv hl hu t rate h hh z]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [actualUnequalFellerBlockKernel, actualFellerBlockKernel_apply F G R hNull hc hk
    (unequalInitialWeak n) _ (isClosed_unequalInterlacing n) hv (Or.inl hl) hu ht z]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_interlacingLiveVolume_unequalCrossCoordinates (isClosed_unequalInterlacing n)
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed i j)

/-- Mixtures of actual positive-time rows retain the same null
hyperplanes. -/
theorem actualUnequalFellerYDoobKernel_mixture_ae_unequalCrossCoordinates
    {t : ℝ≥0} (ht : 0 < t) (rate : ℝ) (h : interiorStrictChamber I n → ℝ≥0∞)
    (hh : Measurable h) (ν : Measure S) (i : Fin (n+1)) (j : Fin n) :
    ∀ᵐ r ∂actualUnequalFellerYDoobKernel F G R hNull hc hk hv hl hu t (fellerDoobEigenvalue rate t) h ∘ₘ ν,
      r.val.1 i ≠ r.val.2 j := by
  exact Measure.ae_comp_of_ae_ae
    (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_fst.comp measurable_subtype_coe))
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_subtype_coe))).compl
    (Eventually.of_forall fun z => actualUnequalFellerYDoobKernel_ae_unequalCrossCoordinates
      F G R hNull hc hk hv hl hu ht rate h hh z i j)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
