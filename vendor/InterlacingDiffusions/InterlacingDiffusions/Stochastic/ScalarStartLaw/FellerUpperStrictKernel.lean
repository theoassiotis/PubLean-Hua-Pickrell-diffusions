module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerBlockKernel
public import InterlacingDiffusions.Analysis.OrderedChamberIntegral

/-! A positive-time determinant row charges only strictly ordered upper
coordinates, as a consequence of its literal Lebesgue density. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- The weak live interlacing carrier has an a.e. strict upper row
under the actual determinant reference measure. -/
theorem ae_upperStrict_interlacingLiveVolume_withDensity {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    {I : Set ℝ} (hI : IsOpen I) (hMono : ∀ z ∈ weak, Monotone z.1)
    (d : interlacingLiveSet weak I I → ℝ≥0∞) :
    ∀ᵐ z ∂(interlacingLiveVolume weak I I).withDensity d, z.val.1 ∈ interiorStrictChamber I nx := by
  let S := interlacingLiveSet weak I I
  let ν := terminalInterlacingVolume weak I
  let μ := interlacingLiveVolume weak I I
  let volumeX : Measure (Fin nx → ℝ) := Measure.pi (fun _ : Fin nx => volume)
  let volumeY : Measure (Fin ny → ℝ) := Measure.pi (fun _ : Fin ny => volume)
  have hSupport : ∀ᵐ z ∂ν, z ∈ S :=
    ae_restrict_mem (interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed)
  have hInj : ∀ᵐ z ∂volumeX.prod volumeY, Function.Injective z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_injective_tuple volume nx)
  have hAll : ∀ᵐ z ∂Measure.map (Subtype.val : S → _) μ, z.1 ∈ interiorStrictChamber I nx := by
    rw [map_interlacingLiveVolume_eq_terminalInterlacingVolume hw hI]
    filter_upwards [hSupport,ae_mono Measure.restrict_le_self hInj] with z hz hj
    exact ⟨(hMono z hz.1).strictMono_of_injective hj,hz.2.2.1⟩
  exact (ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hAll).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

namespace Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

/-- Every actual positive-time live block row is supported on a strict
upper configuration, including rows that start on reflection faces. -/
theorem ae_actualFellerBlockKernel_upperStrict {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    (hMono : ∀ z ∈ weak, Monotone z.1)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (hv : v ∈ I)
    (hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (z : interlacingLiveSet weak I I) :
    ∀ᵐ z' ∂actualFellerBlockKernel F G R hNull hc hk weak rank hw t z,
      z'.val.1 ∈ interiorStrictChamber I nx := by
  rw [actualFellerBlockKernel_apply F G R hNull hc hk weak rank hw hv hL hU ht z]
  exact ae_upperStrict_interlacingLiveVolume_withDensity hw R.isOpen hMono _

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
