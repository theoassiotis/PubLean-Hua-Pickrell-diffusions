module

public import InterlacingDiffusions.Kernel.ActualFellerWeightedFibreKernel
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport

/-! The literal weighted fibre lifted from its full-measure open part
into a physical closed carrier. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal ProbabilityTheory BigOperators

namespace InterlacingDiffusions

variable {nx ny : ℕ} {I J : Set ℝ}
  {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
  (hI : IsOpen I) (hJ : MeasurableSet J) (hw : IsClosed weak) (hIJ : I ⊆ J)

local notation "Pair" => (Fin nx → ℝ) × (Fin ny → ℝ)
local notation "X" => interiorStrictChamber I nx
local notation "S" => interlacingLiveSet weak I I
local notation "T" => interlacingLiveSet weak J J

/-- Inclusion of interior live observations in the physical live carrier. -/
def interlacingCarrierInclusion (z : S) : T :=
  ⟨z.val,z.property.1,z.property.2.1,fun i => hIJ (z.property.2.2.1 i),
    fun j => hIJ (z.property.2.2.2 j)⟩

theorem measurable_interlacingCarrierInclusion :
    Measurable (interlacingCarrierInclusion (weak := weak) hIJ) :=
  measurable_subtype_coe.subtype_mk

/-- The canonical speed-weighted link into the physical carrier. The
initial physical boundary has zero Lebesgue fibre mass. -/
def liftedWeightedFibreKernel (w : ℝ → ℝ≥0∞) : Kernel X T :=
  Kernel.deterministic (interlacingCarrierInclusion (weak := weak) hIJ)
    (measurable_interlacingCarrierInclusion hIJ) ∘ₖ physicalWeightedFibreKernel hI hw w

/-- Its ambient row is the actual weighted fibre measure. -/
theorem map_liftedWeightedFibreKernel {w : ℝ → ℝ≥0∞} (hm : Measurable w)
    (hf : ∀ y, w y ≠ ∞) (x : X) :
    Measure.map Subtype.val (liftedWeightedFibreKernel hI hw hIJ w x) =
      Measure.map (Prod.mk x.val) (((volume : Measure (Fin ny → ℝ)).restrict
        (physicalLiveYFibre (weak := weak) x)).withDensity (fun y => ∏ i, w (y i))) := by
  rw [liftedWeightedFibreKernel,Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (measurable_interlacingCarrierInclusion hIJ),
    Measure.map_map measurable_subtype_coe (measurable_interlacingCarrierInclusion hIJ)]
  exact map_physicalWeightedFibreKernel hI hw hm hf x

/-- The canonical physical link is s-finite. -/
theorem liftedWeightedFibreKernel_isSFinite {w : ℝ → ℝ≥0∞} (hf : ∀ y, w y ≠ ∞) :
    IsSFiniteKernel (liftedWeightedFibreKernel hI hw hIJ w) := by
  let _ := physicalWeightedFibreKernel_isSFinite hI hw hf
  unfold liftedWeightedFibreKernel
  infer_instance

/-- The lifted link fixes the actual upper coordinate. -/
theorem ae_liftedWeightedFibreKernel_upper {w : ℝ → ℝ≥0∞} (hm : Measurable w)
    (hf : ∀ y, w y ≠ ∞) (x : X) :
    ∀ᵐ z ∂liftedWeightedFibreKernel hI hw hIJ w x, z.val.1=x.val := by
  rw [liftedWeightedFibreKernel,Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (measurable_interlacingCarrierInclusion hIJ)]
  apply ae_map_iff (measurable_interlacingCarrierInclusion hIJ).aemeasurable ?_ |>.mpr
  · exact ae_physicalWeightedFibreKernel_upper hI hw hm hf x
  · exact measurableSet_eq_fun (measurable_fst.comp measurable_subtype_coe) measurable_const

/-- Mapping the upper composition of the lifted physical link gives
the same terminal density as the original finite source formula. -/
theorem map_liftedWeightedFibre_comp_of_upperDensity
    {A : Type*} [MeasurableSpace A] {w : ℝ → ℝ≥0∞} (hm : Measurable w)
    (hf : ∀ y, w y ≠ ∞) (K : Kernel A X) (x : A)
    (d : (Fin nx → ℝ) → ℝ≥0∞) (hd : Measurable d)
    (hUpper : Measure.map Subtype.val (K x)=(volume.restrict X).withDensity d)
    (hMono : ∀ z ∈ weak, Monotone z.1) :
    Measure.map Subtype.val ((liftedWeightedFibreKernel hI hw hIJ w ∘ₖ K) x) =
      (terminalInterlacingVolume weak I).withDensity (fun z => (∏ i, w (z.2 i))*d z.1) := by
  rw [liftedWeightedFibreKernel,Kernel.comp_assoc,Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (measurable_interlacingCarrierInclusion hIJ),
    Measure.map_map measurable_subtype_coe (measurable_interlacingCarrierInclusion hIJ)]
  exact map_weightedFibre_comp_of_upperDensity hI hw w hm hf K x d hd hUpper hMono

/-- Tonelli for the lower composition into any physical target carrier.
Only the target embedding changes from the usual open-carrier lemma. -/
theorem map_comp_weightedFibre_into_of_blockDensity
    {B : Type*} [MeasurableSpace B] (e : B → Pair) (he : Measurable e)
    {w : ℝ → ℝ≥0∞} (hm : Measurable w) (hf : ∀ y, w y ≠ ∞)
    (Q : Kernel S B) (q : Pair → Pair → ℝ≥0∞) (hq : Measurable (uncurry q))
    (hRows : ∀ z : S, Measure.map e (Q z)=(terminalInterlacingVolume weak I).withDensity (q z.val))
    (x : X) :
    let μ := (volume : Measure (Fin ny → ℝ)).restrict (physicalLiveYFibre (weak := weak) x)
    let ν := terminalInterlacingVolume weak I
    Measure.map e ((Q ∘ₖ physicalWeightedFibreKernel hI hw w) x) =
      Measure.map Prod.snd ((μ.prod ν).withDensity
        (fun yz => (∏ i, w (yz.1 i))*q (x.val,yz.1) yz.2)) := by
  intro μ ν
  ext A hA
  let : SFinite ν := by dsimp [ν,terminalInterlacingVolume]; infer_instance
  let g : Pair → ℝ≥0∞ := fun z => ∫⁻ v in A, q z v ∂ν
  let wY (y : Fin ny → ℝ) : ℝ≥0∞ := ∏ i, w (y i)
  have hmW : Measurable wY := Finset.measurable_fun_prod _
    (fun i _ => hm.comp (measurable_pi_apply i))
  have hg : Measurable g := Measurable.lintegral_prod_right (ν := ν.restrict A) hq
  have hLift : Measurable (Prod.mk x.val : (Fin ny → ℝ) → Pair) := measurable_const.prodMk measurable_id
  have hStep (z : S) : Q z (e ⁻¹' A)=g z.val := by
    rw [← Measure.map_apply he hA,hRows z,withDensity_apply _ hA]
  rw [Measure.map_apply he hA,Kernel.comp_apply' _ _ _ (he hA)]
  simp_rw [hStep]
  rw [← lintegral_map hg measurable_subtype_coe,map_physicalWeightedFibreKernel hI hw hm hf,
    lintegral_map hg hLift]
  change (∫⁻ y, (g ∘ Prod.mk x.val) y ∂μ.withDensity wY) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hmW (hg.comp hLift),
    Measure.map_apply measurable_snd hA,withDensity_apply _ (measurable_snd hA)]
  have hF : Measurable (fun yz : (Fin ny → ℝ) × Pair => wY yz.1*q (x.val,yz.1) yz.2) :=
    (hmW.comp measurable_fst).mul (hq.comp ((hLift.comp measurable_fst).prodMk measurable_snd))
  have hR : (μ.prod ν).restrict (Prod.snd ⁻¹' A)=μ.prod (ν.restrict A) := by
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict,univ_prod]
    simp only [Measure.restrict_univ]
  rw [hR,lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro y
  exact (lintegral_const_mul _ hq.of_uncurry_left).symm

/-- Tonelli reads the actual closed physical kernel after the canonical
weighted link, without imposing an open physical lower carrier. -/
theorem map_comp_liftedWeightedFibre_of_blockDensity
    {w : ℝ → ℝ≥0∞} (hm : Measurable w) (hf : ∀ y, w y ≠ ∞)
    (Q : Kernel T T) (q : Pair → Pair → ℝ≥0∞) (hq : Measurable (uncurry q))
    (hRows : ∀ z : T, Measure.map Subtype.val (Q z)=(terminalInterlacingVolume weak I).withDensity (q z.val))
    (x : X) :
    let μ := (volume : Measure (Fin ny → ℝ)).restrict (physicalLiveYFibre (weak := weak) x)
    let ν := terminalInterlacingVolume weak I
    Measure.map Subtype.val ((Q ∘ₖ liftedWeightedFibreKernel hI hw hIJ w) x) =
      Measure.map Prod.snd ((μ.prod ν).withDensity
        (fun yz => (∏ i, w (yz.1 i))*q (x.val,yz.1) yz.2)) := by
  rw [liftedWeightedFibreKernel,← Kernel.comp_assoc,
    Kernel.comp_deterministic_eq_comap _ (measurable_interlacingCarrierInclusion hIJ)]
  exact map_comp_weightedFibre_into_of_blockDensity hI hw Subtype.val measurable_subtype_coe hm hf
    (Q.comap _ (measurable_interlacingCarrierInclusion hIJ)) q hq
    (fun z => hRows (interlacingCarrierInclusion hIJ z)) x

end InterlacingDiffusions
