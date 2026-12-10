module

public import InterlacingDiffusions.Kernel.LiftedWeightedFibreKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularWeightedProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYWeightedProjectionMeasure
public import InterlacingDiffusions.Kernel.HTransform

/-! Canonical source-speed fibre and literal finite-positive normalizer
for the two-regular reverse absorbing greater-Y carrier. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators

namespace InterlacingDiffusions

/-- Adding the finite physical lower endpoints changes no Lebesgue
initial-fibre measure; both exterior intervals are retained. -/
theorem restrict_greaterYInitialFibre_Ioo_eq_Icc {n : ℕ} {l u : ℝ} (x : Fin n → ℝ) :
    (volume : Measure (Fin (n+1) → ℝ)).restrict (greaterYInitialFibre (Ioo l u) x) =
      volume.restrict (greaterYInitialFibre (Icc l u) x) := by
  apply Measure.restrict_congr_set
  have hNe (e : ℝ) : ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), ∀ i, y i ≠ e := by
    rw [volume_pi]
    exact ae_all_iff.mpr (fun i => Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) i e)
  filter_upwards [hNe l,hNe u] with y hl hu
  apply propext
  constructor
  · exact fun hy => ⟨hy.1,fun i => Ioo_subset_Icc_self (hy.2 i)⟩
  · exact fun hy => ⟨hy.1,fun i =>
      ⟨lt_of_le_of_ne (hy.2 i).1 (hl i).symm,lt_of_le_of_ne (hy.2 i).2 (hu i)⟩⟩

namespace Stochastic.ScalarTwoRegularSiegmundFamily

variable {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "m" => scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1

/-- The actual physical dual speed, including its normalization. -/
def reverseAbsorbedPhysicalDualSpeed (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (m x)

theorem measurable_reverseAbsorbedPhysicalDualSpeed : Measurable (reverseAbsorbedPhysicalDualSpeed E) := by
  have hm : Continuous m := continuousOn_univ.mp
    (E.regular.speedDensity_continuousOn (mem_univ ((l+u)/2)) one_pos)
  exact ENNReal.measurable_ofReal.comp hm.measurable

theorem reverseAbsorbedPhysicalDualSpeed_ne_top (x : ℝ) : reverseAbsorbedPhysicalDualSpeed E x ≠ ∞ :=
  ENNReal.ofReal_ne_top

theorem prod_reverseAbsorbedPhysicalDualSpeed {n : ℕ} (x : Fin n → ℝ) :
    (∏ i, reverseAbsorbedPhysicalDualSpeed E (x i))=ENNReal.ofReal (∏ i, m (x i)) := by
  exact (ENNReal.ofReal_prod_of_nonneg
    (fun i _ => (E.regular.speedDensity_pos (c := ((l+u)/2)) one_pos (mem_univ (x i))).le)).symm

variable {n : ℕ}
local notation "Pair" => (Fin n → ℝ) × (Fin (n+1) → ℝ)
local notation "relation" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing n
local notation "Upper" => interiorStrictChamber I n
local notation "Lower" => interiorStrictChamber J (n+1)
local notation "Live" => interlacingLiveSet relation J J
local notation "w" => reverseAbsorbedPhysicalDualSpeed E

/-- The actual weighted initial link on the closed physical pair carrier. -/
def actualReverseAbsorbedWeightedFibre : Kernel Upper Live :=
  liftedWeightedFibreKernel isOpen_Ioo hw Ioo_subset_Icc_self w

theorem actualReverseAbsorbedWeightedFibre_isSFinite :
    IsSFiniteKernel (actualReverseAbsorbedWeightedFibre (n := n) E) :=
  liftedWeightedFibreKernel_isSFinite isOpen_Ioo hw Ioo_subset_Icc_self
    (reverseAbsorbedPhysicalDualSpeed_ne_top E)

/-- The actual source integral, before normalizing the physical pair link. -/
def actualReverseAbsorbedNormalizer (h : Lower → ℝ≥0∞) : Upper → ℝ≥0∞ :=
  kernelNormalizer (actualReverseAbsorbedWeightedFibre E) (h ∘ liveYProjection)

/-- The source normalizer is exactly the speed-weighted integral over
both finite exterior lower intervals, with no endpoint mass omitted. -/
theorem actualReverseAbsorbedNormalizer_eq_lintegral
    (h : Lower → ℝ≥0∞) (hh : Measurable h) :
    ∃ hbar : (Fin (n+1) → ℝ) → ℝ≥0∞, Measurable hbar ∧
      (∀ y : Lower, hbar y.val=h y) ∧
      ∀ x : Upper, actualReverseAbsorbedNormalizer E h x =
        ∫⁻ y in greaterYInitialFibre J x.val, ENNReal.ofReal (∏ i, m (y i))*hbar y := by
  have hLower : MeasurableSet (Lower : Set (Fin (n+1) → ℝ)) :=
    (measurableSet_strictChamber (n+1)).inter (measurableSet_scalarInteriorProduct measurableSet_Icc (n+1))
  let e : MeasurableEmbedding (Subtype.val : Lower → (Fin (n+1) → ℝ)) :=
    MeasurableEmbedding.subtype_coe hLower
  obtain ⟨hbar,hbarM,hbarEq⟩ := e.exists_measurable_extend hh (fun _ => ⟨0⟩)
  refine ⟨hbar,hbarM,fun y => congrFun hbarEq y,?_⟩
  intro x
  have heq : (h ∘ (liveYProjection : Live → Lower)) = (fun z => hbar z.val.2) :=
    funext fun z => (congrFun hbarEq (liveYProjection z)).symm
  unfold actualReverseAbsorbedNormalizer kernelNormalizer
  rw [heq]
  change (∫⁻ z : Live, (hbar ∘ Prod.snd) z.val
    ∂liftedWeightedFibreKernel isOpen_Ioo hw Ioo_subset_Icc_self w x) = _
  rw [← lintegral_map (hbarM.comp measurable_snd) measurable_subtype_coe,
    map_liftedWeightedFibreKernel isOpen_Ioo hw Ioo_subset_Icc_self
      (measurable_reverseAbsorbedPhysicalDualSpeed E) (reverseAbsorbedPhysicalDualSpeed_ne_top E),
    lintegral_map (hbarM.comp measurable_snd)
      (show Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → Pair) from
        measurable_const.prodMk measurable_id)]
  simp only [Function.comp_def]
  have hWeightMeas : Measurable (fun y : Fin (n+1) → ℝ => ∏ i, w (y i)) :=
    Finset.measurable_fun_prod _ fun i _ =>
      (measurable_reverseAbsorbedPhysicalDualSpeed E).comp (measurable_pi_apply i)
  rw [lintegral_withDensity_eq_lintegral_mul _ hWeightMeas hbarM,
    restrict_physicalLiveYFibre_greaterY_eq,
    restrict_greaterYInitialFibre_Ioo_eq_Icc]
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply,prod_reverseAbsorbedPhysicalDualSpeed]

/-- The actual normalized physical fibre link. -/
def actualReverseAbsorbedNormalizedLink (h : Lower → ℝ≥0∞) : Kernel Upper Live :=
  let _ := actualReverseAbsorbedWeightedFibre_isSFinite (n := n) E
  normalizedLink (actualReverseAbsorbedWeightedFibre E) (h ∘ liveYProjection)

/-- The literal strict positive-finite premise makes the initial link
Markov. Its normalizer is the source integral displayed above. -/
theorem actualReverseAbsorbedNormalizedLink_isMarkov
    (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hH : ∀ x : Upper, 0 < actualReverseAbsorbedNormalizer E h x ∧
      actualReverseAbsorbedNormalizer E h x < ∞) :
    IsMarkovKernel (actualReverseAbsorbedNormalizedLink E h) := by
  let _ := actualReverseAbsorbedWeightedFibre_isSFinite (n := n) E
  exact isMarkovKernel_normalizedLink (actualReverseAbsorbedWeightedFibre E)
    (hh.comp measurable_liveYProjection) hH

end Stochastic.ScalarTwoRegularSiegmundFamily
end InterlacingDiffusions
