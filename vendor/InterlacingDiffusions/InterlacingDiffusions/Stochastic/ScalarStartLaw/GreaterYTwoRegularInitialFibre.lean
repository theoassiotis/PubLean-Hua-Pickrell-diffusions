module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInteriorDoobSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYInitialFibreProduct
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltLikelihood

/-! The normalized greater-Y link on its actual fibre. The two exterior
intervals enter both the density and the independent strict fibre draw. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u) {n : ℕ}

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pair" => (Fin n → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I n
local notation "Lower" => interiorStrictChamber I (n+1)
local notation "L" => actualGreaterYTwoRegularInteriorWeightedLink (n := n) E
local notation "H" => actualGreaterYTwoRegularInteriorNormalizer (n := n) E
local notation "Λ" => actualGreaterYTwoRegularInteriorNormalizedLink (E := E) (n := n)
local notation "w" => reverseAbsorbedPhysicalDualSpeed E
local notation "m" => scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1

/-- Formula (26) on the original fibre, including the speed product,
with the normalizer given by the literal fibre integral. -/
theorem map_actualGreaterYTwoRegularInteriorNormalizedLink_eq_fibre
    (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hbar : (Fin (n+1) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hbarH : ∀ y : Lower, hbar y.val = h y) (x : Upper) :
    Measure.map (Subtype.val : Live → Pair) (Λ h x) =
      Measure.map (Prod.mk x.val) ((volume.restrict (greaterYInitialFibre J x.val)).withDensity
        (fun y => ENNReal.ofReal (∏ i, m (y i)) * hbar y / H h x)) := by
  let d (z : Pair) := hbar z.2 / H h x
  have hd : Measurable d := (hbarM.comp measurable_snd).div_const _
  have hLift : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → Pair) :=
    measurable_const.prodMk measurable_id
  have he : (fun z : Live => h (liveYProjection z) / H h x) =
      d ∘ (Subtype.val : Live → Pair) := by
    funext z
    exact congrArg (fun p => p / H h x) (hbarH (liveYProjection z)).symm
  let ν : Measure (Fin (n+1) → ℝ) := volume.restrict (greaterYInitialFibre J x.val)
  let dw (y : Fin (n+1) → ℝ) := ∏ i, w (y i)
  have hdw : Measurable dw := Finset.measurable_fun_prod _ (fun i _ =>
    (measurable_reverseAbsorbedPhysicalDualSpeed E).comp (measurable_pi_apply i))
  let _ := actualGreaterYTwoRegularInteriorWeightedLink_isSFinite (n := n) E
  unfold actualGreaterYTwoRegularInteriorNormalizedLink
  rw [normalizedLink_apply L (hh.comp measurable_liveYProjection)]
  change Measure.map (Subtype.val : Live → Pair)
    ((physicalWeightedFibreKernel isOpen_Ioo (isClosed_greaterYInterlacing n) w x).withDensity
      (fun z => h (liveYProjection z) / H h x)) = _
  rw [he,map_withDensity_observable _ _ _ measurable_subtype_coe hd,
    map_physicalWeightedFibreKernel isOpen_Ioo (isClosed_greaterYInterlacing n)
      (measurable_reverseAbsorbedPhysicalDualSpeed E) (reverseAbsorbedPhysicalDualSpeed_ne_top E) x,
    restrict_physicalLiveYFibre_greaterY_eq,restrict_greaterYInitialFibre_Ioo_eq_Icc]
  change (Measure.map (Prod.mk x.val) (ν.withDensity dw)).withDensity d =
    Measure.map (Prod.mk x.val) (ν.withDensity _)
  rw [← map_withDensity_observable _ _ _ hLift hd,← withDensity_mul _ hdw (hd.comp hLift)]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [] with y
  change dw y * (hbar y / H h x) = _
  rw [show dw y = ENNReal.ofReal (∏ i, m (y i)) from prod_reverseAbsorbedPhysicalDualSpeed E y,
    mul_div_assoc]

/-- The actual lower starting density from (26). -/
theorem map_actualGreaterYTwoRegularInteriorNormalizedLink_lower_eq_fibre
    (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hbar : (Fin (n+1) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hbarH : ∀ y : Lower, hbar y.val = h y) (x : Upper) :
    Measure.map (fun z : Live => z.val.2) (Λ h x) =
      (volume.restrict (greaterYInitialFibre J x.val)).withDensity
        (fun y => ENNReal.ofReal (∏ i, m (y i)) * hbar y / H h x) := by
  have hJ := map_actualGreaterYTwoRegularInteriorNormalizedLink_eq_fibre E h hh hbar hbarM hbarH x
  have hS := congrArg (Measure.map (Prod.snd : Pair → (Fin (n+1) → ℝ))) hJ
  have hLift : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → Pair) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map measurable_snd measurable_subtype_coe,
    Measure.map_map measurable_snd hLift,show Prod.snd ∘ Prod.mk x.val = id from rfl,
    Measure.map_id] at hS
  exact hS

/-- The normalized upper fibre can be sampled independently of the
original drivers. Its draw lies on the pointwise strict interlacing fibre. -/
theorem greaterYTwoRegularStrictFibre_product_start {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (x : Upper) (hH : 0 < H h x ∧ H h x < ∞) :
    let hf := reverseAbsorbedPhysicalDualSpeed_ne_top E
    let μ := StrictGreaterYInitialFibre.measure (x := x) isOpen_Ioo hf
      (h ∘ (liveYProjection : Live → Lower))
    IsProbabilityMeasure μ ∧ HasLaw (fun p : InitialProductSpace μ P => p.1.pair)
      (Λ h x) (μ.prod P).completion := by
  intro hf μ
  exact ⟨StrictGreaterYInitialFibre.isProbabilityMeasure_measure isOpen_Ioo
    (measurable_reverseAbsorbedPhysicalDualSpeed E) hf (h ∘ liveYProjection) (hh.comp measurable_liveYProjection) hH,
    StrictGreaterYInitialFibre.product_initial_hasLaw isOpen_Ioo
      (measurable_reverseAbsorbedPhysicalDualSpeed E) hf (h ∘ liveYProjection) P⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
