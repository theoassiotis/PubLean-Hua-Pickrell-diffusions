module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightNormalizedFibreLaw
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreProduct

/-! The strict equal-size sample fibre carries the literal half-closed
normalized link at an interior upper start. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

variable {I : Set ℝ} {wall : ℝ} {a b : ℝ → ℝ} {c k : ℝ} {n : ℕ}

local notation "A" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Live" => interlacingLiveSet (equalInitialWeak (n+1)) (insert wall I) I
local notation "Λ" => actualEqualRightRegularNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)
local notation "H" => actualEqualRightRegularNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)

/-- The strict interior sample fibre embeds in the live half-closed row. -/
def regularEqualRightStrictFibrePair (x : Xi) (y : StrictEqualInitialFibre x) : Live :=
  ⟨y.pair.val, y.pair.property.1, y.pair.property.2.1,
    fun i => mem_insert_of_mem _ (y.pair.property.2.2.1 i), y.pair.property.2.2.2⟩

theorem measurableEmbedding_regularEqualRightStrictFibrePair (x : Xi) (hI : IsOpen I) :
    MeasurableEmbedding (regularEqualRightStrictFibrePair (wall := wall) x) := by
  let e : StrictEqualInitialFibre x → Live := regularEqualRightStrictFibrePair x
  have hCar : MeasurableSet (Live : Set A) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall)
      (equalInitialWeak (n+1)) hI (isClosed_equalInterlacing (n+1))
  have hInt : MeasurableSet (interlacingLiveSet (equalInitialWeak (n+1)) I I : Set A) := by
    obtain ⟨U,Z,hU,hZ,he⟩ := interlacingLiveSet_isLocallyClosed
      (isClosed_equalInterlacing (n+1)) hI.isLocallyClosed hI.isLocallyClosed
    rw [he]
    exact hU.measurableSet.inter hZ.measurableSet
  let emb : MeasurableEmbedding (Subtype.val : Live → A) := MeasurableEmbedding.subtype_coe hCar
  have he : MeasurableEmbedding (Subtype.val ∘ e : StrictEqualInitialFibre x → A) :=
    (MeasurableEmbedding.subtype_coe hInt).comp StrictEqualInitialFibre.pair_embedding
  refine ⟨fun _ _ hz => he.injective (congrArg Subtype.val hz),
    emb.measurable_comp_iff.mp he.measurable, ?_⟩
  intro U hU
  exact emb.measurableSet_image.mp (by rw [← image_comp]; exact he.measurableSet_image.mpr hU)

/-- The lower sample is drawn from the restriction of the literal
normalized initial link to the strict equal-size fibre. -/
def equalRightRegularInitialFibreMeasure (x : Xi) (hI : IsOpen I) (h : Y → ℝ≥0∞) :
    Measure (StrictEqualInitialFibre x) :=
  Measure.comap (regularEqualRightStrictFibrePair (wall := wall) x) (Λ hI h x)

variable (x : interiorStrictChamber I (n+1)) (R : ScalarDiffusionRegularOn a b I)
  (hc : c ∈ I) (hk : 0 < k) (h : interiorStrictChamber I (n+1) → ℝ≥0∞) (hh : Measurable h)

local notation "μ" => equalRightRegularInitialFibreMeasure
  (wall := wall) (a := a) (b := b) (c := c) (k := k) x R.isOpen h

include R hc hk hh in
theorem map_equalRightRegularInitialFibreMeasure :
    Measure.map (regularEqualRightStrictFibrePair (wall := wall) x)
      (equalRightRegularInitialFibreMeasure (wall := wall) (a := a) (b := b) (c := c) (k := k)
        x R.isOpen h) = Λ R.isOpen h x := by
  unfold equalRightRegularInitialFibreMeasure
  rw [(measurableEmbedding_regularEqualRightStrictFibrePair (wall := wall) x R.isOpen).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  obtain ⟨hbar,hm,hAgree,_⟩ :=
    OneWallLifetimeKernelFamily.actualEqualRightRegularNormalizer_eq_lintegral
      (wall := wall) (k := k) R hc h hh
  have hLaw := OneWallLifetimeKernelFamily.map_actualEqualRightRegularNormalizedLink_eq_fibre
    (wall := wall) R hc hk h hh hbar hm hAgree x
  have hGraph : ∀ᵐ z ∂(Λ R.isOpen h x).map (Subtype.val : Live → A),
      z.1 = x.val ∧ ∀ i j, z.2 i ≠ x.val j := by
    rw [hLaw]
    have hL : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → A) :=
      measurable_const.prodMk measurable_id
    have hM (i : Fin (n+1)) : Measurable (fun z : A => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hSet : MeasurableSet {z : A | z.1 = x.val ∧ ∀ i j, z.2 i ≠ x.val j} := by
      simp only [ofPred_and,ofPred_forall]
      exact (measurableSet_eq_fun measurable_fst measurable_const).inter (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun j => (measurableSet_eq_fun (hM i) measurable_const).compl)
    apply (ae_map_iff hL.aemeasurable hSet).mpr
    have hNoTie : ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), ∀ i j, y i ≠ x.val j := by
      rw [volume_pi]
      exact ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j =>
        Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) i (x.val j))
    have hNoTie' : ∀ᵐ y ∂(volume.restrict (equalInitialFibre I x.val)), ∀ i j, y i ≠ x.val j :=
      ae_restrict_of_ae hNoTie
    exact (hNoTie'.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).mono
      fun _ hz => ⟨rfl,hz⟩
  filter_upwards [ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hGraph]
    with z hz
  let y : EqualInitialLive I (n+1) :=
    ⟨z.val,z.property.1,z.property.2.1,fun i => hz.1 ▸ x.property.2 i,z.property.2.2.2⟩
  exact ⟨⟨y,hz⟩,rfl⟩

include R hc hk hh in
theorem isProbabilityMeasure_equalRightRegularInitialFibreMeasure
    (hNorm : ∀ x' : Xi, 0 < H R.isOpen h x' ∧ H R.isOpen h x' < ∞) :
    IsProbabilityMeasure μ := by
  let _ := actualEqualRightRegularNormalizedLink_isMarkov R.isOpen h hh hNorm
  have hMass := congrArg (fun ν : Measure Live => ν univ)
    (map_equalRightRegularInitialFibreMeasure (wall := wall) x R hc hk h hh)
  rw [Measure.map_apply ((measurableEmbedding_regularEqualRightStrictFibrePair (wall := wall)
    x R.isOpen).measurable) MeasurableSet.univ,preimage_univ] at hMass
  exact ⟨hMass.trans measure_univ⟩

include x hc hk h hh in
/-- A fixed carrier point used to totalize observations at null events. -/
def equalRightRegularFibreAnchor
    (hNorm : ∀ x' : Xi, 0 < H R.isOpen h x' ∧ H R.isOpen h x' < ∞) : Live :=
  letI := isProbabilityMeasure_equalRightRegularInitialFibreMeasure (wall := wall) x R hc hk h hh hNorm
  regularEqualRightStrictFibrePair x (Classical.choice (nonempty_of_isProbabilityMeasure μ))

include R hc hk hh in
theorem equalRightRegularFibreProduct_initialMap
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z₀ : Live)
    (Z : ℝ≥0 → InitialProductSpace μ P → A) (hInit : ∀ p, Z 0 p = (x.val,p.1.lowerState)) :
    Measure.map (liveCarrierPath z₀ Z 0) (Measure.prod μ P).completion = Λ R.isOpen h x := by
  have hPath : liveCarrierPath z₀ Z 0 = fun (p : InitialProductSpace μ P) =>
      regularEqualRightStrictFibrePair (wall := wall) x p.1 := by
    funext p
    apply Subtype.ext
    have he : Z 0 p = (regularEqualRightStrictFibrePair (wall := wall) x p.1).val :=
      (hInit p).trans (Prod.ext p.1.upper_eq.symm rfl)
    have hMem : Z (0 : ℝ).toNNReal p ∈ (Live : Set A) := by
      rw [Real.toNNReal_zero,he]
      exact (regularEqualRightStrictFibrePair (wall := wall) x p.1).property
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hMem,Real.toNNReal_zero,he]
  rw [hPath]
  exact (HasLaw.fun_comp
    ⟨(measurableEmbedding_regularEqualRightStrictFibrePair (wall := wall) x R.isOpen).measurable.aemeasurable,
      map_equalRightRegularInitialFibreMeasure (wall := wall) x R hc hk h hh⟩
    (initialProductCompleteFiltration_initial_hasLaw μ P)).map_eq

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
